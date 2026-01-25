module JsonTestLoader where

import qualified Data.ByteString.Lazy as B
import qualified Data.Text as T
import qualified Data.Vector as V
import qualified Data.Aeson.KeyMap as KM
import qualified Data.Aeson.Key as K
import Data.Aeson (Value(..), decode)
import Data.Maybe (mapMaybe)
import Control.Applicative ((<|>))

-- Helper function for unzipping 4-tuples
unzip4 :: [(a, b, c, d)] -> ([a], [b], [c], [d])
unzip4 [] = ([], [], [], [])
unzip4 ((a, b, c, d) : xs) = 
    let (as, bs, cs, ds) = unzip4 xs
    in (a:as, b:bs, c:cs, d:ds)

-- Helper function for unzipping 5-tuples
unzip5 :: [(a, b, c, d, e)] -> ([a], [b], [c], [d], [e])
unzip5 [] = ([], [], [], [], [])
unzip5 ((a, b, c, d, e) : xs) = 
    let (as, bs, cs, ds, es) = unzip5 xs
    in (a:as, b:bs, c:cs, d:ds, e:es)

-- Helper to parse hex strings
parseHex :: T.Text -> Integer
parseHex t 
    | T.null t || t == T.pack "" = 0  -- Empty string means 0 (e.g., contract creation)
    | otherwise = case T.stripPrefix (T.pack "0x") t of
        Just rest -> read ("0x" ++ T.unpack rest)
        Nothing   -> read (T.unpack t)

-- Extract account fields from a single account object
extractAccountFields :: (K.Key, Value) -> Maybe (T.Text, Integer, Maybe T.Text, [(Integer, Integer)], Integer)
extractAccountFields (addrK, Object accInfo) = do
    String balance <- KM.lookup (K.fromText (T.pack "balance")) accInfo
    String code    <- KM.lookup (K.fromText (T.pack "code")) accInfo
    String nonceStr <- KM.lookup (K.fromText (T.pack "nonce")) accInfo
    let codeVal = if code == T.pack "0x" then Nothing else Just code
    -- Extract storage if present
    let storageSlots = case KM.lookup (K.fromText (T.pack "storage")) accInfo of
            Just (Object storageObj) -> 
                [ (parseHex (K.toText slotK), parseHex valStr) 
                | (slotK, String valStr) <- KM.toList storageObj ]
            _ -> []
    return (K.toText addrK, parseHex balance, codeVal, storageSlots, parseHex nonceStr)
extractAccountFields _ = Nothing

-- Extract all required values from a test object
extractTestValues :: Value -> Maybe ([T.Text], [Integer], [Maybe T.Text], [[(Integer, Integer)]], [Integer], T.Text, T.Text, Integer, T.Text, Integer, Integer, Integer, Integer, Integer, Integer, Integer, [(Integer, [Integer])])
extractTestValues (Object obj) = do
    -- Accounts
    Object accounts <- KM.lookup (K.fromText (T.pack "pre")) obj
    let accs = mapMaybe extractAccountFields (KM.toList accounts)
    let (addrs, bals, codes, storages, nonces) = unzip5 accs

    -- Block info from blocks[0].blockHeader
    Array blocksArr <- KM.lookup (K.fromText (T.pack "blocks")) obj
    blockObj <- case V.toList blocksArr of
        (Object o : _) -> pure o
        _ -> Nothing
    Object blockHeader <- KM.lookup (K.fromText (T.pack "blockHeader")) blockObj

    String coinbase_addr <- KM.lookup (K.fromText (T.pack "coinbase")) blockHeader
    String timestamp_val <- KM.lookup (K.fromText (T.pack "timestamp")) blockHeader
    String number_val    <- KM.lookup (K.fromText (T.pack "number")) blockHeader
    String gas_limit_val <- KM.lookup (K.fromText (T.pack "gasLimit")) blockHeader
    String base_fee_val  <- KM.lookup (K.fromText (T.pack "baseFeePerGas")) blockHeader <|> Just (String (T.pack "0"))
    String prevrandao_val <- KM.lookup (K.fromText (T.pack "mixHash")) blockHeader <|> Just (String (T.pack "0"))

    -- Transaction info from blocks[0].transactions[0]
    Array txArr <- KM.lookup (K.fromText (T.pack "transactions")) blockObj
    txObj <- case V.toList txArr of
        (Object o : _) -> pure o
        _ -> Nothing
    String sender_addr <- KM.lookup (K.fromText (T.pack "sender")) txObj
    String contract_addr <- KM.lookup (K.fromText (T.pack "to")) txObj
    String gas_allocated <- KM.lookup (K.fromText (T.pack "gasLimit")) txObj
    String gas_price_val <- KM.lookup (K.fromText (T.pack "gasPrice")) txObj <|> KM.lookup (K.fromText (T.pack "maxFeePerGas")) txObj
    let base_fee = parseHex base_fee_val
    let max_fee = parseHex gas_price_val
    let effective_gas_price = case KM.lookup (K.fromText (T.pack "maxPriorityFeePerGas")) txObj of
            Just (String pf) -> min max_fee (base_fee + parseHex pf)
            _ -> max_fee
    String call_value_val <- KM.lookup (K.fromText (T.pack "value")) txObj <|> Just (String (T.pack "0x0"))

    -- Access List
    let accessList = case KM.lookup (K.fromText (T.pack "accessList")) txObj of
            Just (Array al) -> 
                mapMaybe (\v -> case v of
                    Object alObj -> do
                        String addr <- KM.lookup (K.fromText (T.pack "address")) alObj
                        keys <- case KM.lookup (K.fromText (T.pack "storageKeys")) alObj of
                            Just (Array ks) -> Just $ mapMaybe (\k -> case k of String s -> Just (parseHex s); _ -> Nothing) (V.toList ks)
                            _ -> Just []
                        return (parseHex addr, keys)
                    _ -> Nothing
                ) (V.toList al)
            _ -> []

    return ( addrs
           , bals
           , codes
           , storages
           , nonces
           , sender_addr
           , contract_addr
           , parseHex gas_allocated
           , coinbase_addr
           , parseHex timestamp_val
           , parseHex number_val
           , parseHex gas_limit_val
           , parseHex base_fee_val
           , parseHex prevrandao_val
           , effective_gas_price
           , parseHex call_value_val
           , accessList
           )

extractTestValues _ = Nothing


processTestJson :: FilePath -> [T.Text] -> IO ()
processTestJson file allowedSchedules = do
    content <- B.readFile file
    let mval = decode content :: Maybe Value
    case mval of
        Just (Object top) ->
            mapM_ (\pair ->
                let (testName, testVal) = pair in
                case testVal of
                    Object obj ->
                        case KM.lookup (K.fromText (T.pack "network")) obj of
                            Just (String net) | net `elem` allowedSchedules -> do
                                putStrLn $ "Test: " ++ T.unpack (K.toText testName)
                                -- Print block info from blocks[0].blockHeader
                                case KM.lookup (K.fromText (T.pack "blocks")) obj of
                                    Just (Array blocksArr)
                                        | not (V.null blocksArr) ->
                                            case V.head blocksArr of
                                                Object blockObj -> do
                                                    -- Block header
                                                    case KM.lookup (K.fromText (T.pack "blockHeader")) blockObj of
                                                        Just (Object blockHeader) -> do
                                                            putStrLn "  Block Header (env):"
                                                            mapM_ (\(k, v) -> putStrLn $ "    " ++ T.unpack (K.toText k) ++ ": " ++ show v) (KM.toList blockHeader)
                                                        _ -> putStrLn "  No blockHeader found"
                                                    -- Transactions
                                                    case KM.lookup (K.fromText (T.pack "transactions")) blockObj of
                                                        Just (Array txArr) -> do
                                                            putStrLn "  Transactions:"
                                                            if V.null txArr
                                                                then putStrLn "    (none)"
                                                                else mapM_ printTx (V.toList txArr)
                                                        _ -> putStrLn "  No transactions found"
                                                  where
                                                    printTx tx =
                                                        case tx of
                                                            Object txObj -> do
                                                                putStrLn "    Transaction:"
                                                                mapM_ (\(k, v) -> putStrLn $ "      " ++ T.unpack (K.toText k) ++ ": " ++ show v) (KM.toList txObj)
                                                            _ -> putStrLn $ "    (Non-object transaction: " ++ show tx ++ ")"
                                                _ -> putStrLn "  No block object found in blocks[0]"
                                        | otherwise -> putStrLn "  No blocks found"
                                    _ -> putStrLn "  No blocks found"
                                -- Print pre/accounts info
                                case KM.lookup (K.fromText (T.pack "pre")) obj of
                                    Just (Object accounts) -> do
                                        putStrLn "  Pre-State Accounts:"
                                        mapM_ (\pair2 ->
                                            let (addr, accVal) = pair2 in
                                            case accVal of
                                                Object accInfo -> do
                                                    let balance = KM.lookup (K.fromText (T.pack "balance")) accInfo
                                                    let nonce = KM.lookup (K.fromText (T.pack "nonce")) accInfo
                                                    let code = KM.lookup (K.fromText (T.pack "code")) accInfo
                                                    let storage = KM.lookup (K.fromText (T.pack "storage")) accInfo
                                                    putStrLn $ "    Account: " ++ T.unpack (K.toText addr)
                                                    putStrLn $ "      Balance: " ++ show balance
                                                    putStrLn $ "      Nonce: " ++ show nonce
                                                    putStrLn $ "      Code: " ++ show code
                                                    putStrLn $ "      Storage: " ++ show storage
                                                _ -> return ()
                                            ) (KM.toList accounts)
                                    _ -> putStrLn "  No pre/accounts found"
                                -- Print postState info
                                case KM.lookup (K.fromText (T.pack "postState")) obj of
                                    Just (Object postState) -> do
                                        putStrLn "  Post-State Accounts:"
                                        mapM_ (\pair3 ->
                                            let (addr, accVal) = pair3 in
                                            case accVal of
                                                Object accInfo -> do
                                                    let balance = KM.lookup (K.fromText (T.pack "balance")) accInfo
                                                    let nonce = KM.lookup (K.fromText (T.pack "nonce")) accInfo
                                                    let code = KM.lookup (K.fromText (T.pack "code")) accInfo
                                                    let storage = KM.lookup (K.fromText (T.pack "storage")) accInfo
                                                    putStrLn $ "    Account: " ++ T.unpack (K.toText addr)
                                                    putStrLn $ "      Balance: " ++ show balance
                                                    putStrLn $ "      Nonce: " ++ show nonce
                                                    putStrLn $ "      Code: " ++ show code
                                                    putStrLn $ "      Storage: " ++ show storage
                                                _ -> return ()
                                            ) (KM.toList postState)
                                    _ -> putStrLn "  No postState found"
                                putStrLn ""
                            _ -> return ()
                    _ -> return ()
            ) (KM.toList top)
        _ -> return ()


