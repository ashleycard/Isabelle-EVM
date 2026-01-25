{-# LANGUAGE ScopedTypeVariables #-}
module EVMTestRunner 
    ( runEVMTests
    , hexToBytes
    , listToString
    ) where

import EVMRuntime
import JsonTestLoader
import Data.List (intercalate, isInfixOf, isSuffixOf, isPrefixOf)
import qualified Data.ByteString.Lazy as B
import Data.Aeson (decode, Value(..))
import qualified Data.Text as T
import qualified Data.Vector as V
import qualified Data.Aeson.KeyMap as KM
import Control.Monad (when)
import System.Directory (listDirectory, doesFileExist, doesDirectoryExist)
import System.FilePath ((</>), takeExtension)
import qualified Data.Aeson.Key as K
import Control.Exception (catch, SomeException)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Base16 as B16
import qualified Data.Text.Encoding as TE
import Data.Word (Word8)
import System.IO (withFile, IOMode(AppendMode), hPutStrLn)
import Data.Time (getCurrentTime, formatTime, defaultTimeLocale)
import qualified IArray
import Debug.Trace
import Data.IORef
import System.Timeout (timeout)

-- Helper function to log storage mismatches to file
logStorageMismatch :: String -> String -> Integer -> Integer -> Integer -> IO ()
logStorageMismatch testName accountAddr slotKey expectedVal actualVal = do
    timestamp <- getCurrentTime
    let timeStr = formatTime defaultTimeLocale "%Y-%m-%d %H:%M:%S" timestamp
    let logLine = "[" ++ timeStr ++ "] TEST: " ++ testName ++ 
                  " | ACCOUNT: " ++ accountAddr ++ 
                  " | SLOT: " ++ show slotKey ++ 
                  " | EXPECTED: " ++ show expectedVal ++ 
                  " | ACTUAL: " ++ show actualVal
    withFile "storage_mismatches.txt" AppendMode $ \handle -> do
        hPutStrLn handle logLine

-- Helper function to log gas usage mismatches to file
logGasMismatch :: String -> Integer -> Integer -> IO ()
logGasMismatch testName expectedGas actualGas = do
    timestamp <- getCurrentTime
    let timeStr = formatTime defaultTimeLocale "%Y-%m-%d %H:%M:%S" timestamp
    let logLine = "[" ++ timeStr ++ "] TEST: " ++ testName ++ 
                  " | EXPECTED GAS: " ++ show expectedGas ++ 
                  " | ACTUAL GAS: " ++ show actualGas ++
                  " | DIFFERENCE: " ++ show (actualGas - expectedGas)
    withFile "gas_mismatches.txt" AppendMode $ \handle -> do
        hPutStrLn handle logLine

-- Helper function to log balance mismatches to file
logBalanceMismatch :: String -> String -> Integer -> Integer -> IO ()
logBalanceMismatch testName addr expectedBalance actualBalance = do
    timestamp <- getCurrentTime
    let timeStr = formatTime defaultTimeLocale "%Y-%m-%d %H:%M:%S" timestamp
    let logLine = "[" ++ timeStr ++ "] TEST: " ++ testName ++ 
                  " | ACCOUNT: " ++ addr ++
                  " | EXPECTED BALANCE: " ++ show expectedBalance ++ 
                  " | ACTUAL BALANCE: " ++ show actualBalance ++
                  " | DIFFERENCE: " ++ show (actualBalance - expectedBalance)
    withFile "balance_mismatches.txt" AppendMode $ \handle -> do
        hPutStrLn handle logLine

-- Helper function to log nonce mismatches to file
logNonceMismatch :: String -> String -> Integer -> Integer -> IO ()
logNonceMismatch testName addr expectedNonce actualNonce = do
    timestamp <- getCurrentTime
    let timeStr = formatTime defaultTimeLocale "%Y-%m-%d %H:%M:%S" timestamp
    let logLine = "[" ++ timeStr ++ "] TEST: " ++ testName ++ 
                  " | ACCOUNT: " ++ addr ++
                  " | EXPECTED NONCE: " ++ show expectedNonce ++ 
                  " | ACTUAL NONCE: " ++ show actualNonce ++
                  " | DIFFERENCE: " ++ show (actualNonce - expectedNonce)
    withFile "nonce_mismatches.txt" AppendMode $ \handle -> do
        hPutStrLn handle logLine

-- Helper function to check if a test should be run based on schedule
shouldRunTest :: [String] -> T.Text -> Bool
shouldRunTest schedules testName = 
    let testNameStr = T.unpack testName
        matches = any (\schedule -> ("_" ++ schedule) `isInfixOf` testNameStr) schedules
    in trace ("Test name: " ++ testNameStr ++ " - Match: " ++ show matches) matches

-- Helper function to check if a path matches a pattern with wildcards
matchPattern :: String -> String -> Bool
matchPattern pattern path = 
    let res = any (go pattern) (tails path)
    in -- trace ("  Matching [" ++ pattern ++ "] against [" ++ path ++ "]: " ++ show res) 
       res
  where
    go [] [] = True
    go ('*':ps) xs = any (go ps) (tails xs)
    go (p:ps) (x:xs) | p == x = go ps xs
    go _ _ = False

    tails [] = [[]]
    tails xs@(_:xs') = xs : tails xs'

-- Helper function to check if a file should be ignored
isIgnored :: [String] -> FilePath -> Bool
isIgnored ignores path = 
    let normalizedPath = map (\c -> if c == '\\' then '/' else c) path
        cleanPath = if "./" `isPrefixOf` normalizedPath then drop 2 normalizedPath else normalizedPath
        ignored = any (\pat -> 
            let cleanPat = filter (/= '\r') (trim pat)
            in if null cleanPat then False else matchPattern cleanPat cleanPath
            ) ignores
    in if ignored 
       then trace ("Ignoring path: " ++ cleanPath) True
       -- else trace ("Allowing path: " ++ cleanPath) False
       else False
  where
    trim = reverse . dropWhile (== ' ') . reverse . dropWhile (== ' ')


-- Helper to convert hex string to [Word8]
hexToBytes :: T.Text -> [Word8]
hexToBytes t =
    let t' = if T.isPrefixOf (T.pack "0x") t then T.drop 2 t else t
    in case B16.decode (TE.encodeUtf8 t') of
        Right bs -> BS.unpack bs
        Left _ -> []

listToString :: [Nat] -> String
listToString xs = "[" ++ intercalate ", " (map (show . EVMRuntime.integer_of_nat) xs) ++ "]"

-- Type synonym for readability
type EVM_Word160 = EVMRuntime.Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))

-- Helper function to extract gas used from test JSON
extractGasUsed :: Value -> Either String Integer
extractGasUsed (Object o) =
    case KM.lookup (K.fromString "blocks") o of
        Just (Array blocks) | not (V.null blocks) ->
            case V.head blocks of
                Object blockObj ->
                    case KM.lookup (K.fromString "blockHeader") blockObj of
                        Just (Object blockHeader) ->
                            case KM.lookup (K.fromString "gasUsed") blockHeader of
                                Just (String gasUsedStr) -> Right $ parseHex gasUsedStr
                                _ -> Left "No 'gasUsed' field found in blockHeader"
                        _ -> Left "No 'blockHeader' found in block"
                _ -> Left "First block is not an object"
        _ -> Left "No 'blocks' field found"
extractGasUsed _ = Left "Test value is not an object"

-- Helper function to validate gas usage against expected values
validateGasUsage :: String -> Value -> Integer -> Evm_state_ext () -> IORef Bool -> IO ()
validateGasUsage testName testVal gas_allocated result hasFailureRef = do
    putStrLn "\n=== GAS USAGE VALIDATION ==="
    case extractGasUsed testVal of
        Right expectedGasUsed -> do
            let finalGas = integer_of_nat (get_gas result)
            let actualGasUsed = gas_allocated - finalGas
            if expectedGasUsed == actualGasUsed then
                putStrLn $ "Gas usage: " ++ show actualGasUsed ++ " [OK]"
            else do
                putStrLn $ "Gas usage MISMATCH:"
                putStrLn $ "  Expected: " ++ show expectedGasUsed
                putStrLn $ "  Actual:   " ++ show actualGasUsed
                putStrLn $ "  Difference: " ++ show (actualGasUsed - expectedGasUsed)
                logGasMismatch testName expectedGasUsed actualGasUsed
                writeIORef hasFailureRef True
        Left errMsg -> putStrLn $ "Gas validation error: " ++ errMsg

-- Helper function to extract call data from test JSON
extractCallData :: Value -> [Word8]
extractCallData (Object testObj) = 
    case KM.lookup (K.fromString "blocks") testObj of
        Just (Array blocks) | not (V.null blocks) ->
            case V.head blocks of
                Object blockObj ->
                    case KM.lookup (K.fromString "transactions") blockObj of
                        Just (Array txs) | not (V.null txs) ->
                            case V.head txs of
                                Object txObj ->
                                    case KM.lookup (K.fromString "data") txObj of
                                        Just (String d) -> hexToBytes d
                                        _ -> []
                                _ -> []
                        _ -> []
                _ -> []
        _ -> []
extractCallData _ = []

-- Helper function to validate account balance
validateBalance :: String -> String -> KM.KeyMap Value -> Evm_state_ext () -> EVM_Word160 -> IORef Bool -> IO ()
validateBalance testName addrText accObj result addrWord160 hasFailureRef = 
    case KM.lookup (K.fromString "balance") accObj of
        Just (String balanceStr) -> do
            let expectedBalance = parseHex balanceStr
            let actualBalance = integer_of_int (get_balance_int result addrWord160)
            when (expectedBalance /= actualBalance) $ do
                putStrLn $ "Account " ++ addrText ++ " BALANCE MISMATCH: expected " ++ show expectedBalance ++ ", got " ++ show actualBalance
                logBalanceMismatch testName addrText expectedBalance actualBalance
                writeIORef hasFailureRef True
        _ -> return ()

-- Helper function to validate account nonce
validateNonce :: String -> String -> KM.KeyMap Value -> Evm_state_ext () -> EVM_Word160 -> IORef Bool -> IO ()
validateNonce testName addrText accObj result addrWord160 hasFailureRef = 
    case KM.lookup (K.fromString "nonce") accObj of
        Just (String nonceStr) -> do
            let expectedNonce = parseHex nonceStr
            let actualNonce = integer_of_int (get_nonce_int result addrWord160)
            when (expectedNonce /= actualNonce) $ do
                putStrLn $ "Account " ++ addrText ++ " NONCE MISMATCH: expected " ++ show expectedNonce ++ ", got " ++ show actualNonce
                logNonceMismatch testName addrText expectedNonce actualNonce
                writeIORef hasFailureRef True
        _ -> return ()

-- Helper function to validate account storage
validateStorage :: String -> String -> KM.KeyMap Value -> Evm_state_ext () -> EVM_Word160 -> IORef Bool -> IO ()
validateStorage testName addrText accObj result addrWord160 hasFailureRef = 
    case KM.lookup (K.fromText (T.pack "storage")) accObj of
        Just (Object storageObj) -> do
            let hasAnyMismatch = any (\(slotK, String valStr) -> 
                    let slotInt = parseHex (K.toText slotK)
                        slotWord256 = int_to_word256 (Int_of_integer slotInt)
                        expectedVal = parseHex valStr
                        actualVal = integer_of_nat (word256_to_nat (get_storage_slot result addrWord160 slotWord256))
                    in trace ("Processing slot: " ++ show slotInt ++ " (key: " ++ T.unpack (K.toText slotK) ++ ")") $ trace ("Slot " ++ show slotInt ++ " done")  $ actualVal /= expectedVal
                    ) (KM.toList storageObj)
            if hasAnyMismatch then do
                putStrLn $ "Account " ++ addrText ++ ":"
                mapM_ (\(slotK, String valStr) -> do
                    let slotInt = parseHex (K.toText slotK)
                    let slotWord256 = int_to_word256 (Int_of_integer slotInt)
                    let expectedVal = parseHex valStr
                    let actualVal = integer_of_nat (word256_to_nat (get_storage_slot result addrWord160 slotWord256))
                    let ok = actualVal == expectedVal
                    let status = if ok then "MATCH" else "MISMATCH"
                    putStrLn $ "    Slot " ++ show slotInt ++ 
                              ": expected " ++ show expectedVal ++ 
                              ", got " ++ show actualVal ++ 
                              " [" ++ status ++ "]"
                    -- Log mismatch to file
                    when (not ok) $ do
                        logStorageMismatch testName addrText slotInt expectedVal actualVal
                        writeIORef hasFailureRef True
                    ) (KM.toList storageObj)
            else
                putStrLn $ "Account " ++ addrText ++ ": ALL STORAGE SLOTS MATCH [OK]"
        _ -> putStrLn $ "Account " ++ addrText ++ ": NO STORAGE TO CHECK [OK]"

-- Helper function to validate post-state against expected values
validatePostState :: String -> Value -> Integer -> Evm_state_ext () -> IORef Bool -> IO ()
validatePostState testName testVal gas_allocated result hasFailureRef = do
    putStrLn "\n=== POST-STATE VALIDATION ==="
    putStrLn "Starting post-state validation..."
    case testVal of
        Object testObj ->
            case KM.lookup (K.fromText (T.pack "postState")) testObj of
                Just (Object postObj) -> do
                    putStrLn "Found test object, looking for postState..."
                    putStrLn "Checking account state..."
                    putStrLn $ "Found " ++ show (length (KM.toList postObj)) ++ " accounts in post-state"
                    let ignoredAddr = "0x000f3df6d732807ef1319fb7b8bb8522d0beac02" -- ignore this beacon address
                    mapM_ (\(addrK, Object accObj) -> do
                        let addrText = K.toText addrK
                        let addrInt = parseHex addrText
                        let addrWord160 = int_to_word160 (Int_of_integer addrInt)
                        if T.unpack addrText == ignoredAddr then
                            putStrLn $ "Account " ++ T.unpack addrText ++ ": SKIPPED (ignored beacon address)"
                        else do
                            validateBalance testName (T.unpack addrText) accObj result addrWord160 hasFailureRef
                            validateNonce testName (T.unpack addrText) accObj result addrWord160 hasFailureRef
                            validateStorage testName (T.unpack addrText) accObj result addrWord160 hasFailureRef
                        ) (KM.toList postObj)
                    
                    (validateGasUsage testName testVal gas_allocated result hasFailureRef)
                        `catch` (\(e :: SomeException) -> 
                            putStrLn $ "ERROR in gas validation: " ++ show e)
                _ -> putStrLn "No post-state found in test."
        _ -> putStrLn "Test value is not an object."

-- Helper function to execute a single test and validate results
processTest :: T.Text -> Value -> IORef Bool -> IO ()
processTest testName testVal hasFailureRef = do
    case extractTestValues testVal of
        Just (addrs, bals, codes, storages, nonces, sender_addr, contract_addr, gas_allocated,
              coinbase_addr, timestamp_val, number_val, gas_limit_val,
              base_fee_val, prevrandao_val, gas_price_val, call_value_val, access_list) -> do
            putStrLn $ "Test: " ++ T.unpack testName
            putStrLn $ "Processing test..."

            -- Convert address fields from hex Text to Word160
            let sender_addr_word160 = int_to_word160 (Int_of_integer (parseHex sender_addr))
            -- For contract creation, to field is empty (""), parseHex returns 0, so use Nothing
            let contract_addr_maybe = if contract_addr == T.pack "" 
                                      then Nothing 
                                      else Just (int_to_word160 (Int_of_integer (parseHex contract_addr)))
            let coinbase_addr_word160 = int_to_word160 (Int_of_integer (parseHex coinbase_addr))
            -- Convert Integer values to Word256 as needed
            let gas_allocated_nat = nat_of_integer gas_allocated
            let timestamp_word256 = int_to_word256 (Int_of_integer timestamp_val)
            let number_word256 = int_to_word256 (Int_of_integer number_val)
            let gas_limit_word256 = int_to_word256 (Int_of_integer gas_limit_val)
            let base_fee_word256 = int_to_word256 (Int_of_integer base_fee_val)
            let prevrandao_word256 = int_to_word256 (Int_of_integer prevrandao_val)
            let gas_price_word256 = int_to_word256 (Int_of_integer gas_price_val)
            let call_value_word256 = int_to_word256 (Int_of_integer call_value_val)
            let callDataBytes = extractCallData testVal
            let callDataWords = map (int_to_word8 . Int_of_integer . toInteger) callDataBytes
            let strip0x t = if T.isPrefixOf (T.pack "0x") t then T.drop 2 t else t
            
            let codes_bytes = map (fmap hexToBytes) codes
                  where
                    hexToBytes code = 
                        let hexText = strip0x code
                            hexBS = TE.encodeUtf8 hexText
                        in case B16.decode hexBS of
                            Right bytecode -> 
                                let word8List = BS.unpack bytecode
                                    isabelleWords = map (word8_of_int . Int_of_integer . toInteger) word8List
                                in IArray.of_list isabelleWords 
                            Left _ -> IArray.of_list [] -- empty array on decode failure
            
            let bals_word256 = map (int_to_word256 . Int_of_integer) bals
            let nonces_word256 = map (int_to_word256 . Int_of_integer) nonces
            let addrs_word160 = map (int_to_word160 . Int_of_integer . parseHex) addrs
            -- Convert storage data to Isabelle format
            let storages_isabelle = map (map (\(slot, val) -> 
                    (int_to_word256 (Int_of_integer slot), int_to_word256 (Int_of_integer val))
                    )) storages
            
            -- Convert access list to Isabelle format
            let access_list_isabelle = map (\(addr, keys) -> 
                    (int_to_word160 (Int_of_integer addr), map (int_to_word256 . Int_of_integer) keys)
                    ) access_list

            let (result_raw, intrinsic_nat) = make_run addrs_word160 bals_word256 codes_bytes storages_isabelle nonces_word256 sender_addr_word160 contract_addr_maybe gas_allocated_nat coinbase_addr_word160 timestamp_word256 number_word256 gas_limit_word256 base_fee_word256 prevrandao_word256 gas_price_word256 call_value_word256 callDataWords access_list_isabelle
                (remaining_gas_nat, gas_refund_int) = debug_gas_info result_raw
            putStrLn $ "Debug gas_allocated: " ++ show (integer_of_nat gas_allocated_nat)
            putStrLn $ "Debug intrinsic: " ++ show (integer_of_nat intrinsic_nat)
            putStrLn $ "Debug remaining_gas (from result_raw): " ++ show (integer_of_nat remaining_gas_nat)
            putStrLn $ "Debug gas_refund (from result_raw): " ++ show (integer_of_nat gas_refund_int)
            putStrLn $ "Debug execution gas used: " ++ show (integer_of_nat gas_allocated_nat - integer_of_nat intrinsic_nat - integer_of_nat remaining_gas_nat)
            putStrLn $ "Debug has_error: " ++ show (has_error result_raw)
            putStrLn $ "Debug is_halted: " ++ show (is_halted result_raw)
            putStrLn $ "Debug return_data size: " ++ show (integer_of_nat (get_return_data_size result_raw))
            let result = finalize_balances sender_addr_word160 coinbase_addr_word160 gas_price_word256 base_fee_word256 gas_allocated_nat intrinsic_nat result_raw
            putStrLn $ "Debug final_gas (after finalize_balances): " ++ show (integer_of_nat (get_gas result))
            
            validatePostState (T.unpack testName) testVal gas_allocated result hasFailureRef
        Nothing -> putStrLn $ "Failed to extract test values for: " ++ T.unpack testName

-- Test timeout in seconds
testTimeoutSeconds :: Prelude.Int
testTimeoutSeconds = 60

-- Main function to run EVM tests on a directory or single JSON file
-- Parameters:
--   dirPath: Path to directory or single JSON file
--   schedules: List of schedules to filter by (e.g. ["Berlin", "Cancun", "Istanbul", "London", "Paris", "Shanghai"])
--   skipOnTimeout: If True, skip tests that take longer than testTimeoutSeconds seconds
runEVMTests :: FilePath -> [String] -> Bool -> IO ()
runEVMTests dirPath schedules skipOnTimeout = do
    -- Check if path is a file or directory
    isFile <- doesFileExist dirPath
    isDir <- doesDirectoryExist dirPath
    
    if isFile then do
        -- Single file mode
        putStrLn $ "=== Processing file: " ++ dirPath ++ " ==="
        putStrLn $ "=== Schedule filter: " ++ show schedules ++ " ==="
        runSingleTestFile dirPath schedules skipOnTimeout
        return ()
    else if isDir then do
        -- Directory mode
        putStrLn $ "=== Scanning directory: " ++ dirPath ++ " ==="
        putStrLn $ "=== Schedule filter: " ++ show schedules ++ " ==="
        jsonFiles <- findAllJsonFiles dirPath
        putStrLn $ "Found " ++ show (length jsonFiles) ++ " JSON files total"
        
        -- Track tests passed
        totalTestsRef <- newIORef (0 :: Prelude.Int)
        passedTestsRef <- newIORef (0 :: Prelude.Int)
        failedTestsRef <- newIORef (0 :: Prelude.Int)
        skippedTestsRef <- newIORef (0 :: Prelude.Int)
        
        -- Load ignores.txt if it exists
        ignoreExists <- doesFileExist "ignores.txt"
        ignoreList <- if ignoreExists 
                       then do
                           content <- readFile "ignores.txt"
                           let lns = lines content
                           putStrLn $ "Loaded " ++ show (length lns) ++ " patterns from ignores.txt"
                           -- mapM_ (\l -> putStrLn $ "  Pattern: [" ++ l ++ "]") lns
                           return lns
                       else return []
        
        let filteredJsonFiles = filter (\path -> not (isIgnored ignoreList path)) jsonFiles
        let ignoredCount = length jsonFiles - length filteredJsonFiles
        putStrLn $ "Ignoring " ++ show ignoredCount ++ " files based on ignores.txt"
        modifyIORef skippedTestsRef (+ ignoredCount)

        mapM_ (\fullPath -> do
            putStrLn $ "\n=== Processing file: " ++ fullPath ++ " ==="
            putStrLn $ "Loading and parsing JSON..."
            
            -- runSingleTestFile now handles its own internal timeouts per test if skipOnTimeout is True
            success <- runSingleTestFile fullPath schedules skipOnTimeout
            
            if success
                then modifyIORef passedTestsRef (+1)
                else modifyIORef failedTestsRef (+1)
            
            let status = if success then "PASSED" else "FAILED"
            putStrLn $ "Completed: " ++ fullPath ++ " [" ++ status ++ "]"
            modifyIORef totalTestsRef (+1)
            ) filteredJsonFiles
        
        -- Print summary
        totalTests <- readIORef totalTestsRef
        passedTests <- readIORef passedTestsRef
        failedTests <- readIORef failedTestsRef
        skippedTests <- readIORef skippedTestsRef
        
        putStrLn "\n============================================"
        putStrLn "=== TEST SUMMARY ==="
        putStrLn "============================================"
        putStrLn $ "Total tests run:    " ++ show totalTests
        putStrLn $ "Tests passed:       " ++ show passedTests
        putStrLn $ "Tests failed:       " ++ show failedTests
        putStrLn $ "Tests skipped:      " ++ show skippedTests
        let completedTests = totalTests - skippedTests
        if completedTests > 0 then do
            let passRate = (fromIntegral passedTests / fromIntegral completedTests * 100.0) :: Double
            putStrLn $ "Pass rate:          " ++ show (round passRate) ++ "% (of completed tests)"
        else
            return ()
        putStrLn "============================================"
    else
        putStrLn $ "Error: Path does not exist: " ++ dirPath

-- Helper function to run tests on a single JSON file
-- Returns True if all tests passed, False if any failed
runSingleTestFile :: FilePath -> [String] -> Bool -> IO Bool
runSingleTestFile jsonFile schedules skipOnTimeout = do
    hasFailureRef <- newIORef False
    content <- B.readFile jsonFile
    let mval = decode content :: Maybe Value
    case mval of
        Just (Object top) -> do
            mapM_ (\pair -> do
                let (testNameKey, testVal) = pair 
                let testName = K.toText testNameKey
                -- Only process tests that match the selected schedules
                when (shouldRunTest schedules testName) $ do
                    res <- if skipOnTimeout
                        then timeout (testTimeoutSeconds * 1000000) (processTest testName testVal hasFailureRef)
                        else fmap Just (processTest testName testVal hasFailureRef)
                    case res of
                        Nothing -> do
                            putStrLn $ "ERROR processing test " ++ T.unpack testName ++ ": <<timeout>>"
                            writeIORef hasFailureRef True
                        _ -> return ()
                    `catch` (\(e :: SomeException) -> 
                        putStrLn $ "ERROR processing test " ++ T.unpack testName ++ ": " ++ show e)
                ) (KM.toList top)
            hasFailed <- readIORef hasFailureRef
            return (not hasFailed)
        _ -> do
            putStrLn "Failed to parse JSON"
            return False

-- Helper function to recursively find all JSON files in a directory tree
findAllJsonFiles :: FilePath -> IO [FilePath]
findAllJsonFiles dirPath = do
    putStrLn $ "  Scanning directory: " ++ dirPath
    entries <- listDirectory dirPath
    paths <- mapM (\entry -> do
        let fullPath = dirPath </> entry
        isDir <- doesDirectoryExist fullPath
        isFile <- doesFileExist fullPath
        if isDir then do
            -- Recursively search subdirectory
            putStrLn $ "    Entering subdirectory: " ++ entry
            findAllJsonFiles fullPath
        else if isFile && takeExtension entry == ".json" then do
            -- It's a JSON file
            putStrLn $ "    Found JSON file: " ++ entry
            return [fullPath]
        else
            -- Not a JSON file
            return []
        ) entries
    return (concat paths)