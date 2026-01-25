module EvmHash (keccak256, rlpEncodeInts, rlpEncodeBytesList) where
import Crypto.Hash (hashWith, Keccak_256(..), Digest)
import qualified Data.ByteString as BS
import qualified Data.ByteArray as BA
import Data.Bits (shiftL, shiftR, (.|.), (.&.))
import Data.Word (Word8)
import Data.List (foldl')

-- keccak256: hash a list of bytes (0..255) using KECCAK-256
keccak256 :: [Integer] -> Integer
keccak256 ints =
  let word8s = map (fromIntegral . (`mod` 256)) ints :: [Word8]
      digest = hashWith Keccak_256 (BS.pack word8s) :: Digest Keccak_256
      bytes = BA.unpack (BA.convert digest :: BS.ByteString)
      result = foldl' (\acc b -> (acc `shiftL` 8) .|. toInteger b) 0 bytes
  in result

-- rlpEncodeInts: RLP-encode a list of bytes
rlpEncodeInts :: [Integer] -> [Integer]
rlpEncodeInts items =
  let encoded = map encodeItem items
      totalLen = sum (map length encoded)
      payload = concat encoded
  in if totalLen <= 55
       then toInteger (0xc0 + totalLen) : payload
       else let lenBytes = integerToBytes (toInteger totalLen)
                lenOfLen = length lenBytes
            in toInteger (0xf7 + lenOfLen) : lenBytes ++ payload
  where
    encodeItem :: Integer -> [Integer]
    encodeItem i
      | i == 0 = [0x80]
      | otherwise =
          let bs = integerToBytes i
              len = length bs
          in if len == 1 && head bs < 0x80
               then bs
               else toInteger (0x80 + len) : bs

-- helper: big-endian bytes as Integers
integerToBytes :: Integer -> [Integer]
integerToBytes 0 = [0]
integerToBytes n = reverse (go n)
  where
    go 0 = []
    go m = let b = m .&. 0xff in b : go (m `shiftR` 8)

-- RLP encode for CREATE address: [address_bytes (20), nonce_bytes]  
-- Address bytes must keep all 20 bytes (no leading zero stripping)
-- Nonce bytes strip leading zeros (as an integer)
rlpEncodeBytesList :: [[Integer]] -> [Integer]
rlpEncodeBytesList [] = [0xc0]
rlpEncodeBytesList [addrBytes] =
  let encoded = encodeByteStringNoStrip addrBytes
      totalLen = length encoded
  in if totalLen <= 55
       then toInteger (0xc0 + totalLen) : encoded
       else let lenBytes = integerToBytes (toInteger totalLen)
                lenOfLen = length lenBytes
            in toInteger (0xf7 + lenOfLen) : lenBytes ++ encoded
rlpEncodeBytesList [addrBytes, nonceBytes] =
  let encodedAddr = encodeByteStringNoStrip addrBytes  -- Keep all 20 bytes
      encodedNonce = encodeIntegerBytes nonceBytes     -- Strip leading zeros
      totalLen = length encodedAddr + length encodedNonce
      payload = encodedAddr ++ encodedNonce
  in if totalLen <= 55
       then toInteger (0xc0 + totalLen) : payload
       else let lenBytes = integerToBytes (toInteger totalLen)
                lenOfLen = length lenBytes
            in toInteger (0xf7 + lenOfLen) : lenBytes ++ payload
rlpEncodeBytesList items = error $ "rlpEncodeBytesList: unsupported number of items: " ++ show (length items)

-- Encode byte string WITHOUT stripping zeros (for addresses)
encodeByteStringNoStrip :: [Integer] -> [Integer]
encodeByteStringNoStrip [] = [0x80]
encodeByteStringNoStrip bs
  | length bs == 1 && head bs < 0x80 = bs
  | otherwise = toInteger (0x80 + length bs) : bs

-- Encode integer WITH leading zero stripping (for nonce)
encodeIntegerBytes :: [Integer] -> [Integer]
encodeIntegerBytes bs =
  let stripped = dropWhile (== 0) bs
  in if null stripped
       then [0x80]  -- Empty byte string for 0
       else if length stripped == 1 && head stripped < 0x80
         then stripped
         else toInteger (0x80 + length stripped) : stripped