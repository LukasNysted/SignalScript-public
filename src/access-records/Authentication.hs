module Authentication where

import Crypto.Random (getRandomBytes)
import Crypto.MAC.HMAC (hmac, HMAC, hmacGetDigest)
import Crypto.Hash (SHA256, Digest)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C
import Data.ByteArray.Encoding (convertToBase, Base(Base16))
import Crypto.PubKey.Curve25519 (generateSecretKey)

-- Generate a 32-byte (256-bit) secret key for authenticating wallets
generateSecretKey :: IO String
generateSecretKey = do
    bytes <- getRandomBytes 32 :: IO BS.ByteString
    pure $ C.unpack (convertToBase Base16 bytes)


-- | Create a keyed hash (HMAC-SHA256) of a program string.
hashProgram :: String -> String -> HMAC SHA256
hashProgram secretKey program =
    hmac (C.pack secretKey) (C.pack program)

hmacToHexString :: HMAC SHA256 -> String
hmacToHexString h =
    C.unpack $ convertToBase Base16 (hmacGetDigest h :: Digest SHA256)
