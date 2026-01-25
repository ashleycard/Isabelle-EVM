module Main (main) where

import EVMTestRunner
import EVMRuntime
import Numeric (showHex)
import System.Environment (getArgs)
import Control.Monad (when)

main :: IO ()
main = do
    args <- getArgs
    let (skipOnTimeout, rest) = case args of
            ("fast":xs)   -> (True, xs)
            ("--fast":xs) -> (True, xs)
            xs            -> (False, xs)

    case rest of
        (folder:schedule:schedules) -> do
            let allSchedules = schedule : schedules
            putStrLn $ "=== Running EVM tests in: " ++ folder ++ " ==="
            putStrLn $ "=== Schedules: " ++ show allSchedules ++ " ==="
            runEVMTests folder allSchedules skipOnTimeout
        _ -> putStrLn "Usage: EVMTester [fast|--fast] <folder> <schedule1> <schedule2> ..."

