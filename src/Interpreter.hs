module Interpreter(interpret) where

import ErrM
import AbsSignalScript
import Types
import Data.Map (Map)
import qualified Data.Map as Map
import Control.Monad (foldM)
import Control.Monad.RWS
import Control.Monad.Trans.Cont
import Data.Time
import Control.Monad.Except
import System.IO
import Serializer (encodeValue, decodeAeson, aesonToValue)
import Adapters(AdapterEnv, Adapter (adapterSend, adapterReceive))
import Control.Concurrent (newEmptyMVar, forkFinally, putMVar, takeMVar)
import System.Directory (createDirectoryIfMissing, getHomeDirectory)
import System.FilePath(takeDirectory)
import Control.Exception (catch, IOException, throw)
import AccessRecord (checkAccess, RestrictedAction(..), CheckedValue(..), AccessRecord, Specifier(..))
import GHC.MVar (MVar(MVar))

getStore :: Interpret VarStore
getStore = do
    ((store, _), _, _) <- get
    return store

modifyStore :: (VarStore -> VarStore) -> Interpret ()
modifyStore modifier = do
     modify (\((store, handlers), interpretMode, returnFlag) ->
            ((modifier store, handlers), interpretMode, returnFlag))

getHandlers :: Interpret Handlers
getHandlers = do
    ((_, handlers), _, _) <- get
    return handlers

modifyHandlers :: (Handlers -> Handlers) -> Interpret ()
modifyHandlers modifier = do
     modify (\((store, handlers), interpretMode, returnFlag) ->
        ((store, modifier handlers), interpretMode, returnFlag))

addHandler :: EventHandler -> Interpret HandlerId
addHandler eventHandler = do
    (handlers, counter) <- getHandlers
    let handlerId = HandlerId counter
        newHandlerMap = Map.insert (HandlerId counter) (eventHandler, True) handlers
        newCounter = counter + 1
    modifyHandlers (\(_, _) -> (newHandlerMap, newCounter))
    return handlerId

getInterpretMode :: Interpret InterpretMode
getInterpretMode = do
    ((_, _), interpretMode, _) <- get
    return interpretMode

modifyInterpretMode :: (InterpretMode -> InterpretMode) -> Interpret ()
modifyInterpretMode modifier = do
     modify (\((store, handlers), interpretMode, returnFlag) ->
        ((store, handlers), modifier interpretMode, returnFlag))

getReturnFlag :: Interpret ReturnFlag
getReturnFlag = do
    ((_, _), _, returnFlag) <- get
    return returnFlag

modifyReturnFlag :: (ReturnFlag -> ReturnFlag) -> Interpret ()
modifyReturnFlag  modifier = do
     modify (\((store, handlers), interpretMode, returnFlag) ->
        ((store, handlers), interpretMode, modifier returnFlag))

useFuel :: Interpret ()
useFuel = do
    interpretMode <- getInterpretMode
    case interpretMode of
        Handler -> return ()
        Normal fuel ->
            if fuel <= 0
            then callCC $ \k -> do ContT $ \_ -> return (OOF (k ()))
            else modifyInterpretMode (\_ -> Normal $ fuel - 1)

lookupVar :: Id -> Interpret Value
lookupVar id = do
    store <- getStore
    case store of
        (c:cs, globalStore) ->
            case Map.lookup id c of
                Just val -> return val
                Nothing -> do
                    -- temporarily shrink the scope stack
                    modifyStore (\_ -> (cs, globalStore))
                    res <- lookupVar id
                    -- restore original environment
                    modifyStore (\_ -> store)
                    return res
        ([], globalStore) ->
            case Map.lookup id globalStore of
                Just (EExp exp) -> do
                    evalExp exp
                Just (EValue val) -> return val
                Nothing ->
                    return VVoid

lookupFun :: Id -> Interpret GlobalFun
lookupFun id = do
    (sig, _) <- ask
    case Map.lookup id sig of
        Just def  -> return def
        Nothing ->
            ContT $ \_ -> throwError $ show id ++ " not found"

putVar :: Id -> Value -> Interpret ()
putVar id val = do
    modifyStore (\(stack, globalStore) ->
            case stack of
                c:cs -> (Map.insert id val c:cs, globalStore)
                [] -> ([], Map.insert id (EValue val) globalStore)
        )

updateVar :: Id -> Value -> Interpret ()
updateVar id val = do
    (stack, globalStore) <- getStore
    let newStore =
            if stackContainsVar id stack then
                Just (updateStoreStack id val stack, globalStore)
            else do
                let updatedGlobal = updateGlobalStore id val globalStore
                case updatedGlobal of 
                    Just l -> 
                        Just (stack, l)
                    Nothing -> 
                        Nothing
    case newStore of 
        Just s -> 
            modifyStore (const s)
        Nothing -> 
            ContT $ \_ -> throwError $ "Variable \'" ++ show id ++ "\' not found in environment."

    where
        stackContainsVar id stack =
            case stack of
                c:cs ->
                    case Map.lookup id c of
                        Just _ -> True
                        Nothing -> stackContainsVar id cs
                [] -> False

        updateStoreStack id val stack =
                case stack of
                    (c:cs) ->
                        case Map.lookup id c of
                            Just _ -> Map.insert id val c:cs
                            Nothing ->
                                c:updateStoreStack id val cs
                    [] ->
                        stack
        updateGlobalStore id val globalStore = 
                case Map.lookup id globalStore of
                    Just _ ->
                        Just $ Map.insert id (EValue val) globalStore
                    Nothing ->
                        Nothing

newBlock :: Interpret ()
newBlock =
    modifyStore (\(store, globalStore) -> (Map.empty:store, globalStore))

popBlock :: Interpret ()
popBlock =
    modifyStore (\store ->
            case store of
                (c:cs, globalContext) -> (cs, globalContext)
                ([], globalContext) -> store
        )

emptyStore :: Interpret ()
emptyStore =
    modifyStore (\(storeStack, globalStore) -> ([], globalStore))

performFunctionCall :: [Arg] -> [Value] -> [Stmt] -> Interpret Value
performFunctionCall params values body = do
    -- Save current environment
    (currStoreStack, currGlobal) <- getStore
    currRetFlag <- getReturnFlag
    -- Make store scope stack with only the parameters needed for the functions
    emptyStore
    newBlock
    modifyReturnFlag (const False)
    mapM_ (\(ADecl _ x, v) -> putVar x v) (zip params values)
    val <- evalBlock body
    -- put old environment back
    modifyStore (\(_, newGlobalStore) -> (currStoreStack, newGlobalStore))
    c <- getStore
    modifyReturnFlag (const currRetFlag)
    return val

evalExp :: Exp -> Interpret Value
evalExp exp = do
    case exp of
        ETrue -> return $ VBool True
        EFalse -> return $ VBool False
        EInt n -> return $ VInt n
        EDouble d -> return $ VDouble d
        EString s -> return $ VString s
        ESigNum s ->
            let (PhoneNumber numStr) = s 
                numStrStripped = filter isNotTick numStr in
            return $ VSigNum (PhoneNumber numStrStripped, Specific numStrStripped)
            where 
                isNotTick '\'' = False
                isNotTick c = True
        EFilePath p ->
            return $ VFilePath p
        ESome expVal -> do
            val <- evalExp expVal
            return $ VSome val
        ENone ->
            return VNone
        EOk expVal -> do
            val <- evalExp expVal
            return $ VOk val
        EBad errExp -> do
            (VString str) <- evalExp errExp
            return $ VBad str
        ESkip -> return VVoid
        ELen exp -> do
            maybeList <- evalExp exp
            case maybeList of
                VList list ->
                    let listLen = toInteger (length list) in
                    return $ VInt listLen
        EIsEmpty exp -> do
            maybeList <- evalExp exp
            case maybeList of
                VList list ->
                    let isEmpty = null list in
                    return $ VBool isEmpty
        EHead exp -> do
            maybeList <- evalExp exp
            case maybeList of
                VList [] ->
                    ContT $ \_ -> throwError "Unable to get head of empty list"
                VList list ->
                    return $ head list
        ETail exp -> do
            maybeList <- evalExp exp
            case maybeList of
                VList [] ->
                    ContT $ \_ -> throwError "Unable to get tail of empty list"
                VList list ->
                    return $ VList $ tail list
        ELast exp -> do
            maybeList <- evalExp exp
            case maybeList of
                VList [] ->
                    ContT $ \_ -> throwError "Unable to get last of empty list"
                VList list ->
                    return $ last list
        EInitList exp -> do
            maybeList <- evalExp exp
            case maybeList of
                VList [] ->
                    ContT $ \_ -> throwError "Unable to get head of empty list"
                VList list ->
                    return $ VList $ init list
        EReverse exp -> do
            maybeList <- evalExp exp
            case maybeList of
                VList [] ->
                    ContT $ \_ -> throwError "Unable to get head of empty list"
                VList list ->
                    return $ VList $ reverse list
        ERemove exp1 exp2 -> do
            maybeList <- evalExp exp1
            maybeIndex <- evalExp exp2
            case maybeList of
                VList list -> do
                    let index =
                            case maybeIndex of
                                VInt n -> n
                    newVals <- removeAtIdx list index
                    return $ VList newVals
            where
                removeAtIdx :: [Value] -> Integer -> Interpret [Value]
                removeAtIdx list index =
                    if index >= toInteger (length list)
                        then ContT $ \_ -> throwError $ "Cannot remove at index " ++ show index ++ " for list of length " ++ show (length list)
                        else
                            let (_, newVals) =
                                    foldl (\(idx, accList) curr ->
                                        if idx == index
                                            then (idx+1, accList)
                                            else (idx+1, accList ++ [curr])) (0, []) list
                            in return newVals
        EId id -> do
            varResult <- lookupVar id
            case varResult of
                VVoid -> do
                    defResult <- lookupFun id
                    return $ VFun defResult
                val -> return val
        EApp exp args -> do
            maybeFun <- evalExp exp
            case maybeFun of
                VFun (GFun _ params _ body) -> do
                    arg_vals <- mapM evalExp args
                    performFunctionCall params arg_vals body
                _ -> ContT $ \_ -> throwError "Cannot apply arguments to non-function."
        EOnReceive exp numExp -> do
            fun <- evalExp exp
            (VSigNum taggedNum) <- evalExp numExp -- TODO maybe check tag here?
            case fun of
                VFun fun -> do
                    handlerId <- addHandler $ Receive (fun, taggedNum)
                    return $ VHandlerId handlerId
                _ -> ContT $ \_ -> throwError "OnReceive requires function"
        EOnTimeOut funExp timerExp -> do
            (VInt time) <- evalExp timerExp
            currentTime <- liftIO getCurrentTime
            maybeFun <- evalExp funExp
            case maybeFun of
                VFun fun -> do
                    handlerId <- addHandler $ TimeOut (fun, [], currentTime, time)
                    return $ VHandlerId handlerId
        EOnTimeOutArgs funExp timerExp argExps -> do
            (VInt time) <- evalExp timerExp
            currentTime <- liftIO getCurrentTime
            argVals <- mapM evalExp argExps
            maybeFun <- evalExp funExp
            case maybeFun of
                VFun fun -> do
                    handlerId <- addHandler $ TimeOut (fun, argVals, currentTime, time)
                    return $ VHandlerId handlerId

        EList exps -> do
            vals <- mapM evalExp exps
            return $ VList vals
        EIndex exp1 exp2 -> do
            maybeList <- evalExp exp1
            maybeIndex <- evalExp exp2
            let list =
                    case maybeList of
                        VList vals ->
                            vals
            let index =
                    case maybeIndex of
                        VInt n -> n
            case maybeFind list index of
                Just val -> return val
                Nothing -> ContT $ \_ -> throwError $ "Trying to acces index "
                                                    ++ show index ++ " for list of length " ++ show (length list)
            where
                maybeFind xs n =
                    case (n, xs) of
                        (_, []) -> Nothing
                        (0, x:xs') -> Just x
                        (_, x:xs') -> maybeFind xs' (n-1)
        EIsSome opt -> do
            optVal <- evalExp opt
            case optVal of
                VSome _ -> return $ VBool True
                VNone -> return $ VBool False
        EIsNone opt -> do
            optVal <- evalExp opt
            case optVal of
                VNone -> return $ VBool True
                VSome _ -> return $ VBool False
        EGetOpt opt -> do
            optVal <- evalExp opt
            case optVal of
                VSome val ->
                    return val
        EMatchOpt opt nCase sCase -> do
            optVal <- evalExp opt
            case optVal of
                VSome val -> do
                    fun <- evalExp sCase
                    case fun of
                        VFun (GFun _ params _ body) -> do
                            performFunctionCall params [val] body
                VNone -> do
                    fun <- evalExp nCase
                    case fun of
                        VFun (GFun _ params _ body) -> do
                            performFunctionCall params [] body
        EIsOk res -> do
            resVal <- evalExp res
            case resVal of
                VOk _ -> return $ VBool True
                VBad _ -> return $ VBool False
        EIsBad res -> do
            resVal <- evalExp res
            case resVal of
                VBad _ -> return $ VBool True
                VOk _ -> return $ VBool False
        EGetRes res -> do
            resVal <- evalExp res
            case resVal of
                VOk val ->
                    return val
                VBad _ -> ContT $ \_ -> throwError "Cannot get result of bad result instance"
        EGetErr res -> do
            resVal <- evalExp res
            case resVal of
                VOk val ->
                    ContT $ \_ -> throwError "Cannot get error of ok result instance"
                VBad err -> return $ VString err
        EMatchRes res bCase oCase -> do
            resVal <- evalExp res
            case resVal of
                VOk val -> do
                    fun <- evalExp oCase
                    case fun of
                        VFun (GFun _ params _ body) -> do
                            performFunctionCall params [val] body
                VBad err -> do
                    fun <- evalExp bCase
                    case fun of
                        VFun (GFun _ params _ body) -> do
                            performFunctionCall params [VString err] body
        EPIncr e -> do
            val <- evalExp e
            case val of
                VInt n -> do
                    let newVal = VInt (n+1)
                    updateVar (case e of EId id -> id; _ -> error "Expected identifier") newVal
                    return $ VInt n
                _ -> ContT $ \_ -> throwError "Increment operator requires integer"
        EPDecr e -> do
            val <- evalExp e
            case val of
                VInt n -> do
                    let newVal = VInt (n-1)
                    updateVar (case e of EId id -> id; _ -> error "Expected identifier") newVal
                    return $ VInt n
                _ -> ContT $ \_ -> throwError "Decrement operator requires integer"
        EIncr e -> do
            val <- evalExp e
            case val of
                VInt n -> do
                    let newVal = VInt (n+1)
                    updateVar (case e of EId id -> id; _ -> error "Expected identifier") newVal
                    return newVal
                _ -> ContT $ \_ -> throwError "Increment operator requires integer"
        EDecr e -> do
            val <- evalExp e
            case val of
                VInt n -> do
                    let newVal = VInt (n-1)
                    updateVar (case e of EId id -> id; _ -> error "Expected identifier") newVal
                    return newVal
                _ -> ContT $ \_ -> throwError "Decrement operator requires integer"
        ETimes e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VInt n1, VInt n2) -> return $ VInt (n1 * n2)
                _ -> ContT $ \_ -> throwError "Multiplication requires integer"
        EDiv e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VInt n1, VInt n2) -> return $ VInt (n1 `div` n2)
                _ -> ContT $ \_ -> throwError "Division requires integer"
        EPlus e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VInt n1, VInt n2) -> return $ VInt (n1 + n2)
                (VString s1, VString s2) -> return $ VString (s1 ++ s2)
                _ -> ContT $ \_ -> throwError "Addition requires integer"
        EMinus e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VInt n1, VInt n2) -> return $ VInt (n1 - n2)
                _ -> ContT $ \_ -> throwError "Subtraction requires integer"
        EConcat exp1 exp2 -> do
            maybeList1 <- evalExp exp1
            maybeList2 <- evalExp exp2
            case (maybeList1, maybeList2) of
                (VList list1, VList list2) -> return $ VList $ list1 ++ list2
        ECons exp1 exp2 -> do
            elem <- evalExp exp1
            list <- evalExp exp2
            case list of
                VList l ->
                    return $ VList $ elem : l
        ELt e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VInt n1, VInt n2) -> return $ VBool (n1 < n2)
                _ -> ContT $ \_ -> throwError "Less than requires integer"
        EGt e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VInt n1, VInt n2) -> return $ VBool (n1 > n2)
                _ -> ContT $ \_ -> throwError "Greater than requires integer"
        ELtEq e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VInt n1, VInt n2) -> return $ VBool (n1 <= n2)
                _ -> ContT $ \_ -> throwError "Less than or equal requires integer"
        EGtEq e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VInt n1, VInt n2) -> return $ VBool (n1 >= n2)
                _ -> ContT $ \_ -> throwError "Greater than or equal requires integer"
        EEq e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            return $ VBool $ v1 == v2
        ENEq e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            return $ VBool $ v1 /= v2
        EAnd e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VBool b1, VBool b2) -> return $ VBool (b1 && b2)
                _ -> ContT $ \_ -> throwError "Logical AND requires boolean"
        EOr e1 e2 -> do
            v1 <- evalExp e1
            v2 <- evalExp e2
            case (v1, v2) of
                (VBool b1, VBool b2) -> return $ VBool (b1 || b2)
                _ -> ContT $ \_ -> throwError "Logical OR requires boolean"
        ETuple exp1 exp2 -> do
            val1 <- evalExp exp1
            val2 <- evalExp exp2
            return $ VTuple (val1, val2)
        EFst exp -> do
            tup <- evalExp exp
            case tup of
                VTuple (val1, _) -> return val1
        ESnd exp -> do
            tup <- evalExp exp
            case tup of
                VTuple (_, val2) -> return val2
        EPrompt -> do
            str <- liftIO getLine
            return $ VString str
        EPromptSpec typ -> do
            let iTyp = elaborateType typ
            interimStr <- liftIO getLine
            let encodedStr = inputToEncoded iTyp interimStr
            case decodeAeson encodedStr of
                Ok val ->
                    if typesEqual (toType val) iTyp then
                        case val of
                            VSigNum (num, tag) -> return $ VOk $ VSigNum (num, UserDefined)
                            _ -> return $ VOk val
                    else
                        do
                            return $ VBad $ interimStr ++ " is not a valid " ++ show typ
                Bad e -> do
                    return $ VBad $ interimStr ++ " is not a valid " ++ show typ
        EReadFile pathExp typ -> do
            (VFilePath path) <- evalExp pathExp
            (_, accessRecord) <- ask
            let violation = checkAccess accessRecord (ReadFrom path) -- implement uncheckedType
            case violation of
                Bad errMsg -> ContT $ \_ -> throwError $ "Access violation: " ++ errMsg
                Ok (CheckedPath wholePath) -> do
                        fileContent <- liftIO $
                                    readFile wholePath `catch` \e -> do
                                        let err = show (e :: IOException)
                                        putStrLn $ "Failed to read file: " ++ err
                                        return ""
                        let errStr p t = "Could not decode contents of file: " ++ wholePath ++ " as " ++ show typ
                        case decodeAeson fileContent of
                            Ok val -> do
                                if typesEqual (toType val) (elaborateType typ) then
                                    case val of
                                        VSigNum (num, Unspecified) -> return $ VOk $ VSigNum (num, ReadFromFile)
                                        VSigNum (num, tag) -> return $ VOk $ VSigNum (num, tag)
                                        _ -> return $ VOk val
                                else
                                    return $ VBad $ errStr wholePath typ
                            Bad e -> do
                                return $ VBad $ errStr wholePath typ


evalStmt :: Stmt -> Interpret Value
evalStmt stmt = do
    useFuel
    case stmt of
        SExp exp ->
            evalExp exp
        SInit typ id exp -> do
            val <- evalExp exp
            putVar id val
            return VVoid
        SReturn exp -> do
            modifyReturnFlag (const True)
            evalExp exp
        SWhile exp stmt -> do
            val <- evalExp exp
            case val of
                VBool True -> do
                    evalStmt stmt
                    evalStmt (SWhile exp stmt)
                VBool False -> return VVoid
                _ -> ContT $ \_ -> throwError "While condition must be boolean"
        SBlock stmts -> do
            newBlock
            val <- evalBlock stmts
            popBlock
            return val
        SIfElse exp stmt1 stmt2 -> do
            val <- evalExp exp
            case val of
                VBool True -> evalStmt stmt1
                VBool False -> evalStmt stmt2
                _ -> ContT $ \_ -> throwError "If condition must be boolean"
        SSend msgExp numExp -> do
            message <- evalExp msgExp
            (VSigNum taggedNum) <- evalExp numExp
            (_, accessRecord) <- ask
            let violation = checkAccess accessRecord (SendTo [taggedNum])
            case violation of
                Bad errMsg -> ContT $ \_ -> throwError $ "Access violation: " ++ errMsg
                Ok (CheckedNumbers nums) -> do
                            case encodeValue message of
                                Bad err -> ContT $ \_ -> throwError ("Send error: " ++ err)
                                Ok encoded -> do
                                    callCC $ \k ->
                                        ContT $ \_ -> return (Send (k (), encoded, nums))
                            return VVoid
        SPrint exp -> do
            val <- evalExp exp
            liftIO $ putStr (Types.toString val)
            liftIO $ hFlush stdout
            return VVoid
        SPrintln exp -> do
            val <- evalExp exp
            liftIO $ putStrLn (Types.toString val)
            return VVoid
        SRemoveHandler exp -> do
            maybeHandlerId <- evalExp exp
            case maybeHandlerId of
                VHandlerId handlerId -> do
                    modifyHandlers (\(handlers, counter) -> (Map.delete handlerId handlers, counter))
                    return VVoid
        SRef exp -> do
            maybeHandlerId <- evalExp exp
            case maybeHandlerId of
                VHandlerId handlerId -> do
                    modifyHandlers (\(handlers, counter) -> (Map.adjust (\(handler, _) -> (handler, True)) handlerId handlers, counter))
                    return VVoid
        SUnref exp -> do
            maybeHandlerId <- evalExp exp
            case maybeHandlerId of
                VHandlerId handlerId -> do
                    modifyHandlers (\(handlers, counter) -> (Map.adjust (\(handler, _) -> (handler, False)) handlerId handlers, counter))
                    return VVoid
        SWriteFile contentExp pathExp -> do
            content <- evalExp contentExp
            (VFilePath path) <- evalExp pathExp
            (_, accessRecord) <- ask
            let violation = checkAccess accessRecord (WriteTo path)
            case violation of
                Bad errMsg -> ContT $ \_ -> throwError $ "Access violation: " ++ errMsg
                Ok (CheckedPath wholePath) -> do
                            case encodeValue content of
                                Bad err -> ContT $ \_ -> throwError ("Error encode value, when writing to file: " ++ err)
                                Ok encoded -> do
                                    let dirPath = takeDirectory wholePath
                                    liftIO $ createDirectoryIfMissing True dirPath
                                    liftIO $ writeFile wholePath encoded
                                    return VVoid
        SAssign exp1 exp2 ->
            case exp1 of
                EId id -> do
                    v2 <- evalExp exp2
                    updateVar id v2
                    return VVoid
                EIndex exp1' exp2' -> do
                    maybeList <- evalExp exp1'
                    maybeIndex <- evalExp exp2'
                    let list =
                            case maybeList of
                                VList vals ->
                                    vals
                    let index =
                            case maybeIndex of
                                VInt n -> n
                    val <- evalExp exp2
                    newVals <- replaceAtIdx list index val
                    case exp1' of
                        EId id -> do
                            updateVar id (VList newVals)
                            return VVoid
                        EList _ ->
                            return $ VList newVals
                _ -> ContT $ \_ -> throwError "Assignment requires variable"
            where
                replaceAtIdx :: [Value] -> Integer -> Value -> Interpret [Value]
                replaceAtIdx list index val =
                    if index >= toInteger (length list)
                        then ContT $ \_ -> throwError $ "Cannot insert at index " ++ show index ++ " for list of length " ++ show (length list)
                        else
                            let (_, newVals) =
                                    foldl (\(idx, accList) curr ->
                                        if idx == index
                                            then (idx+1, accList ++ [val])
                                            else (idx+1, accList ++ [curr])) (0, []) list
                            in return newVals

evalBlock :: [Stmt] -> Interpret Value
evalBlock stmts = do
    foldM (\prevRes stmt -> do
            returnFlag <- getReturnFlag
            if returnFlag
                then return prevRes
                else evalStmt stmt
        ) VVoid stmts

makeSig :: [GlobalFun] -> Sig
makeSig = foldl (\sigAcc gFun ->
        case gFun of
            GFun id args typ body ->
                Map.insert id gFun sigAcc
    ) Map.empty

makeGlobalVars :: [GlobalVar] -> GlobalStore
makeGlobalVars =
    foldl (\storeAcc gVar ->
        case gVar of
            GInit typ id exp ->
                Map.insert id (EExp exp) storeAcc
    ) Map.empty

handleHandler :: Adapter -> RuntimeEnv -> (VarStore, Handlers) -> (HandlerId, EventHandler)
                 -> TriedReceive -> IO (Err (VarStore, Handlers))
handleHandler adapter reader ((storeStack, globalStore), handlers) (handlerId, handler) triedReceive =
    case handler of
        Receive (GFun funId args typ body, taggedNum) -> do
            case triedReceive of
                GotSomething (msg, number) -> do
                    let (_, accessRecord) = reader
                    let violation = checkAccess accessRecord (ReceiveFrom taggedNum)
                    case violation of
                        Bad errMsg -> return $ Bad $ "Access violation: " ++ errMsg
                        Ok (CheckedNumbers [allowedNumber]) -> do
                            let (PhoneNumber num) = allowedNumber
                            if number == num then
                                case decodeAeson msg of
                                    Ok uncheckedVal -> do
                                        let argTyp =
                                                case args of
                                                    [ADecl t _] -> t
                                                    ADecl t _ : _ -> t
                                        if toType uncheckedVal == elaborateType argTyp then do
                                            let val =
                                                    case uncheckedVal of
                                                        VSigNum (num, _) -> VSigNum (num, ReceiveAsMessage)
                                                        _ -> uncheckedVal
                                            let storeWithParam =
                                                    case args of
                                                        [ADecl _ id] -> ([Map.insert id val Map.empty], globalStore)
                                                        [ADecl _ id1, ADecl _ id2] ->
                                                            let envId1 = Map.insert id1 val Map.empty
                                                                numVal = VSigNum taggedNum
                                                            in ([Map.insert id2 numVal envId1], globalStore)
                                            let newStore = (storeWithParam, handlers)
                                            res <- interpret' adapter (GFun funId [] typ body) reader newStore Handler
                                            case res of
                                                Ok (_, ((_, newGlobalStore), newHandlers)) -> do
                                                    let updatedGlobalStore = (storeStack, newGlobalStore)
                                                    return $ Ok (updatedGlobalStore, newHandlers)
                                                Bad err -> return $ Bad err
                                        else do
                                            return $ Ok ((storeStack, globalStore), handlers)
                                    Bad err -> do
                                        -- If decoding fails, an ordinary message was received outside of signalscript
                                        -- thus the program should ignore it TODO: maybe this should be handled in adapter?
                                        return $ Ok ((storeStack, globalStore), handlers)
                            else
                                return $ Ok ((storeStack, globalStore), handlers)
                _ ->
                    return $ Ok ((storeStack, globalStore), handlers)
        TimeOut (action, argVals, timeStamp, wait) -> do
            currentTime <- getCurrentTime
            let (GFun funId args typ body) = action
            let threshold = addUTCTime (fromIntegral wait) timeStamp
            if currentTime >= threshold then do
                let storeStackWithParams = [foldl (\acc (ADecl _ id, v) -> Map.insert id v acc) Map.empty (zip args argVals)]
                res <- interpret' adapter (GFun funId [] typ body) reader ((storeStackWithParams, globalStore), handlers) Handler
                case res of
                    Bad e -> return $ Bad e
                    Ok (_, (newStore, (newHandlers, newCounter))) ->
                        let newHandlers' = (Map.delete handlerId newHandlers, newCounter)
                        in return $ Ok (newStore, newHandlers')
            else
                return $ Ok ((storeStack, globalStore), handlers)

iterateHandlers :: Adapter -> RuntimeEnv -> (VarStore, Handlers) -> IO (Err (VarStore, Handlers))
iterateHandlers adapter reader (store, (handlers, counter)) = do
    res <- foldM
            (\acc (handlerId, (handler, isReffed)) -> case acc of
                Bad e -> return $ Bad e
                Ok (accEnv, accMsg) -> do
                    triedReceive <-
                            case (handler, accMsg) of
                                (Receive _, NotTried) -> do
                                    received <- adapterReceive adapter -- Only try to receive a message if there is a receive handler, and it hasn't already been "received" in this looping.
                                    case received of
                                        Nothing -> return GotNothing
                                        Just m -> return (GotSomething m)
                                _ -> return accMsg
                    res <- handleHandler adapter reader accEnv (handlerId, handler) triedReceive
                    case res of
                        Bad e -> return $ Bad e
                        Ok newStoreWHandlers -> do
                            return $ Ok (newStoreWHandlers, triedReceive)
            ) (Ok ((store, (handlers, counter)), NotTried)) (Map.toList handlers)
    case res of
        Bad e -> return $ Bad e
        Ok (storeWHandlersRes, _) -> return $ Ok storeWHandlersRes

freshFuel = 1000

interpret' :: Adapter -> GlobalFun -> RuntimeEnv -> (VarStore, Handlers) -> InterpretMode -> IO (Err (Value, (VarStore, Handlers)))
interpret' adapter def reader storeWHandlers interpretMode = loop (interp def) [] reader (storeWHandlers, interpretMode)
  where
    -- loop that handles both fresh defs and suspended computations
    loop :: Interpret Value -> [MVar ()] -> RuntimeEnv -> ((VarStore, Handlers), InterpretMode) -> IO (Err (Value, (VarStore, Handlers)))
    loop computation mvars reader ((store, handlers), fuel) = do
        let contTResult = runContT computation (return . Done)
        finalResult <- runExceptT (runRWST contTResult reader ((store, handlers), fuel, False))
        case finalResult of
          Bad e -> return (Bad e)

          Ok (res, ((newStore, newHandlers), interpretMode, returnFlag), ()) -> do
            case res of
                Done val -> do
                    mapM_ takeMVar mvars
                    return $ Ok (val, (newStore, newHandlers))
                OOF suspended -> do
                    maintenanceRes <- iterateHandlers adapter reader (newStore, newHandlers)
                    case maintenanceRes of
                        Ok (newStore', newHandlers')  -> do
                            loop suspended mvars reader ((newStore', newHandlers'), Normal freshFuel) -- resume with reset fuel
                        Bad err ->
                            return $ Bad err
                Send (continuation, msg, numbers) -> do
                    let numberStrs = map (\(PhoneNumber num) -> num) numbers
                    mvar <- liftIO newEmptyMVar
                    forkFinally
                        (adapterSend adapter msg numberStrs)
                        (\_ -> putMVar mvar ())

                    loop continuation (mvar : mvars) reader ((newStore, newHandlers), interpretMode)

    -- interpreter action for a function
    interp :: GlobalFun -> Interpret Value
    interp defn =
      case defn of
        GFun _ args _ body ->
            case args of
                [] -> do
                    newBlock
                    evalBlock body
                _ -> ContT $ \_ -> throwError "Main function must have no arguments"

handlersDone :: Map HandlerId (EventHandler, Referenced) -> Bool
handlersDone handlerMap = do
    Map.null handlerMap || not (Map.foldl (\accBool (_, isReffed) -> isReffed || accBool) False handlerMap) -- Maybe clean this up

interpret :: Adapter -> AccessRecord -> Program -> IO (Err Value)
interpret adapter accessRecord (PDefs vars funs) = do
    let globalVars = makeGlobalVars vars
    let sig = makeSig funs
    let mainFun = Map.lookup (Id "main") sig
    case mainFun of
        Just def -> do
            res <- interpret' adapter def (sig, accessRecord) (([], globalVars), (Map.empty, 0)) (Normal freshFuel)
            case res of
                Ok (val, (context, (handlers, counter)) ) -> do
                    _ <- handlerLoop sig (context, (handlers, counter))
                    return $ Ok val
                Bad err -> return $ Bad err
        Nothing -> return $ Bad "No main fun"
    where
        handlerLoop :: Sig -> (VarStore, Handlers) -> IO ()
        handlerLoop sig storeWHandlers = do
            newStoreResult <- iterateHandlers adapter (sig, accessRecord) storeWHandlers
            case newStoreResult of
                Ok (store'', (newHandlers, newCounter)) ->
                    if handlersDone newHandlers then return () else handlerLoop sig (store'', (newHandlers, newCounter))
                Bad e -> putStrLn e
