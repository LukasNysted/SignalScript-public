module Types where  
import AbsSignalScript
import Data.List (intercalate)
import Data.Time
import Control.Monad.Trans.Cont
import Control.Monad.RWS
import Control.Monad.Except
import Data.Map (Map, toList)
import Data.Char (toLower)
import AccessRecord(Specifier, AccessRecord, TaggedSigNum)

type Interpret = ContT ContinuationResult (RWST RuntimeEnv () RuntimeState (ExceptT String IO))

type Handlers = (Map HandlerId (EventHandler, Referenced), Integer)
type ReturnFlag = Bool
type Referenced = Bool
type SideEffects = [SideEffect]
type Sig = Map Id GlobalFun
type RuntimeEnv = (Sig, AccessRecord)
type GlobalStore = Map Id ExpOrValue
type ScopeStack = [Map Id Value]
type VarStore = (ScopeStack, GlobalStore)
type RuntimeState = ((VarStore, Handlers), InterpretMode, ReturnFlag)

newtype HandlerId = HandlerId Integer
    deriving (Eq, Ord, Show)

data Value
    = VBool Bool
    | VInt Integer
    | VDouble Double
    | VString String
    | VVoid
    | VFun GlobalFun
    | VList [Value]
    | VHandlerId HandlerId
    | VTuple (Value, Value)
    | VSigNum TaggedSigNum
    | VFilePath AbsSignalScript.FilePath
    | VSome Value
    | VNone
    | VOk Value
    | VBad String
    deriving (Eq, Show)

data EventHandler
    = Receive (GlobalFun, TaggedSigNum)
    | TimeOut (GlobalFun, [Value], UTCTime, Integer)
    deriving (Eq)

data InterpretMode
    = Normal Int
    | Handler

data SideEffect
    = SendEffect String
    | PrintEffect String
    deriving (Eq)

data ContinuationResult
    = OOF (Interpret Value)
    | Done Value
    | Send (Interpret Value, String, [PhoneNumber])

data ExpOrValue
    = EExp Exp
    | EValue Value
    deriving (Show, Eq)

data TriedReceive
    = NotTried
    | GotNothing
    | GotSomething (String, String)
    deriving (Show)

data IType
    = IBool
    | IDouble
    | IInt
    | IString
    | IVoid
    | IFun [IType] IType
    | IList IType
    | ITuple IType IType
    | IEventHandler
    | ISignum
    | IFilePath
    | IOption IType
    | IResult IType
    -- Internal-only constructors
    | IWildcard  
    deriving (Eq, Show, Read)

elaborateType :: Type -> IType
elaborateType t =
    case t of
        Tbool -> IBool
        Tdouble -> IDouble
        Tint -> IInt
        Tstring -> IString
        Tvoid -> IVoid
        Tfun args ret -> IFun (map elaborateType args) (elaborateType ret)
        Tlist t1 -> IList (elaborateType t1)
        Ttuple t1 t2 -> ITuple (elaborateType t1) (elaborateType t2)
        TeventHandler -> IEventHandler
        Tsignum -> ISignum
        Tfilepath -> IFilePath
        Toption t1 -> IOption (elaborateType t1)
        Tres t1 -> IResult (elaborateType t1)

inputToEncoded :: IType -> String -> String
inputToEncoded typ inputStr = 
    let interimStr = 
            case typ of 
                IBool -> map toLower inputStr
                IDouble -> inputStr
                IInt -> inputStr
                IString -> "\"" ++ inputStr ++ "\""
                IVoid -> inputStr
                IFun [ts] t -> inputStr
                IList t -> inputStr
                ITuple t1 t2 -> 
                    let str = filter (\c -> c /= '(' && c /= ')') inputStr
                    in "[" ++ str ++ "]"
                IEventHandler -> inputStr
                ISignum -> "\"" ++ inputStr ++ "\""
                IFilePath -> "\"" ++ inputStr ++ "\""
                IOption t -> inputStr
                IResult t -> inputStr
                -- Internal-only constructors
                IWildcard -> inputStr  
    in "{\"_type\":\"" ++ show typ ++ "\",\"value\":" ++ interimStr ++ "}"

showContext :: VarStore -> String
showContext ctx =
    let (stack, globalCtx) = ctx
        in "Stack:\n" ++ concatMap showFrame stack ++ "\nGlobal Context:\n" ++ showFrame globalCtx
    where
        showFrame frame =
            concatMap (\(Id idStr, val) -> "  " ++ idStr ++ " = " ++ show val ++ "\n") (Data.Map.toList frame)

toString :: Value -> String
toString (VBool b) = show b
toString (VInt n) = show n
toString (VDouble d) = show d
toString (VString s) = s 
toString VVoid = "void"
toString (VFun (GFun (Id id) args typ body)) =
            id ++ " " ++ "(" ++ intercalate ", " (map (\(ADecl typ _) -> Prelude.show typ ) args) ++ ")"
toString (VList vals) = "[" ++ intercalate ", " (map Types.toString vals) ++ "]"
toString (VTuple (val1, val2)) = "(" ++ Types.toString val1 ++ ", " ++ Types.toString val2 ++ ")"
toString (VHandlerId (HandlerId hId)) = "handler" ++ show hId
toString (VSigNum (PhoneNumber num, spec)) = num
toString (VFilePath (AbsSignalScript.FilePath path)) = path
toString (VSome v) = "some(" ++ toString v ++ ")"
toString VNone = "none"
toString (VOk v) = "ok(" ++ toString v ++ ")"
toString (VBad err) = "bad(" ++ err ++ ")"

toType :: Value -> IType
toType (VBool _) = IBool
toType (VInt _) = IInt
toType (VDouble _) = IDouble
toType (VString _) = IString
toType VVoid = IVoid
toType (VFun (GFun _ args typ _)) = IFun (map (\(ADecl t _) -> elaborateType t) args) (elaborateType typ)
toType (VList vals) = IList (if null vals then IWildcard else toType (head vals)) 
toType (VTuple (v1, v2)) = ITuple (toType v1) (toType v2) 
toType (VHandlerId _) = IEventHandler 
toType (VSigNum _) = ISignum
toType (VFilePath _) = IFilePath
toType (VSome val) = IOption (toType val)
toType VNone = IOption IWildcard
toType (VOk val) = IResult (toType val)
toType (VBad _) = IResult IWildcard

typesEqual :: IType -> IType -> Bool
typesEqual (IResult IWildcard) (IResult _) = True
typesEqual (IResult _) (IResult IWildcard) = True
typesEqual (IResult innerT1) (IResult innerT2) = typesEqual innerT1 innerT2
typesEqual (IOption IWildcard) (IOption _) = True
typesEqual (IOption _) (IOption IWildcard) = True
typesEqual (IOption innerT1) (IOption innerT2) = typesEqual innerT1 innerT2
typesEqual (ITuple t11 t12) (ITuple t21 t22) = typesEqual t11 t21 && typesEqual t21 t22
typesEqual (IList t1) (IList t2) = typesEqual t1 t2
typesEqual (IFun ts1 r1) (IFun ts2 r2) = foldl (\acc (t1,t2)-> acc && typesEqual t1 t2) True (zip ts1 ts2) && typesEqual r1 r2
typesEqual t1 t2 = t1 == t2
