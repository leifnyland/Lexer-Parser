import Data.Char


type Vars = String

data AExpr = Var Vars | Const Integer                        -- Arithmetic Expressions
           | Add AExpr AExpr | Sub AExpr AExpr
           | Mul AExpr AExpr | Div AExpr AExpr
    deriving Show

data BExpr = TT | FF                                        -- Boolean Expressions
           | And BExpr BExpr | Or BExpr BExpr | Not BExpr
           | Eql AExpr AExpr                                -- equality of arithmetic expressions
           | Lt AExpr AExpr                                 -- true if first is less than second
           | Lte AExpr AExpr                                -- true if first is less than or equal to second
    deriving Show

data Instr = Assign Vars AExpr                              -- assignment
           | IfThenElse BExpr Instr Instr                   -- conditional
           | While BExpr Instr                              -- looping construct
           | Do [Instr]                                     -- a block of instructions
           | Nop                                            -- the "do nothing" instruction
           | Return AExpr                                   -- the final value to return
    deriving Show

type Env = [(Vars, Integer)]

-- update (x,v) e sets the value of x to v and keeps other variables in e the same
update :: (Vars, Integer) -> Env -> Env
update (var, val) [] = [(var, val)]
update (var, val) ((var', val'):ex) | var == var' = (var, val):ex
                                    | otherwise   = (var', val'):(update (var, val) ex)

-- q1
evala :: Env -> AExpr -> Integer
evala env (Var x)     = case lookup x env of
    Just val -> val
    Nothing  -> error("variable not found in environment: " ++ x)
evala env (Const n)   = n
evala env (Add e1 e2) = (evala env e1) + (evala env e2)
evala env (Sub e1 e2) = (evala env e1) - (evala env e2)
evala env (Mul e1 e2) = (evala env e1) * (evala env e2)
evala env (Div e1 e2) = (evala env e1) `div` (evala env e2)

evalb :: Env -> BExpr -> Bool
evalb env (TT) = True
evalb env (FF) = False
evalb env (And e1 e2) = (evalb env e1) && (evalb env e2)
evalb env (Or e1 e2)  = (evalb env e1) || (evalb env e2)
evalb env (Not e1)    = not (evalb env e1)
evalb env (Eql e1 e2) = (evala env e1) == (evala env e2)
evalb env (Lt e1 e2)  = (evala env e1) < (evala env e2)
evalb env (Lte e1 e2) = (evala env e1) <= (evala env e2)

-- q2
exec :: Instr -> Env -> Env
exec (Assign var e) env                           = update (var, (evala env e)) env
exec (IfThenElse be1 i1 i2) env | (evalb env be1) = exec i1 env
                                | otherwise       = exec i2 env
exec (While be1 i1) env | (evalb env be1)         = exec (While be1 i1) (exec i1 env)  -- execute the while loop on the env produced by the instruction
                        | otherwise               = env
exec (Do []) env                                  = env
exec (Do (i:is)) env                              = exec (Do is) (exec i env)          -- execute the tail on the env produced by the first instruction
exec (Nop) env                                    = env
exec (Return ae) env                              = update ("", (evala env ae)) env

execList :: [Instr] -> Env -> Env
execList [] env = env
execList (i:is) env = execList is (exec i env)

run :: [Instr] -> Integer
run p = case lookup "" (execList p []) of
            Just x -> x
            Nothing -> error "No value returned."


data Keywords = IfK | ThenK | ElseK | WhileK | NopK | ReturnK deriving Show
data UOps = NotOp deriving Show
data BOps = AddOp | SubOp | MulOp | DivOp
          | AndOp | OrOp | EqlOp | LtOp | LteOp
    deriving Show
data Token = VSym String | CSym Integer | BSym Bool
           | LPar | RPar | LBra | RBra | Semi
           | UOp UOps | BOp BOps | AssignOp
           | Keyword Keywords
           | Err String
           | PA AExpr | PB BExpr | PI Instr | Block [Instr]
    deriving Show

lexer :: String -> [Token]
lexer ""                               = []
lexer ('+':xs)                         = BOp AddOp                             : lexer xs
lexer ('-':xs)                         = BOp SubOp                             : lexer xs
lexer ('*':xs)                         = BOp MulOp                             : lexer xs
lexer ('/':'\\':xs)                    = BOp AndOp                             : lexer xs -- order dependant
lexer ('/':xs)                         = BOp DivOp                             : lexer xs -- order dependant
lexer ('\\':'/':xs)                    = BOp OrOp                              : lexer xs
lexer ('!':xs)                         = UOp NotOp                             : lexer xs
lexer ('=':'=':xs)                     = BOp EqlOp                             : lexer xs 
lexer ('<':'=':xs)                     = BOp LteOp                             : lexer xs -- order dependant
lexer ('<':xs)                         = BOp LtOp                              : lexer xs -- order dependant
lexer (':':'=':xs)                     = AssignOp                              : lexer xs
lexer ('(':xs)                         = LPar                                  : lexer xs
lexer (')':xs)                         = RPar                                  : lexer xs
lexer ('[':xs)                         = LBra                                  : lexer xs
lexer (']':xs)                         = RBra                                  : lexer xs
lexer (';':xs)                         = Semi                                  : lexer xs
lexer ('w':'h':'i':'l':'e':xs)         = Keyword WhileK                        : lexer xs
lexer ('i':'f':xs)                     = Keyword IfK                           : lexer xs
lexer ('t':'h':'e':'n':xs)             = Keyword ThenK                         : lexer xs
lexer ('e':'l':'s':'e':xs)             = Keyword ElseK                         : lexer xs
lexer ('n':'o':'p':xs)                 = Keyword NopK                          : lexer xs
lexer ('r':'e':'t':'u':'r':'n':xs)     = Keyword ReturnK                       : lexer xs
lexer ('T':'r':'u':'e':xs)             = (BSym True)                           : lexer xs     
lexer (x:xs) | isLower x = let (ys,zs) = span isAlphaNum xs in (VSym (x:ys))     : lexer zs     -- variables
lexer (x:xs) | isDigit x = let (ys,zs) = span isDigit xs in (CSym (read (x:ys))) : lexer zs     -- integer constant
lexer (x:xs) | isSpace x               =                                         lexer xs
lexer xs                               = [Err xs]

-- q4
readProg :: [Token] -> Either [Instr] String
readProg inp = case sr [] inp of 
    []             -> Left []
    (PI x:xs)      -> Left (map (\(PI x) -> x) (PI x:xs))
    s              -> Right ("error in parsing: " ++ (show s))


rank :: BOps -> Integer
rank AndOp = 5
rank OrOp = 5
rank EqlOp = 1
rank LtOp = 1
rank LteOp = 1
rank AddOp = 10
rank SubOp = 10
rank MulOp = 20
rank DivOp = 20

-- stack, queue, output
sr :: [Token] -> [Token] -> [Token]
--reduce phase
sr (VSym v:s) q             = sr (PA (Var v):s) q
sr (CSym n:s) q             = sr (PA (Const n):s) q
sr (BSym True:s) q          = sr (PB (TT):s) q
sr (BSym False:s) q         = sr (PB (FF):s) q
sr (RPar : PA e : LPar:s) q = sr (PA e:s) q
sr (RPar : PB e : LPar:s) q = sr (PB e:s) q
sr (RPar : PI e : LPar:s) q = sr (PI e:s) q
-- sr (RBra : Block xs : LBra:s) q = sr (Do xs:s) q
-- sr ()
sr (PA e1 : BOp AddOp : PA e2 : s) q = sr (PA (Add e2 e1) : s) q    -- Addition
sr (PA e1 : BOp MulOp : PA e2 : s) q = sr (PA (Mul e2 e1) : s) q    -- Subtraction
sr (PA e1 : BOp SubOp : PA e2 : s) q = sr (PA (Sub e2 e1) : s) q    -- 
sr (PA e1 : BOp DivOp : PA e2 : s) q = sr (PA (Div e2 e1) : s) q
sr (PB e1 : BOp AndOp : PB e2 : s) q = sr (PB (And e2 e1) : s) q
sr (PB e1 : BOp OrOp : PB e2 : s) q  = sr (PB (Or e2 e1) : s) q
sr (PA e1 : BOp EqlOp : PA e2 : s) q = sr (PB (Eql e2 e1) : s) q
sr (PA e1 : BOp LtOp : PA e2 : s) q = sr (PB (Lt e2 e1) : s) q
sr (PA e1 : BOp LteOp : PA e2 : s) q = sr (PB (Lte e2 e1) : s) q
sr (UOp NotOp : PB e1 : s) q         = sr (PB (Not e1) : s) q

sr (PI e2 : Keyword ElseK : PI e1 : Keyword ThenK : PB be1 : Keyword IfK : s) q = sr (PI (IfThenElse be1 e1 e2) : s) q
sr (PI i1 : PB b1 : Keyword WhileK : s) q                                       = sr (PI (While b1 i1) : s) q
sr (Keyword NopK : s) q                                                         = sr (PI (Nop) : s) q
sr (PA e1 : Keyword ReturnK : s) q                                              = sr (PI (Return e1) : s) q

sr (PA e1 : PA (Var v) : AssignOp : s) q = sr (PI (Assign v e1) : s) q
--shift phase
sr s (i:q) = sr (i:s) q
--exit
sr s [] = s
