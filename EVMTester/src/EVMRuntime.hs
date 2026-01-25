{-# LANGUAGE EmptyDataDecls, RankNTypes, ScopedTypeVariables #-}

module
  EVMRuntime(Int(..), integer_of_int, Num, Nat, nat_of_integer, integer_of_nat,
              Word, Bit0, Bit1, Num1, Set, Fset, Char, Fmap, Mapping, Schedule,
              Push_size, Push_op, Mnemonic, Account_ext, Evm_state_ext,
              Evm_env_ext, Call_frame_ext, Exec_result, Opcode_entry_ext, pc,
              get_pc, gas, get_gas, stack, balancea, accessed_addresses,
              accounts, get_account, get_storage, get_storage_slot,
              accessed_storage_keys, return_data, errora, selfdestruct_set,
              new_accounts, gas_refund, call_depth, memory, logs, halted,
              get_balance, get_Tstorage_slot, test_exec_loop, make_run,
              has_error, is_halted, int_to_word8, word8_of_int, word8_to_int,
              explode, get_nonce_int, debug_gas_info, get_call_depth,
              get_gas_refund, get_logs_count, get_stack_list, int_to_word160,
              int_to_word256, word160_to_int, word160_to_nat, word256_to_int,
              word256_to_nat, get_balance_int, debug_create_addr,
              finalize_balances, stack_to_int_list, bytes_to_mnemonics,
              get_accessed_slots, get_return_data_size, test_str_to_mnemonics,
              get_accessed_addresses)
  where {

import Prelude ((==), (/=), (<), (<=), (>=), (>), (+), (-), (*), (/), (**),
  (>>=), (>>), (=<<), (&&), (||), (^), (^^), (.), ($), ($!), (++), (!!), Eq,
  error, id, return, not, fst, snd, map, filter, concat, concatMap, reverse,
  zip, null, takeWhile, dropWhile, all, any, Integer, negate, abs, divMod,
  String, Bool(True, False), Maybe(Nothing, Just));
import Data.Bits ((.&.), (.|.), (.^.));
import qualified Prelude;
import qualified Data.Bits;
import qualified IArray;
import qualified EvmHash;
import qualified Bit_Shifts;
import qualified Str_Literal;

newtype Int = Int_of_integer Integer;

integer_of_int :: Int -> Integer;
integer_of_int (Int_of_integer k) = k;

equal_int :: Int -> Int -> Bool;
equal_int k l = integer_of_int k == integer_of_int l;

instance Eq Int where {
  a == b = equal_int a b;
};

times_int :: Int -> Int -> Int;
times_int k l = Int_of_integer (integer_of_int k * integer_of_int l);

class Times a where {
  times :: a -> a -> a;
};

class (Times a) => Dvd a where {
};

instance Times Int where {
  times = times_int;
};

instance Dvd Int where {
};

data Num = One | Bit0 Num | Bit1 Num;

one_int :: Int;
one_int = Int_of_integer (1 :: Integer);

class One a where {
  one :: a;
};

instance One Int where {
  one = one_int;
};

plus_int :: Int -> Int -> Int;
plus_int k l = Int_of_integer (integer_of_int k + integer_of_int l);

class Plus a where {
  plus :: a -> a -> a;
};

instance Plus Int where {
  plus = plus_int;
};

zero_int :: Int;
zero_int = Int_of_integer (0 :: Integer);

class Zero a where {
  zero :: a;
};

instance Zero Int where {
  zero = zero_int;
};

class (Plus a) => Semigroup_add a where {
};

class (One a, Semigroup_add a) => Numeral a where {
};

instance Semigroup_add Int where {
};

instance Numeral Int where {
};

class (One a, Times a) => Power a where {
};

instance Power Int where {
};

minus_int :: Int -> Int -> Int;
minus_int k l = Int_of_integer (integer_of_int k - integer_of_int l);

class Minus a where {
  minus :: a -> a -> a;
};

instance Minus Int where {
  minus = minus_int;
};

apsnd :: forall a b c. (a -> b) -> (c, a) -> (c, b);
apsnd f (x, y) = (x, f y);

divmod_integer :: Integer -> Integer -> (Integer, Integer);
divmod_integer k l =
  (if k == (0 :: Integer) then ((0 :: Integer), (0 :: Integer))
    else (if (0 :: Integer) < l
           then (if (0 :: Integer) < k then divMod (abs k) (abs l)
                  else (case divMod (abs k) (abs l) of {
                         (r, s) ->
                           (if s == (0 :: Integer)
                             then (negate r, (0 :: Integer))
                             else (negate r - (1 :: Integer), l - s));
                       }))
           else (if l == (0 :: Integer) then ((0 :: Integer), k)
                  else apsnd negate
                         (if k < (0 :: Integer) then divMod (abs k) (abs l)
                           else (case divMod (abs k) (abs l) of {
                                  (r, s) ->
                                    (if s == (0 :: Integer)
                                      then (negate r, (0 :: Integer))
                                      else (negate r - (1 :: Integer),
     negate l - s));
                                })))));

divide_integer :: Integer -> Integer -> Integer;
divide_integer k l = fst (divmod_integer k l);

divide_int :: Int -> Int -> Int;
divide_int k l =
  Int_of_integer (divide_integer (integer_of_int k) (integer_of_int l));

class Divide a where {
  divide :: a -> a -> a;
};

instance Divide Int where {
  divide = divide_int;
};

modulo_integer :: Integer -> Integer -> Integer;
modulo_integer k l = snd (divmod_integer k l);

modulo_int :: Int -> Int -> Int;
modulo_int k l =
  Int_of_integer (modulo_integer (integer_of_int k) (integer_of_int l));

class (Divide a, Dvd a) => Modulo a where {
  modulo :: a -> a -> a;
};

instance Modulo Int where {
  modulo = modulo_int;
};

class (Semigroup_add a) => Ab_semigroup_add a where {
};

class (Semigroup_add a, Zero a) => Monoid_add a where {
};

class (Ab_semigroup_add a, Monoid_add a) => Comm_monoid_add a where {
};

class (Times a, Zero a) => Mult_zero a where {
};

class (Times a) => Semigroup_mult a where {
};

class (Ab_semigroup_add a, Semigroup_mult a) => Semiring a where {
};

class (Comm_monoid_add a, Mult_zero a, Semiring a) => Semiring_0 a where {
};

class (Semiring_0 a) => Semiring_no_zero_divisors a where {
};

class (Semigroup_mult a, Power a) => Monoid_mult a where {
};

class (Monoid_mult a, Numeral a, Semiring a) => Semiring_numeral a where {
};

class (One a, Zero a) => Zero_neq_one a where {
};

class (Semiring_numeral a, Semiring_0 a, Zero_neq_one a) => Semiring_1 a where {
};

class (Semiring_1 a,
        Semiring_no_zero_divisors a) => Semiring_1_no_zero_divisors a where {
};

class (Semigroup_add a) => Cancel_semigroup_add a where {
};

class (Ab_semigroup_add a, Cancel_semigroup_add a,
        Minus a) => Cancel_ab_semigroup_add a where {
};

class (Cancel_ab_semigroup_add a,
        Comm_monoid_add a) => Cancel_comm_monoid_add a where {
};

class (Cancel_comm_monoid_add a, Semiring_0 a) => Semiring_0_cancel a where {
};

class (Semigroup_mult a) => Ab_semigroup_mult a where {
};

class (Ab_semigroup_mult a, Semiring a) => Comm_semiring a where {
};

class (Comm_semiring a, Semiring_0 a) => Comm_semiring_0 a where {
};

class (Comm_semiring_0 a,
        Semiring_0_cancel a) => Comm_semiring_0_cancel a where {
};

class (Semiring_0_cancel a, Semiring_1 a) => Semiring_1_cancel a where {
};

class (Ab_semigroup_mult a, Monoid_mult a, Dvd a) => Comm_monoid_mult a where {
};

class (Comm_monoid_mult a, Comm_semiring_0 a,
        Semiring_1 a) => Comm_semiring_1 a where {
};

class (Comm_semiring_0_cancel a, Comm_semiring_1 a,
        Semiring_1_cancel a) => Comm_semiring_1_cancel a where {
};

class (Comm_semiring_1_cancel a,
        Semiring_1_no_zero_divisors a) => Semidom a where {
};

instance Ab_semigroup_add Int where {
};

instance Monoid_add Int where {
};

instance Comm_monoid_add Int where {
};

instance Mult_zero Int where {
};

instance Semigroup_mult Int where {
};

instance Semiring Int where {
};

instance Semiring_0 Int where {
};

instance Semiring_no_zero_divisors Int where {
};

instance Monoid_mult Int where {
};

instance Semiring_numeral Int where {
};

instance Zero_neq_one Int where {
};

instance Semiring_1 Int where {
};

instance Semiring_1_no_zero_divisors Int where {
};

instance Cancel_semigroup_add Int where {
};

instance Cancel_ab_semigroup_add Int where {
};

instance Cancel_comm_monoid_add Int where {
};

instance Semiring_0_cancel Int where {
};

instance Ab_semigroup_mult Int where {
};

instance Comm_semiring Int where {
};

instance Comm_semiring_0 Int where {
};

instance Comm_semiring_0_cancel Int where {
};

instance Semiring_1_cancel Int where {
};

instance Comm_monoid_mult Int where {
};

instance Comm_semiring_1 Int where {
};

instance Comm_semiring_1_cancel Int where {
};

instance Semidom Int where {
};

class (One a, Zero a, Divide a) => Divide_trivial a where {
};

instance Divide_trivial Int where {
};

class (Semiring_no_zero_divisors a) => Semiring_no_zero_divisors_cancel a where {
};

class (Divide_trivial a, Semidom a,
        Semiring_no_zero_divisors_cancel a) => Semidom_divide a where {
};

instance Semiring_no_zero_divisors_cancel Int where {
};

instance Semidom_divide Int where {
};

class (Comm_semiring_1_cancel a, Modulo a) => Semiring_modulo a where {
};

class (Divide_trivial a, Semiring_modulo a) => Semiring_modulo_trivial a where {
};

class (Semidom_divide a) => Algebraic_semidom a where {
};

class (Algebraic_semidom a,
        Semiring_modulo_trivial a) => Semidom_modulo a where {
};

instance Semiring_modulo Int where {
};

instance Semiring_modulo_trivial Int where {
};

instance Algebraic_semidom Int where {
};

instance Semidom_modulo Int where {
};

uminus_int :: Int -> Int;
uminus_int k = Int_of_integer (negate (integer_of_int k));

less_int :: Int -> Int -> Bool;
less_int k l = integer_of_int k < integer_of_int l;

abs_int :: Int -> Int;
abs_int i = (if less_int i zero_int then uminus_int i else i);

class Ord a where {
  less_eq :: a -> a -> Bool;
  less :: a -> a -> Bool;
};

max :: forall a. (Ord a) => a -> a -> a;
max a b = (if less_eq a b then b else a);

newtype Nat = Nat Integer;

instance Ord Integer where {
  less_eq = (\ a b -> a <= b);
  less = (\ a b -> a < b);
};

nat_of_integer :: Integer -> Nat;
nat_of_integer k = Nat (max (0 :: Integer) k);

nat :: Int -> Nat;
nat = nat_of_integer . integer_of_int;

euclidean_size_int :: Int -> Nat;
euclidean_size_int = nat . abs_int;

class (Semidom_modulo a) => Euclidean_semiring a where {
  euclidean_size :: a -> Nat;
};

instance Euclidean_semiring Int where {
  euclidean_size = euclidean_size_int;
};

class (Euclidean_semiring a) => Euclidean_semiring_cancel a where {
};

instance Euclidean_semiring_cancel Int where {
};

integer_of_nat :: Nat -> Integer;
integer_of_nat (Nat x) = x;

equal_nat :: Nat -> Nat -> Bool;
equal_nat m n = integer_of_nat m == integer_of_nat n;

instance Eq Nat where {
  a == b = equal_nat a b;
};

times_nat :: Nat -> Nat -> Nat;
times_nat m n = Nat (integer_of_nat m * integer_of_nat n);

instance Times Nat where {
  times = times_nat;
};

instance Dvd Nat where {
};

one_nat :: Nat;
one_nat = Nat (1 :: Integer);

instance One Nat where {
  one = one_nat;
};

plus_nat :: Nat -> Nat -> Nat;
plus_nat m n = Nat (integer_of_nat m + integer_of_nat n);

instance Plus Nat where {
  plus = plus_nat;
};

zero_nat :: Nat;
zero_nat = Nat (0 :: Integer);

instance Zero Nat where {
  zero = zero_nat;
};

instance Semigroup_add Nat where {
};

instance Numeral Nat where {
};

instance Power Nat where {
};

minus_nat :: Nat -> Nat -> Nat;
minus_nat m n = Nat (max (0 :: Integer) (integer_of_nat m - integer_of_nat n));

instance Minus Nat where {
  minus = minus_nat;
};

divide_nat :: Nat -> Nat -> Nat;
divide_nat m n = Nat (divide_integer (integer_of_nat m) (integer_of_nat n));

instance Divide Nat where {
  divide = divide_nat;
};

modulo_nat :: Nat -> Nat -> Nat;
modulo_nat m n = Nat (modulo_integer (integer_of_nat m) (integer_of_nat n));

instance Modulo Nat where {
  modulo = modulo_nat;
};

less_eq_nat :: Nat -> Nat -> Bool;
less_eq_nat m n = integer_of_nat m <= integer_of_nat n;

less_nat :: Nat -> Nat -> Bool;
less_nat m n = integer_of_nat m < integer_of_nat n;

instance Ord Nat where {
  less_eq = less_eq_nat;
  less = less_nat;
};

instance Ab_semigroup_add Nat where {
};

instance Monoid_add Nat where {
};

instance Comm_monoid_add Nat where {
};

instance Mult_zero Nat where {
};

instance Semigroup_mult Nat where {
};

instance Semiring Nat where {
};

instance Semiring_0 Nat where {
};

instance Semiring_no_zero_divisors Nat where {
};

instance Monoid_mult Nat where {
};

instance Semiring_numeral Nat where {
};

instance Zero_neq_one Nat where {
};

instance Semiring_1 Nat where {
};

instance Semiring_1_no_zero_divisors Nat where {
};

instance Cancel_semigroup_add Nat where {
};

instance Cancel_ab_semigroup_add Nat where {
};

instance Cancel_comm_monoid_add Nat where {
};

instance Semiring_0_cancel Nat where {
};

instance Ab_semigroup_mult Nat where {
};

instance Comm_semiring Nat where {
};

instance Comm_semiring_0 Nat where {
};

instance Comm_semiring_0_cancel Nat where {
};

instance Semiring_1_cancel Nat where {
};

instance Comm_monoid_mult Nat where {
};

instance Comm_semiring_1 Nat where {
};

instance Comm_semiring_1_cancel Nat where {
};

instance Semidom Nat where {
};

instance Divide_trivial Nat where {
};

instance Semiring_no_zero_divisors_cancel Nat where {
};

instance Semidom_divide Nat where {
};

instance Semiring_modulo Nat where {
};

instance Semiring_modulo_trivial Nat where {
};

instance Algebraic_semidom Nat where {
};

instance Semidom_modulo Nat where {
};

data Itself a = Type;

class Len0 a where {
  len_of :: Itself a -> Nat;
};

class (Len0 a) => Len a where {
};

newtype Word a = Word Int;

the_int :: forall a. (Len a) => Word a -> Int;
the_int (Word x) = x;

equal_word :: forall a. (Len a) => Word a -> Word a -> Bool;
equal_word v w = equal_int (the_int v) (the_int w);

instance (Len a) => Eq (Word a) where {
  a == b = equal_word a b;
};

one_word :: forall a. (Len a) => Word a;
one_word = Word one_int;

instance (Len a) => One (Word a) where {
  one = one_word;
};

push_bit_integer :: Nat -> Integer -> Integer;
push_bit_integer n k = Bit_Shifts.push (integer_of_nat n) k;

mask_integer :: Nat -> Integer;
mask_integer n = push_bit_integer n (1 :: Integer) - (1 :: Integer);

take_bit_integer :: Nat -> Integer -> Integer;
take_bit_integer n k = k .&. mask_integer n;

take_bit_int :: Nat -> Int -> Int;
take_bit_int n (Int_of_integer k) = Int_of_integer (take_bit_integer n k);

of_int :: forall a. (Len a) => Int -> Word a;
of_int k = Word (take_bit_int ((len_of :: Itself a -> Nat) Type) k);

times_word :: forall a. (Len a) => Word a -> Word a -> Word a;
times_word a b = of_int (times_int (the_int a) (the_int b));

instance (Len a) => Times (Word a) where {
  times = times_word;
};

instance (Len a) => Power (Word a) where {
};

less_eq_int :: Int -> Int -> Bool;
less_eq_int k l = integer_of_int k <= integer_of_int l;

less_eq_word :: forall a. (Len a) => Word a -> Word a -> Bool;
less_eq_word a b = less_eq_int (the_int a) (the_int b);

less_word :: forall a. (Len a) => Word a -> Word a -> Bool;
less_word a b = less_int (the_int a) (the_int b);

instance (Len a) => Ord (Word a) where {
  less_eq = less_eq_word;
  less = less_word;
};

class (Ord a) => Preorder a where {
};

class (Preorder a) => Order a where {
};

instance (Len a) => Preorder (Word a) where {
};

instance (Len a) => Order (Word a) where {
};

class (Order a) => Linorder a where {
};

instance (Len a) => Linorder (Word a) where {
};

class Countable a where {
};

class (Countable a) => Finite a where {
};

newtype Bit0 a = Abs_bit0 Int;

len_of_bit0 :: forall a. (Len0 a) => Itself (Bit0 a) -> Nat;
len_of_bit0 uu =
  times_nat (nat_of_integer (2 :: Integer)) ((len_of :: Itself a -> Nat) Type);

instance (Len0 a) => Len0 (Bit0 a) where {
  len_of = len_of_bit0;
};

instance (Len a) => Len (Bit0 a) where {
};

newtype Bit1 a = Abs_bit1 Int;

len_of_bit1 :: forall a. (Len0 a) => Itself (Bit1 a) -> Nat;
len_of_bit1 uu =
  plus_nat
    (times_nat (nat_of_integer (2 :: Integer))
      ((len_of :: Itself a -> Nat) Type))
    one_nat;

instance (Len0 a) => Len0 (Bit1 a) where {
  len_of = len_of_bit1;
};

instance (Len0 a) => Len (Bit1 a) where {
};

data Num1 = One_num1;

len_of_num1 :: Itself Num1 -> Nat;
len_of_num1 uu = one_nat;

instance Len0 Num1 where {
  len_of = len_of_num1;
};

instance Len Num1 where {
};

data Color = R | B;

data Rbta a b = Empty | Branch Color (Rbta a b) a b (Rbta a b);

newtype Rbt b a = RBT (Rbta b a);

data Set a = Set [a] | Coset [a];

newtype Fset a = Abs_fset (Set a);

newtype Char = Chr Integer;

newtype Fmap a b = Fmap_of_list [(a, b)];

newtype Mapping a b = Mapping (Rbt a b);

data Schedule = LONDON | SHANGHAI | CANCUN;

data Dup_op = Dup1 | Dup2 | Dup3 | Dup4 | Dup5 | Dup6 | Dup7 | Dup8 | Dup9
  | Dup10 | Dup11 | Dup12 | Dup13 | Dup14 | Dup15 | Dup16;

data Log_op = Log0 | Log1 | Log2 | Log3 | Log4;

data Call_type = CallOp | StaticCallOp
  | CallCodeOp (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
  | DelegateCallOp (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
  | CreateOp (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))));

newtype Push_size = Push_size Nat;

data Push_op = Push0
  | Push Push_size
      (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));

data Swap_op = Swap1 | Swap2 | Swap3 | Swap4 | Swap5 | Swap6 | Swap7 | Swap8
  | Swap9 | Swap10 | Swap11 | Swap12 | Swap13 | Swap14 | Swap15 | Swap16;

data Arith_op = Stop | Add | Mul | Sub | Div | Sdiv | Mod | Smod | Addmod
  | Mulmod | Exp | Signextend;

data Block_op = Blockhash | Coinbase | Timestamp | Number | Prevrandao
  | Gaslimit | Chainid | Selfbalance | Basefee | Blobhash | Blobbasefee;

data Comparison_op = Lt | Gt | Slt | Sgt | Eqa | Iszero | Keccak256;

data Env_info_op = Address | Balance | Origin | Caller | Callvalue
  | Calldataload | Calldatasize | Calldatacopy | Codesize | Codecopy | Gasprice
  | Extcodesize | Extcodecopy | Returndatasize | Returndatacopy | Extcodehash;

data Control_op = Jump | Jumpi | Jumpdest;

data Bitwise_op = And | Or | Xor | Not | Byte | Shl | Shr | Sar;

data System_op = Create | Create2 | Calla | Callcode | Return | Delegatecall
  | Staticcall | Revert | Invalid | Selfdestruct;

data Stack_op = Pop | Mload | Mstore | Mstore8 | Msize | Mcopy | Sload | Sstore
  | Pc | Gas | Tload | Tstore;

data Mnemonic = Arithmetic Arith_op | Comparison Comparison_op
  | Bitwise Bitwise_op | EnvInfo Env_info_op | BlockInfo Block_op
  | StackOp Stack_op | PushOp Push_op | DupOp Dup_op | SwapOp Swap_op
  | LogOp Log_op | SystemOp System_op | ControlFlow Control_op;

data Account_ext a =
  Account_ext
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    (Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
      (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))))
    (Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
      (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))))
    (Maybe (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) a;

data Evm_state_ext a =
  Evm_state_ext
    [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))]
    (Fmap Nat (Word (Bit0 (Bit0 (Bit0 Num1))))) Nat
    (Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
      (Account_ext ()))
    (Set (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))))
    (Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
            Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))))
    Nat Nat
    [(Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
       ([Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))],
         [Word (Bit0 (Bit0 (Bit0 Num1)))]))]
    [Word (Bit0 (Bit0 (Bit0 Num1)))] Bool Bool Bool Nat Nat
    (Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))))
    (Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))) a;

data Evm_env_ext a =
  Evm_env_ext (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    [Word (Bit0 (Bit0 (Bit0 Num1)))] Bool
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) Schedule
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Mapping
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))))
    (Nat ->
      Maybe (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))))
    [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))]
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) Nat
    (Set Nat) Bool (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1))))) a;

data Call_frame_ext a =
  Call_frame_ext (Evm_state_ext ()) (Evm_env_ext ()) Nat Nat Call_type a;

data Exec_result = Continue (Evm_state_ext ()) | CallExit (Evm_state_ext ())
  | Call (Evm_env_ext ()) (Evm_state_ext ()) (Call_frame_ext ());

data Opcode_entry_ext a =
  Opcode_entry_ext (Word (Bit0 (Bit0 (Bit0 Num1)))) Mnemonic
    (Evm_env_ext () -> Evm_state_ext () -> Exec_result) a;

suc :: Nat -> Nat;
suc n = plus_nat n one_nat;

nth :: forall a. [a] -> Nat -> a;
nth (x : xs) n =
  (if equal_nat n zero_nat then x else nth xs (minus_nat n one_nat));

upt :: Nat -> Nat -> [Nat];
upt i j = (if less_nat i j then i : upt (suc i) j else []);

impl_of :: forall b a. (Linorder b) => Rbt b a -> Rbta b a;
impl_of (RBT x) = x;

gen_keys :: forall a b. [(a, Rbta a b)] -> Rbta a b -> [a];
gen_keys [] Empty = [];
gen_keys ((k, t) : kts) Empty = k : gen_keys kts t;
gen_keys kts (Branch c l k v r) = gen_keys ((k, r) : kts) l;

keysb :: forall a b. Rbta a b -> [a];
keysb = gen_keys [];

keys :: forall a b. (Linorder a) => Rbt a b -> [a];
keys x = keysb (impl_of x);

drop :: forall a. Nat -> [a] -> [a];
drop n [] = [];
drop n (x : xs) =
  (if equal_nat n zero_nat then x : xs else drop (minus_nat n one_nat) xs);

find :: forall a. (a -> Bool) -> [a] -> Maybe a;
find uu [] = Nothing;
find p (x : xs) = (if p x then Just x else find p xs);

fold :: forall a b. (a -> b -> b) -> [a] -> b -> b;
fold f [] s = s;
fold f (x : xs) s = fold f xs (f x s);

take :: forall a. Nat -> [a] -> [a];
take n [] = [];
take n (x : xs) =
  (if equal_nat n zero_nat then [] else x : take (minus_nat n one_nat) xs);

empty :: forall a b. (Linorder a) => Rbt a b;
empty = RBT Empty;

image :: forall a b. (a -> b) -> Set a -> Set b;
image f (Set xs) = Set (map f xs);

cast :: forall b a. (Len b, Len a) => Word b -> Word a;
cast w = Word (take_bit_int ((len_of :: Itself a -> Nat) Type) (the_int w));

sub :: forall a. IArray.IArray a -> Nat -> a;
sub asa n = IArray.sub (asa, integer_of_nat n);

foldl :: forall a b. (a -> b -> a) -> a -> [b] -> a;
foldl f a [] = a;
foldl f a (x : xs) = foldl f (f a x) xs;

foldr :: forall a b. (a -> b -> b) -> [a] -> b -> b;
foldr f [] = id;
foldr f (x : xs) = f x . foldr f xs;

map_of :: forall a b. (Eq a) => [(a, b)] -> a -> Maybe b;
map_of [] k = Nothing;
map_of ((l, v) : ps) k = (if l == k then Just v else map_of ps k);

balance :: forall a b. Rbta a b -> a -> b -> Rbta a b -> Rbta a b;
balance (Branch R a w x b) s t (Branch R c y z d) =
  Branch R (Branch B a w x b) s t (Branch B c y z d);
balance (Branch R (Branch R a w x b) s t c) y z Empty =
  Branch R (Branch B a w x b) s t (Branch B c y z Empty);
balance (Branch R (Branch R a w x b) s t c) y z (Branch B va vb vc vd) =
  Branch R (Branch B a w x b) s t (Branch B c y z (Branch B va vb vc vd));
balance (Branch R Empty w x (Branch R b s t c)) y z Empty =
  Branch R (Branch B Empty w x b) s t (Branch B c y z Empty);
balance (Branch R (Branch B va vb vc vd) w x (Branch R b s t c)) y z Empty =
  Branch R (Branch B (Branch B va vb vc vd) w x b) s t (Branch B c y z Empty);
balance (Branch R Empty w x (Branch R b s t c)) y z (Branch B va vb vc vd) =
  Branch R (Branch B Empty w x b) s t (Branch B c y z (Branch B va vb vc vd));
balance (Branch R (Branch B ve vf vg vh) w x (Branch R b s t c)) y z
  (Branch B va vb vc vd) =
  Branch R (Branch B (Branch B ve vf vg vh) w x b) s t
    (Branch B c y z (Branch B va vb vc vd));
balance Empty w x (Branch R b s t (Branch R c y z d)) =
  Branch R (Branch B Empty w x b) s t (Branch B c y z d);
balance (Branch B va vb vc vd) w x (Branch R b s t (Branch R c y z d)) =
  Branch R (Branch B (Branch B va vb vc vd) w x b) s t (Branch B c y z d);
balance Empty w x (Branch R (Branch R b s t c) y z Empty) =
  Branch R (Branch B Empty w x b) s t (Branch B c y z Empty);
balance Empty w x (Branch R (Branch R b s t c) y z (Branch B va vb vc vd)) =
  Branch R (Branch B Empty w x b) s t (Branch B c y z (Branch B va vb vc vd));
balance (Branch B va vb vc vd) w x (Branch R (Branch R b s t c) y z Empty) =
  Branch R (Branch B (Branch B va vb vc vd) w x b) s t (Branch B c y z Empty);
balance (Branch B va vb vc vd) w x
  (Branch R (Branch R b s t c) y z (Branch B ve vf vg vh)) =
  Branch R (Branch B (Branch B va vb vc vd) w x b) s t
    (Branch B c y z (Branch B ve vf vg vh));
balance Empty s t Empty = Branch B Empty s t Empty;
balance Empty s t (Branch B va vb vc vd) =
  Branch B Empty s t (Branch B va vb vc vd);
balance Empty s t (Branch v Empty vb vc Empty) =
  Branch B Empty s t (Branch v Empty vb vc Empty);
balance Empty s t (Branch v (Branch B ve vf vg vh) vb vc Empty) =
  Branch B Empty s t (Branch v (Branch B ve vf vg vh) vb vc Empty);
balance Empty s t (Branch v Empty vb vc (Branch B vf vg vh vi)) =
  Branch B Empty s t (Branch v Empty vb vc (Branch B vf vg vh vi));
balance Empty s t (Branch v (Branch B ve vj vk vl) vb vc (Branch B vf vg vh vi))
  = Branch B Empty s t
      (Branch v (Branch B ve vj vk vl) vb vc (Branch B vf vg vh vi));
balance (Branch B va vb vc vd) s t Empty =
  Branch B (Branch B va vb vc vd) s t Empty;
balance (Branch B va vb vc vd) s t (Branch B ve vf vg vh) =
  Branch B (Branch B va vb vc vd) s t (Branch B ve vf vg vh);
balance (Branch B va vb vc vd) s t (Branch v Empty vf vg Empty) =
  Branch B (Branch B va vb vc vd) s t (Branch v Empty vf vg Empty);
balance (Branch B va vb vc vd) s t (Branch v (Branch B vi vj vk vl) vf vg Empty)
  = Branch B (Branch B va vb vc vd) s t
      (Branch v (Branch B vi vj vk vl) vf vg Empty);
balance (Branch B va vb vc vd) s t (Branch v Empty vf vg (Branch B vj vk vl vm))
  = Branch B (Branch B va vb vc vd) s t
      (Branch v Empty vf vg (Branch B vj vk vl vm));
balance (Branch B va vb vc vd) s t
  (Branch v (Branch B vi vn vo vp) vf vg (Branch B vj vk vl vm)) =
  Branch B (Branch B va vb vc vd) s t
    (Branch v (Branch B vi vn vo vp) vf vg (Branch B vj vk vl vm));
balance (Branch v Empty vb vc Empty) s t Empty =
  Branch B (Branch v Empty vb vc Empty) s t Empty;
balance (Branch v Empty vb vc (Branch B ve vf vg vh)) s t Empty =
  Branch B (Branch v Empty vb vc (Branch B ve vf vg vh)) s t Empty;
balance (Branch v (Branch B vf vg vh vi) vb vc Empty) s t Empty =
  Branch B (Branch v (Branch B vf vg vh vi) vb vc Empty) s t Empty;
balance (Branch v (Branch B vf vg vh vi) vb vc (Branch B ve vj vk vl)) s t Empty
  = Branch B (Branch v (Branch B vf vg vh vi) vb vc (Branch B ve vj vk vl)) s t
      Empty;
balance (Branch v Empty vf vg Empty) s t (Branch B va vb vc vd) =
  Branch B (Branch v Empty vf vg Empty) s t (Branch B va vb vc vd);
balance (Branch v Empty vf vg (Branch B vi vj vk vl)) s t (Branch B va vb vc vd)
  = Branch B (Branch v Empty vf vg (Branch B vi vj vk vl)) s t
      (Branch B va vb vc vd);
balance (Branch v (Branch B vj vk vl vm) vf vg Empty) s t (Branch B va vb vc vd)
  = Branch B (Branch v (Branch B vj vk vl vm) vf vg Empty) s t
      (Branch B va vb vc vd);
balance (Branch v (Branch B vj vk vl vm) vf vg (Branch B vi vn vo vp)) s t
  (Branch B va vb vc vd) =
  Branch B (Branch v (Branch B vj vk vl vm) vf vg (Branch B vi vn vo vp)) s t
    (Branch B va vb vc vd);

rbt_ins ::
  forall a b. (Ord a) => (a -> b -> b -> b) -> a -> b -> Rbta a b -> Rbta a b;
rbt_ins f k v Empty = Branch R Empty k v Empty;
rbt_ins f k v (Branch B l x y r) =
  (if less k x then balance (rbt_ins f k v l) x y r
    else (if less x k then balance l x y (rbt_ins f k v r)
           else Branch B l x (f k y v) r));
rbt_ins f k v (Branch R l x y r) =
  (if less k x then Branch R (rbt_ins f k v l) x y r
    else (if less x k then Branch R l x y (rbt_ins f k v r)
           else Branch R l x (f k y v) r));

paint :: forall a b. Color -> Rbta a b -> Rbta a b;
paint c Empty = Empty;
paint c (Branch uu l k v r) = Branch c l k v r;

rbt_insert_with_key ::
  forall a b. (Ord a) => (a -> b -> b -> b) -> a -> b -> Rbta a b -> Rbta a b;
rbt_insert_with_key f k v t = paint B (rbt_ins f k v t);

rbt_insert :: forall a b. (Ord a) => a -> b -> Rbta a b -> Rbta a b;
rbt_insert = rbt_insert_with_key (\ _ _ nv -> nv);

insert :: forall a b. (Linorder a) => a -> b -> Rbt a b -> Rbt a b;
insert xc xd xe = RBT (rbt_insert xc xd (impl_of xe));

rbt_lookup :: forall a b. (Ord a) => Rbta a b -> a -> Maybe b;
rbt_lookup Empty k = Nothing;
rbt_lookup (Branch uu l x y r) k =
  (if less k x then rbt_lookup l k
    else (if less x k then rbt_lookup r k else Just y));

lookup :: forall a b. (Linorder a) => Rbt a b -> a -> Maybe b;
lookup x = rbt_lookup (impl_of x);

filtera :: forall a. (a -> Bool) -> Set a -> Set a;
filtera p (Set xs) = Set (filter p xs);

removeAll :: forall a. (Eq a) => a -> [a] -> [a];
removeAll x [] = [];
removeAll x (y : xs) = (if x == y then removeAll x xs else y : removeAll x xs);

membera :: forall a. (Eq a) => [a] -> a -> Bool;
membera [] y = False;
membera (x : xs) y = x == y || membera xs y;

insertb :: forall a. (Eq a) => a -> [a] -> [a];
insertb x xs = (if membera xs x then xs else x : xs);

inserta :: forall a. (Eq a) => a -> Set a -> Set a;
inserta x (Set xs) = Set (insertb x xs);
inserta x (Coset xs) = Coset (removeAll x xs);

member :: forall a. (Eq a) => a -> Set a -> Bool;
member x (Set xs) = membera xs x;
member x (Coset xs) = not (membera xs x);

update :: forall a b. (Eq a) => a -> b -> [(a, b)] -> [(a, b)];
update k v [] = [(k, v)];
update k v (p : ps) = (if fst p == k then (k, v) : ps else p : update k v ps);

merge :: forall a b. (Eq a) => [(a, b)] -> [(a, b)] -> [(a, b)];
merge qs ps = foldr (\ (a, b) -> update a b) ps qs;

fset :: forall a. Fset a -> Set a;
fset (Abs_fset x) = x;

fimage :: forall b a. (b -> a) -> Fset b -> Fset a;
fimage xb xc = Abs_fset (image xb (fset xc));

int_of_nat :: Nat -> Int;
int_of_nat n = Int_of_integer (integer_of_nat n);

of_nat :: forall a. (Len a) => Nat -> Word a;
of_nat n =
  Word (take_bit_int ((len_of :: Itself a -> Nat) Type) (int_of_nat n));

ffilter :: forall a. (a -> Bool) -> Fset a -> Fset a;
ffilter xb xc = Abs_fset (filtera xb (fset xc));

finsert :: forall a. (Eq a) => a -> Fset a -> Fset a;
finsert xb xc = Abs_fset (inserta xb (fset xc));

hd :: forall a. [a] -> a;
hd (x21 : x22) = x21;

remdups :: forall a. (Eq a) => [a] -> [a];
remdups [] = [];
remdups (x : xs) = (if membera xs x then remdups xs else x : remdups xs);

keysa :: forall a b. (Linorder a) => Mapping a b -> Set a;
keysa (Mapping t) = Set (keys t);

the_nat :: forall a. (Len a) => Word a -> Nat;
the_nat w = nat (the_int w);

length :: forall a. IArray.IArray a -> Nat;
length asa = nat_of_integer (IArray.length asa);

emptya :: forall a b. (Linorder a) => Mapping a b;
emptya = Mapping empty;

integer_of_char :: Char -> Integer;
integer_of_char (Chr x) = x;

int_of_char :: Char -> Int;
int_of_char = Int_of_integer . integer_of_char;

hexread :: Char -> Nat;
hexread c =
  let {
    n = nat (int_of_char c);
  } in (if less_eq_nat n (nat_of_integer (57 :: Integer))
         then minus_nat n (nat_of_integer (48 :: Integer))
         else (if less_eq_nat n (nat_of_integer (70 :: Integer))
                then minus_nat n (nat_of_integer (55 :: Integer))
                else minus_nat n (nat_of_integer (87 :: Integer))));

list_of :: forall a. IArray.IArray a -> [a];
list_of asa = map (sub asa) (upt zero_nat (length asa));

replicate :: forall a. Nat -> a -> [a];
replicate n x =
  (if equal_nat n zero_nat then [] else x : replicate (minus_nat n one_nat) x);

lookupa :: forall a b. (Linorder a) => Mapping a b -> a -> Maybe b;
lookupa (Mapping t) = lookup t;

updatea :: forall a b. (Linorder a) => a -> b -> Mapping a b -> Mapping a b;
updatea k v (Mapping t) = Mapping (insert k v t);

is_none :: forall a. Maybe a -> Bool;
is_none Nothing = True;
is_none (Just x) = False;

horner_sum :: forall a b. (Comm_semiring_0 b) => (a -> b) -> b -> [a] -> b;
horner_sum f a xs = foldr (\ x b -> plus (f x) (times a b)) xs zero;

power :: forall a. (Power a) => a -> Nat -> a;
power a n =
  (if equal_nat n zero_nat then one
    else times a (power a (minus_nat n one_nat)));

word_rcat :: forall a b. (Len a, Len b) => [Word a] -> Word b;
word_rcat =
  (of_int .
    horner_sum the_int
      (power (Int_of_integer (2 :: Integer))
        ((len_of :: Itself a -> Nat) Type))) .
    reverse;

pc :: forall a. Evm_state_ext a -> Nat;
pc (Evm_state_ext stack memory memory_size accounts accessed_addresses
     accessed_storage_keys pc gas logs return_data halted errora reverted
     call_depth gas_refund new_accounts selfdestruct_set more)
  = pc;

get_pc :: forall a. Evm_state_ext a -> Nat;
get_pc sigma = pc sigma;

fmadd :: forall a b. (Eq a) => Fmap a b -> Fmap a b -> Fmap a b;
fmadd (Fmap_of_list m) (Fmap_of_list n) = Fmap_of_list (merge m n);

fmupd :: forall a b. (Eq a) => a -> b -> Fmap a b -> Fmap a b;
fmupd k v m = fmadd m (Fmap_of_list [(k, v)]);

list_update :: forall a. [a] -> Nat -> a -> [a];
list_update [] i y = [];
list_update (x : xs) i y =
  (if equal_nat i zero_nat then y : xs
    else x : list_update xs (minus_nat i one_nat) y);

of_bool :: forall a. (Zero_neq_one a) => Bool -> a;
of_bool False = zero;
of_bool True = one;

dvd :: forall a. (Eq a, Semidom_modulo a) => a -> a -> Bool;
dvd a b = modulo b a == zero;

bin_split :: Nat -> Int -> (Int, Int);
bin_split n w =
  (if equal_nat n zero_nat then (w, zero_int)
    else (case bin_split (minus_nat n one_nat)
                 (divide_int w (Int_of_integer (2 :: Integer)))
           of {
           (w1, w2) ->
             (w1, plus_int
                    (of_bool (not (dvd (Int_of_integer (2 :: Integer)) w)))
                    (times_int (Int_of_integer (2 :: Integer)) w2));
         }));

gas :: forall a. Evm_state_ext a -> Nat;
gas (Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted errora reverted
      call_depth gas_refund new_accounts selfdestruct_set more)
  = gas;

get_gas :: forall a. Evm_state_ext a -> Nat;
get_gas sigma = gas sigma;

stack_update ::
  forall a.
    ([Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))] ->
      [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))]) ->
      Evm_state_ext a -> Evm_state_ext a;
stack_update stacka
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext (stacka stack) memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted errora reverted
      call_depth gas_refund new_accounts selfdestruct_set more;

error_update :: forall a. (Bool -> Bool) -> Evm_state_ext a -> Evm_state_ext a;
error_update erroraa
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted (erroraa errora)
      reverted call_depth gas_refund new_accounts selfdestruct_set more;

zero_word :: forall a. (Len a) => Word a;
zero_word = Word zero_int;

stack ::
  forall a.
    Evm_state_ext a ->
      [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))];
stack (Evm_state_ext stack memory memory_size accounts accessed_addresses
        accessed_storage_keys pc gas logs return_data halted errora reverted
        call_depth gas_refund new_accounts selfdestruct_set more)
  = stack;

gas_update :: forall a. (Nat -> Nat) -> Evm_state_ext a -> Evm_state_ext a;
gas_update gasa
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc (gasa gas) logs return_data halted errora
      reverted call_depth gas_refund new_accounts selfdestruct_set more;

schedule :: forall a. Evm_env_ext a -> Schedule;
schedule
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = schedule;

equal_schedule :: Schedule -> Schedule -> Bool;
equal_schedule SHANGHAI CANCUN = False;
equal_schedule CANCUN SHANGHAI = False;
equal_schedule LONDON CANCUN = False;
equal_schedule CANCUN LONDON = False;
equal_schedule LONDON SHANGHAI = False;
equal_schedule SHANGHAI LONDON = False;
equal_schedule CANCUN CANCUN = True;
equal_schedule SHANGHAI SHANGHAI = True;
equal_schedule LONDON LONDON = True;

rec_schedule :: forall a. a -> a -> a -> Schedule -> a;
rec_schedule f1 f2 f3 LONDON = f1;
rec_schedule f1 f2 f3 SHANGHAI = f2;
rec_schedule f1 f2 f3 CANCUN = f3;

less_eq_schedule :: Schedule -> Schedule -> Bool;
less_eq_schedule =
  (\ x y ->
    rec_schedule (\ a -> (case a of {
                           LONDON -> False;
                           SHANGHAI -> True;
                           CANCUN -> True;
                         }))
      (\ a -> (case a of {
                LONDON -> False;
                SHANGHAI -> False;
                CANCUN -> True;
              }))
      (\ a -> (case a of {
                LONDON -> False;
                SHANGHAI -> False;
                CANCUN -> False;
              }))
      x y ||
      equal_schedule x y);

available :: Schedule -> Mnemonic -> Bool;
available s (PushOp Push0) = less_eq_schedule SHANGHAI s;
available s (StackOp Mcopy) = less_eq_schedule CANCUN s;
available s (StackOp Tload) = less_eq_schedule CANCUN s;
available s (StackOp Tstore) = less_eq_schedule CANCUN s;
available s (BlockInfo Blobhash) = less_eq_schedule CANCUN s;
available s (BlockInfo Blobbasefee) = less_eq_schedule CANCUN s;
available uu (Arithmetic v) = True;
available uu (Comparison v) = True;
available uu (Bitwise v) = True;
available uu (EnvInfo v) = True;
available uu (BlockInfo Blockhash) = True;
available uu (BlockInfo Coinbase) = True;
available uu (BlockInfo Timestamp) = True;
available uu (BlockInfo Number) = True;
available uu (BlockInfo Prevrandao) = True;
available uu (BlockInfo Gaslimit) = True;
available uu (BlockInfo Chainid) = True;
available uu (BlockInfo Selfbalance) = True;
available uu (BlockInfo Basefee) = True;
available uu (StackOp Pop) = True;
available uu (StackOp Mload) = True;
available uu (StackOp Mstore) = True;
available uu (StackOp Mstore8) = True;
available uu (StackOp Msize) = True;
available uu (StackOp Sload) = True;
available uu (StackOp Sstore) = True;
available uu (StackOp Pc) = True;
available uu (StackOp Gas) = True;
available uu (PushOp (Push va vb)) = True;
available uu (DupOp v) = True;
available uu (SwapOp v) = True;
available uu (LogOp v) = True;
available uu (SystemOp v) = True;
available uu (ControlFlow v) = True;

numeral :: forall a. (Numeral a) => Num -> a;
numeral One = one;
numeral (Bit0 n) = let {
                     m = numeral n;
                   } in plus m m;
numeral (Bit1 n) = let {
                     m = numeral n;
                   } in plus (plus m m) one;

g_memory :: forall a. (Numeral a) => a;
g_memory = numeral (Bit1 One);

memory_cost :: Nat -> Nat;
memory_cost size_in_bytes =
  let {
    size_in_words =
      divide_nat (plus_nat size_in_bytes (nat_of_integer (31 :: Integer)))
        (nat_of_integer (32 :: Integer));
  } in plus_nat (times_nat g_memory size_in_words)
         (divide_nat (times_nat size_in_words size_in_words)
           (nat_of_integer (512 :: Integer)));

memory_expansion_cost :: Nat -> Nat -> Nat;
memory_expansion_cost old_size_bytes new_size_bytes =
  (if less_eq_nat new_size_bytes old_size_bytes then zero_nat
    else minus_nat (memory_cost new_size_bytes) (memory_cost old_size_bytes));

memory_size :: forall a. Evm_state_ext a -> Nat;
memory_size
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = memory_size;

required_memory_size :: Nat -> Nat -> Nat;
required_memory_size offset len =
  (if equal_nat len zero_nat then zero_nat
    else times_nat
           (divide_nat
             (plus_nat (plus_nat offset len) (nat_of_integer (31 :: Integer)))
             (nat_of_integer (32 :: Integer)))
           (nat_of_integer (32 :: Integer)));

g_verylow :: forall a. (Numeral a) => a;
g_verylow = numeral (Bit1 One);

g_copy :: forall a. (Numeral a) => a;
g_copy = numeral (Bit1 One);

gas_RETURNDATACOPY :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_RETURNDATACOPY env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    dest_offset : _ : len : _ ->
      let {
        dest_offset_nat = the_nat dest_offset;
        len_nat = the_nat len;
        new_memory_size = required_memory_size dest_offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        copy_cost_words =
          divide_nat (plus_nat len_nat (nat_of_integer (31 :: Integer)))
            (nat_of_integer (32 :: Integer));
        computation_cost =
          plus_nat g_verylow (times_nat g_copy copy_cost_words);
      } in plus_nat computation_cost memory_expansion;
  });

current_address ::
  forall a.
    Evm_env_ext a -> Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
current_address
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = current_address;

g_coldaccountaccess :: forall a. (Numeral a) => a;
g_coldaccountaccess =
  numeral
    (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 (Bit1 (Bit0
  (Bit0 (Bit0 (Bit1 (Bit0 One)))))))))));

balancea ::
  forall a.
    Account_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
balancea (Account_ext balance storage transient_storage code nonce more) =
  balance;

nonce ::
  forall a.
    Account_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
nonce (Account_ext balance storage transient_storage code nonce more) = nonce;

code ::
  forall a.
    Account_ext a -> Maybe (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1)))));
code (Account_ext balance storage transient_storage code nonce more) = code;

is_empty_account :: Account_ext () -> Bool;
is_empty_account acc =
  equal_word (balancea acc) zero_word &&
    equal_word (nonce acc) zero_word &&
      (case code acc of {
        Nothing -> True;
        Just c -> equal_nat (length c) zero_nat;
      });

g_selfdestruct :: forall a. (Numeral a) => a;
g_selfdestruct =
  numeral
    (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 (Bit0 (Bit0
  (Bit1 (Bit1 (Bit1 (Bit0 (Bit0 One))))))))))));

accessed_addresses ::
  forall a.
    Evm_state_ext a ->
      Set (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))));
accessed_addresses
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = accessed_addresses;

is_address_warm ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) -> Bool;
is_address_warm sigma addr = member addr (accessed_addresses sigma);

g_newaccount :: forall a. (Numeral a) => a;
g_newaccount =
  numeral
    (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 (Bit1 (Bit0
  (Bit1 (Bit1 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 One))))))))))))));

accounts ::
  forall a.
    Evm_state_ext a ->
      Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
        (Account_ext ());
accounts
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = accounts;

empty_account :: Account_ext ();
empty_account = Account_ext zero_word emptya emptya Nothing zero_word ();

get_account ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Account_ext ();
get_account sigma addr = (case lookupa (accounts sigma) addr of {
                           Nothing -> empty_account;
                           Just acc -> acc;
                         });

gas_SELFDESTRUCT :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_SELFDESTRUCT env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    recipient_word : _ ->
      let {
        recipient = cast recipient_word;
        current_addr = current_address env;
        address_access =
          (if is_address_warm sigma recipient then zero_nat
            else g_coldaccountaccess);
        a = (if equal_word (balancea (get_account sigma current_addr)) zero_word
              then zero_nat
              else (if is_empty_account (get_account sigma recipient)
                     then g_newaccount else zero_nat));
      } in plus_nat (plus_nat g_selfdestruct address_access) a;
  });

g_warmaccess :: forall a. (Numeral a) => a;
g_warmaccess = numeral (Bit0 (Bit0 (Bit1 (Bit0 (Bit0 (Bit1 One))))));

address_access_cost ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) -> Nat;
address_access_cost sigma addr =
  (if is_address_warm sigma addr then g_warmaccess else g_coldaccountaccess);

gas_DELEGATECALL :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_DELEGATECALL env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    [_, _, _] -> zero_nat;
    [_, _, _, _] -> zero_nat;
    [_, _, _, _, _] -> zero_nat;
    _ : addr_word : args_offset : args_len : ret_offset : ret_len : _ ->
      let {
        addr = cast addr_word;
        args_offset_nat = the_nat args_offset;
        args_len_nat = the_nat args_len;
        ret_offset_nat = the_nat ret_offset;
        ret_len_nat = the_nat ret_len;
        args_memory_size = required_memory_size args_offset_nat args_len_nat;
        ret_memory_size = required_memory_size ret_offset_nat ret_len_nat;
        new_memory_size = max args_memory_size ret_memory_size;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        address_access = address_access_cost sigma addr;
      } in plus_nat address_access memory_expansion;
  });

gas_CALLDATACOPY :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_CALLDATACOPY env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    dest_offset : _ : len : _ ->
      let {
        dest_offset_nat = the_nat dest_offset;
        len_nat = the_nat len;
        new_memory_size = required_memory_size dest_offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        copy_cost_words =
          divide_nat (plus_nat len_nat (nat_of_integer (31 :: Integer)))
            (nat_of_integer (32 :: Integer));
        copy_cost = plus_nat g_verylow (times_nat g_copy copy_cost_words);
      } in plus_nat copy_cost memory_expansion;
  });

gas_EXTCODESIZE :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_EXTCODESIZE env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    addr_word : _ -> address_access_cost sigma (cast addr_word);
  });

gas_EXTCODEHASH :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_EXTCODEHASH env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    addr_word : _ -> address_access_cost sigma (cast addr_word);
  });

gas_EXTCODECOPY :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_EXTCODECOPY env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    [_, _, _] -> zero_nat;
    addr_word : dest_offset : _ : len : _ ->
      let {
        addr = cast addr_word;
        dest_offset_nat = the_nat dest_offset;
        len_nat = the_nat len;
        new_memory_size = required_memory_size dest_offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        copy_cost_words =
          divide_nat (plus_nat len_nat (nat_of_integer (31 :: Integer)))
            (nat_of_integer (32 :: Integer));
        address_access = address_access_cost sigma addr;
        copy_cost = times_nat g_copy copy_cost_words;
      } in plus_nat (plus_nat address_access copy_cost) memory_expansion;
  });

gas_STATICCALL :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_STATICCALL env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    [_, _, _] -> zero_nat;
    [_, _, _, _] -> zero_nat;
    [_, _, _, _, _] -> zero_nat;
    _ : addr_word : args_offset : args_len : ret_offset : ret_len : _ ->
      let {
        addr = cast addr_word;
        args_offset_nat = the_nat args_offset;
        args_len_nat = the_nat args_len;
        ret_offset_nat = the_nat ret_offset;
        ret_len_nat = the_nat ret_len;
        args_memory_size = required_memory_size args_offset_nat args_len_nat;
        ret_memory_size = required_memory_size ret_offset_nat ret_len_nat;
        new_memory_size = max args_memory_size ret_memory_size;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        address_access = address_access_cost sigma addr;
      } in plus_nat address_access memory_expansion;
  });

g_keccak256word :: forall a. (Numeral a) => a;
g_keccak256word = numeral (Bit0 (Bit1 One));

g_keccak256 :: forall a. (Numeral a) => a;
g_keccak256 = numeral (Bit0 (Bit1 (Bit1 (Bit1 One))));

gas_KECCAK256 :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_KECCAK256 env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    offset : len : _ ->
      let {
        offset_nat = the_nat offset;
        len_nat = the_nat len;
        old_memory_size = memory_size sigma;
        new_memory_size = required_memory_size offset_nat len_nat;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        data_size_words =
          divide_nat (plus_nat len_nat (nat_of_integer (31 :: Integer)))
            (nat_of_integer (32 :: Integer));
        hash_cost =
          plus_nat g_keccak256 (times_nat g_keccak256word data_size_words);
      } in plus_nat hash_cost memory_expansion;
  });

gas_CODECOPY :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_CODECOPY env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    dest_offset : _ : len : _ ->
      let {
        dest_offset_nat = the_nat dest_offset;
        len_nat = the_nat len;
        new_memory_size = required_memory_size dest_offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        copy_cost_words =
          divide_nat (plus_nat len_nat (nat_of_integer (31 :: Integer)))
            (nat_of_integer (32 :: Integer));
        copy_cost = plus_nat g_verylow (times_nat g_copy copy_cost_words);
      } in plus_nat copy_cost memory_expansion;
  });

g_callvalue :: forall a. (Numeral a) => a;
g_callvalue =
  numeral
    (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 (Bit1 (Bit0
  (Bit0 (Bit1 (Bit1 (Bit0 (Bit0 (Bit0 One)))))))))))));

gas_CALLCODE :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_CALLCODE env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    [_, _, _] -> zero_nat;
    [_, _, _, _] -> zero_nat;
    [_, _, _, _, _] -> zero_nat;
    [_, _, _, _, _, _] -> zero_nat;
    _ : addr_word : value : args_offset : args_len : ret_offset : ret_len : _ ->
      let {
        addr = cast addr_word;
        args_offset_nat = the_nat args_offset;
        args_len_nat = the_nat args_len;
        ret_offset_nat = the_nat ret_offset;
        ret_len_nat = the_nat ret_len;
        args_memory_size = required_memory_size args_offset_nat args_len_nat;
        ret_memory_size = required_memory_size ret_offset_nat ret_len_nat;
        new_memory_size = max args_memory_size ret_memory_size;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        address_access = address_access_cost sigma addr;
        value_transfer =
          (if equal_word value zero_word then zero_nat else g_callvalue);
      } in plus_nat (plus_nat address_access value_transfer) memory_expansion;
  });

gas_MSTORE8 :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_MSTORE8 env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    offset : _ : _ ->
      let {
        offset_nat = the_nat offset;
        new_memory_size = required_memory_size offset_nat one_nat;
        old_memory_size = memory_size sigma;
        a = memory_expansion_cost old_memory_size new_memory_size;
      } in plus_nat g_verylow a;
  });

g_create :: forall a. (Numeral a) => a;
g_create =
  numeral
    (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0
  (Bit0 (Bit1 (Bit0 (Bit1 (Bit1 (Bit1 (Bit1 One))))))))))))));

gas_CREATE2 :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_CREATE2 env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    [_, _, _] -> zero_nat;
    _ : offset : len : _ : _ ->
      let {
        offset_nat = the_nat offset;
        len_nat = the_nat len;
        new_memory_size = required_memory_size offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        init_code_cost =
          times_nat (nat_of_integer (2 :: Integer))
            (divide_nat (plus_nat len_nat (nat_of_integer (31 :: Integer)))
              (nat_of_integer (32 :: Integer)));
        hash_cost =
          times_nat g_keccak256word
            (divide_nat (plus_nat len_nat (nat_of_integer (31 :: Integer)))
              (nat_of_integer (32 :: Integer)));
      } in plus_nat (plus_nat (plus_nat g_create init_code_cost) hash_cost)
             memory_expansion;
  });

g_balance :: forall a. (Zero a) => a;
g_balance = zero;

gas_BALANCE :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_BALANCE env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    addr_word : _ ->
      plus_nat g_balance (address_access_cost sigma (cast addr_word));
  });

g_blockhash :: forall a. (Numeral a) => a;
g_blockhash = numeral (Bit0 (Bit0 (Bit1 (Bit0 One))));

original_storage ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
        Mapping
          (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
          (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
original_storage
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = original_storage;

get_original_storage_slot ::
  Evm_env_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
get_original_storage_slot env addr key =
  (case lookupa (original_storage env addr) key of {
    Nothing -> zero_word;
    Just v -> v;
  });

gas_SSTORE_cost ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Bool -> Nat;
gas_SSTORE_cost val current orig warm =
  let {
    base =
      (if equal_word val current then nat_of_integer (100 :: Integer)
        else (if equal_word current orig
               then (if equal_word orig zero_word
                      then nat_of_integer (20000 :: Integer)
                      else nat_of_integer (2900 :: Integer))
               else nat_of_integer (100 :: Integer)));
  } in (if warm then base
         else plus_nat base (nat_of_integer (2100 :: Integer)));

storage ::
  forall a.
    Account_ext a ->
      Mapping
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
storage (Account_ext balance storage transient_storage code nonce more) =
  storage;

get_storage ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Mapping
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
get_storage sigma addr = storage (get_account sigma addr);

get_storage_slot ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
get_storage_slot sigma addr slot =
  (case lookupa (get_storage sigma addr) slot of {
    Nothing -> zero_word;
    Just val -> val;
  });

accessed_storage_keys ::
  forall a.
    Evm_state_ext a ->
      Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
             Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
accessed_storage_keys
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = accessed_storage_keys;

is_storage_warm ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) -> Bool;
is_storage_warm sigma addr key =
  member (addr, key) (fset (accessed_storage_keys sigma));

gas_SSTORE :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_SSTORE env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    key : value : _ ->
      let {
        addr = current_address env;
        current_value = get_storage_slot sigma addr key;
        original_value = get_original_storage_slot env addr key;
        a = is_storage_warm sigma addr key;
      } in gas_SSTORE_cost value current_value original_value a;
  });

gas_REVERT :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_REVERT env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    offset : len : _ ->
      let {
        offset_nat = the_nat offset;
        len_nat = the_nat len;
        new_memory_size = required_memory_size offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
      } in memory_expansion;
  });

gas_RETURN :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_RETURN env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    offset : ret_size : _ ->
      let {
        offset_nat = the_nat offset;
        len_nat = the_nat ret_size;
        new_memory_size = required_memory_size offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
      } in memory_expansion;
  });

gas_MSTORE :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_MSTORE env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    offset : _ : _ ->
      let {
        offset_nat = the_nat offset;
        new_memory_size =
          required_memory_size offset_nat (nat_of_integer (32 :: Integer));
        old_memory_size = memory_size sigma;
        a = memory_expansion_cost old_memory_size new_memory_size;
      } in plus_nat g_verylow a;
  });

gas_CREATE :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_CREATE env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    _ : offset : len : _ ->
      let {
        offset_nat = the_nat offset;
        len_nat = the_nat len;
        new_memory_size = required_memory_size offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        init_code_cost =
          times_nat (nat_of_integer (2 :: Integer))
            (divide_nat (plus_nat len_nat (nat_of_integer (31 :: Integer)))
              (nat_of_integer (32 :: Integer)));
      } in plus_nat (plus_nat g_create init_code_cost) memory_expansion;
  });

g_jumpdest :: forall a. (One a) => a;
g_jumpdest = one;

g_coldsload :: forall a. (Numeral a) => a;
g_coldsload =
  numeral
    (Bit0 (Bit0 (Bit1 (Bit0 (Bit1 (Bit1 (Bit0
  (Bit0 (Bit0 (Bit0 (Bit0 One)))))))))));

storage_access_cost ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) -> Nat;
storage_access_cost sigma addr key =
  (if is_storage_warm sigma addr key then g_warmaccess else g_coldsload);

gas_SLOAD :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_SLOAD env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    key : _ -> storage_access_cost sigma (current_address env) key;
  });

gas_MLOAD :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_MLOAD env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    offset : _ ->
      let {
        offset_nat = the_nat offset;
        new_memory_size =
          required_memory_size offset_nat (nat_of_integer (32 :: Integer));
        old_memory_size = memory_size sigma;
        a = memory_expansion_cost old_memory_size new_memory_size;
      } in plus_nat g_verylow a;
  });

gas_MCOPY :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_MCOPY env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    dest_offset : src_offset : len : _ ->
      plus_nat
        (plus_nat g_verylow
          (times_nat g_copy
            (divide_nat
              (plus_nat (the_nat len) (nat_of_integer (31 :: Integer)))
              (nat_of_integer (32 :: Integer)))))
        (memory_expansion_cost (memory_size sigma)
          (max (required_memory_size (the_nat dest_offset) (the_nat len))
            (required_memory_size (the_nat src_offset) (the_nat len))));
  });

g_logtopic :: forall a. (Numeral a) => a;
g_logtopic =
  numeral (Bit1 (Bit1 (Bit1 (Bit0 (Bit1 (Bit1 (Bit1 (Bit0 One))))))));

g_logdata :: forall a. (Numeral a) => a;
g_logdata = numeral (Bit0 (Bit0 (Bit0 One)));

g_log :: forall a. (Numeral a) => a;
g_log = numeral (Bit1 (Bit1 (Bit1 (Bit0 (Bit1 (Bit1 (Bit1 (Bit0 One))))))));

gas_LOG :: Nat -> Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_LOG num_topics env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    offset : len : _ ->
      let {
        offset_nat = the_nat offset;
        len_nat = the_nat len;
        new_memory_size = required_memory_size offset_nat len_nat;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        log_cost =
          plus_nat (plus_nat g_log (times_nat g_logdata len_nat))
            (times_nat g_logtopic num_topics);
      } in plus_nat log_cost memory_expansion;
  });

gas_LOG4 :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_LOG4 env sigma = gas_LOG (nat_of_integer (4 :: Integer)) env sigma;

gas_LOG3 :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_LOG3 env sigma = gas_LOG (nat_of_integer (3 :: Integer)) env sigma;

gas_LOG2 :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_LOG2 env sigma = gas_LOG (nat_of_integer (2 :: Integer)) env sigma;

gas_LOG1 :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_LOG1 env sigma = gas_LOG one_nat env sigma;

gas_LOG0 :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_LOG0 env sigma = gas_LOG zero_nat env sigma;

gas_CALL :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_CALL env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    [_, _] -> zero_nat;
    [_, _, _] -> zero_nat;
    [_, _, _, _] -> zero_nat;
    [_, _, _, _, _] -> zero_nat;
    [_, _, _, _, _, _] -> zero_nat;
    _ : addr_word : value : args_offset : args_len : ret_offset : ret_len : _ ->
      let {
        addr = cast addr_word;
        args_offset_nat = the_nat args_offset;
        args_len_nat = the_nat args_len;
        ret_offset_nat = the_nat ret_offset;
        ret_len_nat = the_nat ret_len;
        args_memory_size = required_memory_size args_offset_nat args_len_nat;
        ret_memory_size = required_memory_size ret_offset_nat ret_len_nat;
        new_memory_size = max args_memory_size ret_memory_size;
        old_memory_size = memory_size sigma;
        memory_expansion =
          memory_expansion_cost old_memory_size new_memory_size;
        address_access = address_access_cost sigma addr;
        value_transfer =
          (if equal_word value zero_word then zero_nat else g_callvalue);
        new_account =
          (if not (equal_word value zero_word) &&
                is_empty_account (get_account sigma addr)
            then g_newaccount else zero_nat);
      } in plus_nat
             (plus_nat (plus_nat address_access value_transfer) new_account)
             memory_expansion;
  });

length_tailrec :: forall a. [a] -> Nat -> Nat;
length_tailrec [] n = n;
length_tailrec (x : xs) n = length_tailrec xs (suc n);

size_list :: forall a. [a] -> Nat;
size_list xs = length_tailrec xs zero_nat;

drop_bit_integer :: Nat -> Integer -> Integer;
drop_bit_integer n k = Bit_Shifts.drop (integer_of_nat n) k;

drop_bit_int :: Nat -> Int -> Int;
drop_bit_int n (Int_of_integer k) = Int_of_integer (drop_bit_integer n k);

drop_bit_word :: forall a. (Len a) => Nat -> Word a -> Word a;
drop_bit_word n w = Word (drop_bit_int n (the_int w));

and_int :: Int -> Int -> Int;
and_int (Int_of_integer k) (Int_of_integer l) = Int_of_integer (k .&. l);

and_word :: forall a. (Len a) => Word a -> Word a -> Word a;
and_word v w = Word (and_int (the_int v) (the_int w));

bit_word :: forall a. (Len a) => Word a -> Nat -> Bool;
bit_word a n = equal_word (and_word (drop_bit_word n a) one_word) one_word;

to_bl :: forall a. (Len a) => Word a -> [Bool];
to_bl w =
  map (bit_word w) (reverse (upt zero_nat ((len_of :: Itself a -> Nat) Type)));

word_clz :: forall a. (Len a) => Word a -> Nat;
word_clz w = size_list (takeWhile not (to_bl w));

byte_length ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) -> Nat;
byte_length w =
  (if equal_word w zero_word then zero_nat
    else divide_nat
           (plus_nat (minus_nat (nat_of_integer (256 :: Integer)) (word_clz w))
             (nat_of_integer (7 :: Integer)))
           (nat_of_integer (8 :: Integer)));

g_expbyte :: forall a. (Numeral a) => a;
g_expbyte = numeral (Bit0 (Bit1 (Bit0 (Bit0 (Bit1 One)))));

g_exp :: forall a. (Numeral a) => a;
g_exp = numeral (Bit0 (Bit1 (Bit0 One)));

gas_EXP :: Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_EXP env sigma =
  (case stack sigma of {
    [] -> zero_nat;
    [_] -> zero_nat;
    _ : e : _ -> plus_nat g_exp (times_nat g_expbyte (byte_length e));
  });

g_zero :: forall a. (Zero a) => a;
g_zero = zero;

g_high :: forall a. (Numeral a) => a;
g_high = numeral (Bit0 (Bit1 (Bit0 One)));

g_base :: forall a. (Numeral a) => a;
g_base = numeral (Bit0 One);

g_mid :: forall a. (Numeral a) => a;
g_mid = numeral (Bit0 (Bit0 (Bit0 One)));

g_low :: forall a. (Numeral a) => a;
g_low = numeral (Bit1 (Bit0 One));

gas_exec :: Mnemonic -> Evm_env_ext () -> Evm_state_ext () -> Nat;
gas_exec (Arithmetic Stop) env sigma = g_zero;
gas_exec (SystemOp Invalid) env sigma = g_zero;
gas_exec (Arithmetic Add) env sigma = g_verylow;
gas_exec (Arithmetic Sub) env sigma = g_verylow;
gas_exec (Comparison Lt) env sigma = g_verylow;
gas_exec (Comparison Gt) env sigma = g_verylow;
gas_exec (Comparison Slt) env sigma = g_verylow;
gas_exec (Comparison Sgt) env sigma = g_verylow;
gas_exec (Comparison Eqa) env sigma = g_verylow;
gas_exec (Comparison Iszero) env sigma = g_verylow;
gas_exec (Bitwise And) env sigma = g_verylow;
gas_exec (Bitwise Or) env sigma = g_verylow;
gas_exec (Bitwise Xor) env sigma = g_verylow;
gas_exec (Bitwise Not) env sigma = g_verylow;
gas_exec (Bitwise Byte) env sigma = g_verylow;
gas_exec (Bitwise Shl) env sigma = g_verylow;
gas_exec (Bitwise Shr) env sigma = g_verylow;
gas_exec (Bitwise Sar) env sigma = g_verylow;
gas_exec (EnvInfo Calldataload) env sigma = g_verylow;
gas_exec (PushOp (Push push_size val)) env sigma = g_verylow;
gas_exec (DupOp Dup1) env sigma = g_verylow;
gas_exec (DupOp Dup2) env sigma = g_verylow;
gas_exec (DupOp Dup3) env sigma = g_verylow;
gas_exec (DupOp Dup4) env sigma = g_verylow;
gas_exec (DupOp Dup5) env sigma = g_verylow;
gas_exec (DupOp Dup6) env sigma = g_verylow;
gas_exec (DupOp Dup7) env sigma = g_verylow;
gas_exec (DupOp Dup8) env sigma = g_verylow;
gas_exec (DupOp Dup9) env sigma = g_verylow;
gas_exec (DupOp Dup10) env sigma = g_verylow;
gas_exec (DupOp Dup11) env sigma = g_verylow;
gas_exec (DupOp Dup12) env sigma = g_verylow;
gas_exec (DupOp Dup13) env sigma = g_verylow;
gas_exec (DupOp Dup14) env sigma = g_verylow;
gas_exec (DupOp Dup15) env sigma = g_verylow;
gas_exec (DupOp Dup16) env sigma = g_verylow;
gas_exec (SwapOp Swap1) env sigma = g_verylow;
gas_exec (SwapOp Swap2) env sigma = g_verylow;
gas_exec (SwapOp Swap3) env sigma = g_verylow;
gas_exec (SwapOp Swap4) env sigma = g_verylow;
gas_exec (SwapOp Swap5) env sigma = g_verylow;
gas_exec (SwapOp Swap6) env sigma = g_verylow;
gas_exec (SwapOp Swap7) env sigma = g_verylow;
gas_exec (SwapOp Swap8) env sigma = g_verylow;
gas_exec (SwapOp Swap9) env sigma = g_verylow;
gas_exec (SwapOp Swap10) env sigma = g_verylow;
gas_exec (SwapOp Swap11) env sigma = g_verylow;
gas_exec (SwapOp Swap12) env sigma = g_verylow;
gas_exec (SwapOp Swap13) env sigma = g_verylow;
gas_exec (SwapOp Swap14) env sigma = g_verylow;
gas_exec (SwapOp Swap15) env sigma = g_verylow;
gas_exec (SwapOp Swap16) env sigma = g_verylow;
gas_exec (BlockInfo Blobhash) env sigma = g_verylow;
gas_exec (EnvInfo Address) env sigma = g_base;
gas_exec (EnvInfo Origin) env sigma = g_base;
gas_exec (EnvInfo Caller) env sigma = g_base;
gas_exec (EnvInfo Callvalue) env sigma = g_base;
gas_exec (EnvInfo Calldatasize) env sigma = g_base;
gas_exec (EnvInfo Codesize) env sigma = g_base;
gas_exec (EnvInfo Gasprice) env sigma = g_base;
gas_exec (EnvInfo Returndatasize) env sigma = g_base;
gas_exec (BlockInfo Coinbase) env sigma = g_base;
gas_exec (BlockInfo Timestamp) env sigma = g_base;
gas_exec (BlockInfo Number) env sigma = g_base;
gas_exec (BlockInfo Prevrandao) env sigma = g_base;
gas_exec (BlockInfo Gaslimit) env sigma = g_base;
gas_exec (BlockInfo Chainid) env sigma = g_base;
gas_exec (BlockInfo Basefee) env sigma = g_base;
gas_exec (BlockInfo Blobbasefee) env sigma = g_base;
gas_exec (StackOp Pop) env sigma = g_base;
gas_exec (StackOp Pc) env sigma = g_base;
gas_exec (PushOp Push0) env sigma = g_base;
gas_exec (StackOp Msize) env sigma = g_base;
gas_exec (StackOp Gas) env sigma = g_base;
gas_exec (Arithmetic Mul) env sigma = g_low;
gas_exec (Arithmetic Div) env sigma = g_low;
gas_exec (Arithmetic Sdiv) env sigma = g_low;
gas_exec (Arithmetic Mod) env sigma = g_low;
gas_exec (Arithmetic Smod) env sigma = g_low;
gas_exec (Arithmetic Signextend) env sigma = g_low;
gas_exec (BlockInfo Selfbalance) env sigma = g_low;
gas_exec (Arithmetic Addmod) env sigma = g_mid;
gas_exec (Arithmetic Mulmod) env sigma = g_mid;
gas_exec (ControlFlow Jump) env sigma = g_mid;
gas_exec (ControlFlow Jumpi) env sigma = g_high;
gas_exec (BlockInfo Blockhash) env sigma = g_blockhash;
gas_exec (ControlFlow Jumpdest) env sigma = g_jumpdest;
gas_exec (StackOp Tload) env sigma = g_warmaccess;
gas_exec (StackOp Tstore) env sigma = g_warmaccess;
gas_exec (Arithmetic Exp) env sigma = gas_EXP env sigma;
gas_exec (Comparison Keccak256) env sigma = gas_KECCAK256 env sigma;
gas_exec (EnvInfo Balance) env sigma = gas_BALANCE env sigma;
gas_exec (EnvInfo Calldatacopy) env sigma = gas_CALLDATACOPY env sigma;
gas_exec (EnvInfo Codecopy) env sigma = gas_CODECOPY env sigma;
gas_exec (EnvInfo Extcodesize) env sigma = gas_EXTCODESIZE env sigma;
gas_exec (EnvInfo Extcodecopy) env sigma = gas_EXTCODECOPY env sigma;
gas_exec (EnvInfo Returndatacopy) env sigma = gas_RETURNDATACOPY env sigma;
gas_exec (EnvInfo Extcodehash) env sigma = gas_EXTCODEHASH env sigma;
gas_exec (StackOp Mload) env sigma = gas_MLOAD env sigma;
gas_exec (StackOp Mstore) env sigma = gas_MSTORE env sigma;
gas_exec (StackOp Mstore8) env sigma = gas_MSTORE8 env sigma;
gas_exec (StackOp Sload) env sigma = gas_SLOAD env sigma;
gas_exec (StackOp Sstore) env sigma = gas_SSTORE env sigma;
gas_exec (StackOp Mcopy) env sigma = gas_MCOPY env sigma;
gas_exec (LogOp Log0) env sigma = gas_LOG0 env sigma;
gas_exec (LogOp Log1) env sigma = gas_LOG1 env sigma;
gas_exec (LogOp Log2) env sigma = gas_LOG2 env sigma;
gas_exec (LogOp Log3) env sigma = gas_LOG3 env sigma;
gas_exec (LogOp Log4) env sigma = gas_LOG4 env sigma;
gas_exec (SystemOp Create) env sigma = gas_CREATE env sigma;
gas_exec (SystemOp Calla) env sigma = gas_CALL env sigma;
gas_exec (SystemOp Callcode) env sigma = gas_CALLCODE env sigma;
gas_exec (SystemOp Return) env sigma = gas_RETURN env sigma;
gas_exec (SystemOp Delegatecall) env sigma = gas_DELEGATECALL env sigma;
gas_exec (SystemOp Create2) env sigma = gas_CREATE2 env sigma;
gas_exec (SystemOp Staticcall) env sigma = gas_STATICCALL env sigma;
gas_exec (SystemOp Revert) env sigma = gas_REVERT env sigma;
gas_exec (SystemOp Selfdestruct) env sigma = gas_SELFDESTRUCT env sigma;

consume_gas ::
  Mnemonic ->
    Evm_env_ext () ->
      Evm_state_ext () -> (Evm_state_ext () -> Exec_result) -> Exec_result;
consume_gas mn env sigma result =
  (case available (schedule env) mn of {
    True ->
      let {
        cost = gas_exec mn env sigma;
      } in (if less_eq_nat cost (gas sigma)
             then result (gas_update (\ _ -> minus_nat (gas sigma) cost) sigma)
             else CallExit (error_update (\ _ -> True) sigma));
    False -> CallExit (error_update (\ _ -> True) sigma);
  });

eQ_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
eQ_op env sigma =
  consume_gas (Comparison Eqa) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue
            (stack_update
              (\ _ -> (if equal_word x y then one_word else zero_word) : stk)
              sigmaa);
      }));

gT_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
gT_op env sigma =
  consume_gas (Comparison Gt) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue
            (stack_update
              (\ _ -> (if less_word y x then one_word else zero_word) : stk)
              sigmaa);
      }));

lT_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
lT_op env sigma =
  consume_gas (Comparison Lt) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue
            (stack_update
              (\ _ -> (if less_word x y then one_word else zero_word) : stk)
              sigmaa);
      }));

or_int :: Int -> Int -> Int;
or_int (Int_of_integer k) (Int_of_integer l) = Int_of_integer (k .|. l);

or_word :: forall a. (Len a) => Word a -> Word a -> Word a;
or_word v w = Word (or_int (the_int v) (the_int w));

oR_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
oR_op env sigma =
  consume_gas (Bitwise Or) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue (stack_update (\ _ -> or_word x y : stk) sigmaa);
      }));

max_stack_height :: Nat;
max_stack_height = nat_of_integer (1024 :: Integer);

safe_stack_update ::
  [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))] ->
    Evm_state_ext () -> Exec_result;
safe_stack_update stk sigma =
  (if less_eq_nat (size_list stk) max_stack_height
    then Continue (stack_update (\ _ -> stk) sigma)
    else CallExit (error_update (\ _ -> True) sigma));

pC_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
pC_op env sigma =
  consume_gas (StackOp Pc) env sigma
    (\ sigmaa -> safe_stack_update (of_nat (pc sigmaa) : stack sigmaa) sigmaa);

dup_n ::
  Nat ->
    [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))] ->
      Maybe [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))];
dup_n n stk =
  (if less_eq_nat n (size_list stk) && less_nat (size_list stk) max_stack_height
    then let {
           x = nth stk (minus_nat n one_nat);
         } in Just (x : stk)
    else Nothing);

the :: forall a. Maybe a -> a;
the (Just x2) = x2;

bin_rsplit_aux :: Nat -> Nat -> Int -> [Int] -> [Int];
bin_rsplit_aux n m c bs =
  (if equal_nat m zero_nat || equal_nat n zero_nat then bs
    else (case bin_split n c of {
           (a, b) -> bin_rsplit_aux n (minus_nat m n) a (b : bs);
         }));

bin_rsplit :: Nat -> (Nat, Int) -> [Int];
bin_rsplit n w = bin_rsplit_aux n (fst w) (snd w) [];

accessed_storage_keys_update ::
  forall a.
    (Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
            Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0
   (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
             Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0
    (Bit0 (Bit0 (Bit0 Num1)))))))))) ->
      Evm_state_ext a -> Evm_state_ext a;
accessed_storage_keys_update accessed_storage_keysa
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      (accessed_storage_keysa accessed_storage_keys) pc gas logs return_data
      halted errora reverted call_depth gas_refund new_accounts selfdestruct_set
      more;

accessed_addresses_update ::
  forall a.
    (Set (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
      Set (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))) ->
      Evm_state_ext a -> Evm_state_ext a;
accessed_addresses_update accessed_addressesa
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts
      (accessed_addressesa accessed_addresses) accessed_storage_keys pc gas logs
      return_data halted errora reverted call_depth gas_refund new_accounts
      selfdestruct_set more;

tx_creates_contract_update ::
  forall a. (Bool -> Bool) -> Evm_env_ext a -> Evm_env_ext a;
tx_creates_contract_update tx_creates_contracta
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      (tx_creates_contracta tx_creates_contract) executing_code more;

original_storage_update ::
  forall a.
    ((Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
       Mapping
         (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
         (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
        Mapping
          (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
          (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0
  (Bit0 (Bit0 (Bit0 Num1)))))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
original_storage_update original_storagea
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      timestamp number prevrandao chain_id base_fee
      (original_storagea original_storage) block_hashes blob_hashes
      blob_base_fee initial_gas valid_jumpdests tx_creates_contract
      executing_code more;

valid_jumpdests_update ::
  forall a. (Set Nat -> Set Nat) -> Evm_env_ext a -> Evm_env_ext a;
valid_jumpdests_update valid_jumpdestsa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas
      (valid_jumpdestsa valid_jumpdests) tx_creates_contract executing_code
      more;

current_address_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
current_address_update current_addressa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address (current_addressa current_address)
      code_address call_value call_data static_call gas_price gas_limit schedule
      coinbase timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract executing_code more;

origin_address_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
origin_address_update origin_addressa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext (origin_addressa origin_address) caller_address current_address
      code_address call_value call_data static_call gas_price gas_limit schedule
      coinbase timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract executing_code more;

executing_code_update ::
  forall a.
    (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1)))) ->
      IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1))))) ->
      Evm_env_ext a -> Evm_env_ext a;
executing_code_update executing_codea
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract (executing_codea executing_code) more;

caller_address_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
caller_address_update caller_addressa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address (caller_addressa caller_address) current_address
      code_address call_value call_data static_call gas_price gas_limit schedule
      coinbase timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract executing_code more;

code_address_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
code_address_update code_addressa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address
      (code_addressa code_address) call_value call_data static_call gas_price
      gas_limit schedule coinbase timestamp number prevrandao chain_id base_fee
      original_storage block_hashes blob_hashes blob_base_fee initial_gas
      valid_jumpdests tx_creates_contract executing_code more;

initial_gas_update :: forall a. (Nat -> Nat) -> Evm_env_ext a -> Evm_env_ext a;
initial_gas_update initial_gasa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee (initial_gasa initial_gas)
      valid_jumpdests tx_creates_contract executing_code more;

accounts_update ::
  forall a.
    (Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
       (Account_ext ()) ->
      Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
        (Account_ext ())) ->
      Evm_state_ext a -> Evm_state_ext a;
accounts_update accountsa
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size (accountsa accounts)
      accessed_addresses accessed_storage_keys pc gas logs return_data halted
      errora reverted call_depth gas_refund new_accounts selfdestruct_set more;

prevrandao_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
prevrandao_update prevrandaoa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      timestamp number (prevrandaoa prevrandao) chain_id base_fee
      original_storage block_hashes blob_hashes blob_base_fee initial_gas
      valid_jumpdests tx_creates_contract executing_code more;

call_value_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
call_value_update call_valuea
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      (call_valuea call_value) call_data static_call gas_price gas_limit
      schedule coinbase timestamp number prevrandao chain_id base_fee
      original_storage block_hashes blob_hashes blob_base_fee initial_gas
      valid_jumpdests tx_creates_contract executing_code more;

timestamp_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
timestamp_update timestampa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      (timestampa timestamp) number prevrandao chain_id base_fee
      original_storage block_hashes blob_hashes blob_base_fee initial_gas
      valid_jumpdests tx_creates_contract executing_code more;

gas_price_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
gas_price_update gas_pricea
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call (gas_pricea gas_price) gas_limit schedule
      coinbase timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract executing_code more;

gas_limit_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
gas_limit_update gas_limita
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price (gas_limita gas_limit) schedule
      coinbase timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract executing_code more;

call_data_update ::
  forall a.
    ([Word (Bit0 (Bit0 (Bit0 Num1)))] -> [Word (Bit0 (Bit0 (Bit0 Num1)))]) ->
      Evm_env_ext a -> Evm_env_ext a;
call_data_update call_dataa
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value (call_dataa call_data) static_call gas_price gas_limit schedule
      coinbase timestamp number prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract executing_code more;

word_to_bytes ::
  forall a. (Len a) => Word a -> [Word (Bit0 (Bit0 (Bit0 Num1)))];
word_to_bytes w =
  let {
    n = divide_nat ((len_of :: Itself a -> Nat) Type)
          (nat_of_integer (8 :: Integer));
  } in map (\ i ->
             cast (drop_bit_word
                    (times_nat (nat_of_integer (8 :: Integer))
                      (minus_nat (minus_nat n one_nat) i))
                    w))
         (upt zero_nat n);

address_to_rlp_bytes ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
    [Word (Bit0 (Bit0 (Bit0 Num1)))];
address_to_rlp_bytes addr = word_to_bytes addr;

modulo_word :: forall a. (Len a) => Word a -> Word a -> Word a;
modulo_word a b = of_int (modulo_int (the_int a) (the_int b));

take_160_bits ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
take_160_bits w =
  cast (modulo_word w
         (power (of_int (Int_of_integer (2 :: Integer)))
           (nat_of_integer (160 :: Integer))));

test_compute_create_addr ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
test_compute_create_addr sender nonce =
  take_160_bits
    ((\xs -> int_to_word256 (Int_of_integer (EvmHash.keccak256 (map (integer_of_int . word8_to_int) xs))))
      ((\xss -> map int_to_word8 (map Int_of_integer (EvmHash.rlpEncodeBytesList (map (map (integer_of_int . word8_to_int)) xss))))
        [address_to_rlp_bytes sender, word_to_bytes nonce]));

coinbase_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
coinbase_update coinbasea
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule
      (coinbasea coinbase) timestamp number prevrandao chain_id base_fee
      original_storage block_hashes blob_hashes blob_base_fee initial_gas
      valid_jumpdests tx_creates_contract executing_code more;

base_fee_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
base_fee_update base_feea
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      timestamp number prevrandao chain_id (base_feea base_fee) original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract executing_code more;

minus_word :: forall a. (Len a) => Word a -> Word a -> Word a;
minus_word a b = of_int (minus_int (the_int a) (the_int b));

bot_set :: forall a. Set a;
bot_set = Set [];

compute_valid_jumpdests_list ::
  [Word (Bit0 (Bit0 (Bit0 Num1)))] -> Nat -> Set Nat;
compute_valid_jumpdests_list [] uu = bot_set;
compute_valid_jumpdests_list (b : bs) pc =
  (if equal_word b (of_int (Int_of_integer (91 :: Integer)))
    then inserta pc (compute_valid_jumpdests_list bs (plus_nat pc one_nat))
    else (if less_eq_word (of_int (Int_of_integer (96 :: Integer))) b &&
               less_eq_word b (of_int (Int_of_integer (127 :: Integer)))
           then let {
                  push_size =
                    the_nat
                      (minus_word b (of_int (Int_of_integer (95 :: Integer))));
                } in compute_valid_jumpdests_list (drop push_size bs)
                       (plus_nat (plus_nat pc one_nat) push_size)
           else compute_valid_jumpdests_list bs (plus_nat pc one_nat)));

compute_valid_jumpdests ::
  IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1)))) -> Set Nat;
compute_valid_jumpdests code =
  compute_valid_jumpdests_list (list_of code) zero_nat;

balance_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Account_ext a -> Account_ext a;
balance_update balancea
  (Account_ext balance storage transient_storage code nonce more) =
  Account_ext (balancea balance) storage transient_storage code nonce more;

return_data :: forall a. Evm_state_ext a -> [Word (Bit0 (Bit0 (Bit0 Num1)))];
return_data
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = return_data;

number_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Evm_env_ext a -> Evm_env_ext a;
number_update numbera
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data static_call gas_price gas_limit schedule coinbase
      timestamp (numbera number) prevrandao chain_id base_fee original_storage
      block_hashes blob_hashes blob_base_fee initial_gas valid_jumpdests
      tx_creates_contract executing_code more;

part :: forall a b. (Linorder b) => (a -> b) -> b -> [a] -> ([a], ([a], [a]));
part f pivot [] = ([], ([], []));
part f pivot (x : xs) =
  (case part f pivot xs of {
    (lts, (eqs, gts)) ->
      let {
        xa = f x;
      } in (if less xa pivot then (x : lts, (eqs, gts))
             else (if less pivot xa then (lts, (eqs, x : gts))
                    else (lts, (x : eqs, gts))));
  });

sort_key :: forall a b. (Linorder b) => (a -> b) -> [a] -> [a];
sort_key f xs =
  (case xs of {
    [] -> [];
    [_] -> xs;
    [x, y] -> (if less_eq (f x) (f y) then xs else [y, x]);
    _ : _ : _ : _ ->
      (case part f
              (f (nth xs
                   (divide_nat (size_list xs) (nat_of_integer (2 :: Integer)))))
              xs
        of {
        (lts, (eqs, gts)) -> sort_key f lts ++ eqs ++ sort_key f gts;
      });
  });

sorted_list_of_set :: forall a. (Eq a, Linorder a) => Set a -> [a];
sorted_list_of_set (Set xs) = sort_key (\ x -> x) (remdups xs);

copy_storage ::
  Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
    Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
      (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
copy_storage s =
  fold (\ k -> updatea k (the (lookupa s k))) (sorted_list_of_set (keysa s))
    emptya;

init_original_storage ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Mapping
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
init_original_storage sigma = (\ addr -> copy_storage (get_storage sigma addr));

nonce_update ::
  forall a.
    (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Account_ext a -> Account_ext a;
nonce_update noncea
  (Account_ext balance storage transient_storage code nonce more) =
  Account_ext balance storage transient_storage code (noncea nonce) more;

plus_word :: forall a. (Len a) => Word a -> Word a -> Word a;
plus_word a b = of_int (plus_int (the_int a) (the_int b));

code_update ::
  forall a.
    (Maybe (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1))))) ->
      Maybe (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1)))))) ->
      Account_ext a -> Account_ext a;
code_update codea
  (Account_ext balance storage transient_storage code nonce more) =
  Account_ext balance storage transient_storage (codea code) nonce more;

bot_fset :: forall a. Fset a;
bot_fset = Abs_fset bot_set;

process_access_list ::
  [(Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
     [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))])] ->
    (Set (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))),
      Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
             Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0
    (Bit0 (Bit0 (Bit0 Num1))))))))));
process_access_list access_list =
  let {
    addrs = Set (map fst access_list);
    a = fold (\ (addr, a) -> fold (\ key -> finsert (addr, key)) a) access_list
          bot_fset;
  } in (addrs, a);

sum_list :: forall a. (Monoid_add a) => [a] -> a;
sum_list xs = foldr plus xs zero;

access_list_cost ::
  [(Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
     [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))])] ->
    Nat;
access_list_cost access_list =
  let {
    aCCESS_LIST_ADDRESS_COST = nat_of_integer (2400 :: Integer);
    aCCESS_LIST_STORAGE_KEY_COST = nat_of_integer (1900 :: Integer);
    addr_cost = times_nat (size_list access_list) aCCESS_LIST_ADDRESS_COST;
    a = times_nat (sum_list (map (\ (_, a) -> size_list a) access_list))
          aCCESS_LIST_STORAGE_KEY_COST;
  } in plus_nat addr_cost a;

errora :: forall a. Evm_state_ext a -> Bool;
errora
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = errora;

count_nonzero_bytes :: [Word (Bit0 (Bit0 (Bit0 Num1)))] -> Nat;
count_nonzero_bytes dataa =
  size_list (filter (\ b -> not (equal_word b zero_word)) dataa);

count_zero_bytes :: [Word (Bit0 (Bit0 (Bit0 Num1)))] -> Nat;
count_zero_bytes dataa =
  size_list (filter (\ b -> equal_word b zero_word) dataa);

intrinsic_gas :: [Word (Bit0 (Bit0 (Bit0 Num1)))] -> Bool -> Nat;
intrinsic_gas dataa is_creation =
  plus_nat
    (plus_nat
      (plus_nat (nat_of_integer (21000 :: Integer))
        (if is_creation
          then plus_nat (nat_of_integer (32000 :: Integer))
                 (times_nat (nat_of_integer (2 :: Integer))
                   (divide_nat
                     (plus_nat (size_list dataa)
                       (nat_of_integer (31 :: Integer)))
                     (nat_of_integer (32 :: Integer))))
          else zero_nat))
      (times_nat (nat_of_integer (4 :: Integer)) (count_zero_bytes dataa)))
    (times_nat (nat_of_integer (16 :: Integer)) (count_nonzero_bytes dataa));

sup_set :: forall a. (Eq a) => Set a -> Set a -> Set a;
sup_set (Set xs) a = fold inserta xs a;
sup_set (Coset xs) a = Coset (filter (\ x -> not (member x a)) xs);

transient_storage_update ::
  forall a.
    (Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
       (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Mapping
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))) ->
      Account_ext a -> Account_ext a;
transient_storage_update transient_storagea
  (Account_ext balance storage transient_storage code nonce more) =
  Account_ext balance storage (transient_storagea transient_storage) code nonce
    more;

clear_all_transient_storage ::
  Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
    (Account_ext ()) ->
    Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))
      (Account_ext ());
clear_all_transient_storage acc_map =
  fold (\ addr acc_mapa ->
         (case lookupa acc_mapa addr of {
           Nothing -> acc_mapa;
           Just acc ->
             updatea addr (transient_storage_update (\ _ -> emptya) acc)
               acc_mapa;
         }))
    (sorted_list_of_set (keysa acc_map)) acc_map;

selfdestruct_set_update ::
  forall a.
    (Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
      Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))) ->
      Evm_state_ext a -> Evm_state_ext a;
selfdestruct_set_update selfdestruct_seta
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted errora reverted
      call_depth gas_refund new_accounts (selfdestruct_seta selfdestruct_set)
      more;

selfdestruct_set ::
  forall a.
    Evm_state_ext a ->
      Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))));
selfdestruct_set
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = selfdestruct_set;

new_accounts ::
  forall a.
    Evm_state_ext a ->
      Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))));
new_accounts
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = new_accounts;

sorted_list_of_fset :: forall a. (Eq a, Linorder a) => Fset a -> [a];
sorted_list_of_fset xa = sorted_list_of_set (fset xa);

cleanup_selfdestructed :: Evm_state_ext () -> Evm_state_ext ();
cleanup_selfdestructed sigma =
  let {
    removed_accounts =
      fold (\ addr -> updatea addr empty_account)
        (sorted_list_of_fset
          (ffilter (\ addr -> not (member addr (fset (new_accounts sigma))))
            (selfdestruct_set sigma)))
        (accounts sigma);
  } in selfdestruct_set_update (\ _ -> bot_fset)
         (accounts_update (\ _ -> removed_accounts) sigma);

return_data_update ::
  forall a.
    ([Word (Bit0 (Bit0 (Bit0 Num1)))] -> [Word (Bit0 (Bit0 (Bit0 Num1)))]) ->
      Evm_state_ext a -> Evm_state_ext a;
return_data_update return_dataa
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs (return_dataa return_data) halted errora
      reverted call_depth gas_refund new_accounts selfdestruct_set more;

gas_refund_update ::
  forall a. (Nat -> Nat) -> Evm_state_ext a -> Evm_state_ext a;
gas_refund_update gas_refunda
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted errora reverted
      call_depth (gas_refunda gas_refund) new_accounts selfdestruct_set more;

tx_creates_contract :: forall a. Evm_env_ext a -> Bool;
tx_creates_contract
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = tx_creates_contract;

set_account ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Account_ext () -> Evm_state_ext ();
set_account sigma addr acc =
  accounts_update (\ _ -> updatea addr acc (accounts sigma)) sigma;

top_level_cleanup :: Evm_env_ext () -> Evm_state_ext () -> Evm_state_ext ();
top_level_cleanup env sigma =
  let {
    sigma_1 =
      cleanup_selfdestructed
        (accounts_update (\ _ -> clear_all_transient_storage (accounts sigma))
          sigma);
    sigma_2 =
      (if errora sigma_1
        then gas_refund_update (\ _ -> zero_nat)
               (gas_update (\ _ -> zero_nat) sigma_1)
        else sigma_1);
  } in (if tx_creates_contract env && not (errora sigma_2)
         then let {
                contract_addr = current_address env;
                returned_code = return_data sigma_2;
                is_london_or_later = less_eq_schedule LONDON (schedule env);
                starts_with_ef =
                  not (null returned_code) &&
                    equal_word (hd returned_code)
                      (of_int (Int_of_integer (239 :: Integer)));
                sigma_2_checked =
                  (if is_london_or_later && starts_with_ef
                    then gas_refund_update (\ _ -> zero_nat)
                           (gas_update (\ _ -> zero_nat)
                             (error_update (\ _ -> True) sigma_2))
                    else sigma_2);
                code_deposit_cost =
                  times_nat (nat_of_integer (200 :: Integer))
                    (size_list returned_code);
                sigma_3 =
                  (if less_nat (gas sigma_2_checked) code_deposit_cost ||
                        errora sigma_2_checked
                    then return_data_update (\ _ -> [])
                           (error_update (\ _ -> True)
                             (gas_refund_update (\ _ -> zero_nat)
                               (gas_update (\ _ -> zero_nat) sigma_2_checked)))
                    else gas_update
                           (\ _ ->
                             minus_nat (gas sigma_2_checked) code_deposit_cost)
                           sigma_2_checked);
                account = get_account sigma_3 contract_addr;
                a = (if errora sigma_3 then code_update (\ _ -> Nothing) account
                      else code_update
                             (\ _ -> Just (IArray.of_list returned_code))
                             account);
              } in set_account sigma_3 contract_addr a
         else sigma_2);

new_accounts_update ::
  forall a.
    (Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
      Fset (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))))) ->
      Evm_state_ext a -> Evm_state_ext a;
new_accounts_update new_accountsa
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted errora reverted
      call_depth gas_refund (new_accountsa new_accounts) selfdestruct_set more;

memory_size_update ::
  forall a. (Nat -> Nat) -> Evm_state_ext a -> Evm_state_ext a;
memory_size_update memory_sizea
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory (memory_sizea memory_size) accounts
      accessed_addresses accessed_storage_keys pc gas logs return_data halted
      errora reverted call_depth gas_refund new_accounts selfdestruct_set more;

call_depth_update ::
  forall a. (Nat -> Nat) -> Evm_state_ext a -> Evm_state_ext a;
call_depth_update call_deptha
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted errora reverted
      (call_deptha call_depth) gas_refund new_accounts selfdestruct_set more;

reverted_update ::
  forall a. (Bool -> Bool) -> Evm_state_ext a -> Evm_state_ext a;
reverted_update reverteda
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted errora
      (reverteda reverted) call_depth gas_refund new_accounts selfdestruct_set
      more;

return_offset :: forall a. Call_frame_ext a -> Nat;
return_offset
  (Call_frame_ext saved_state saved_env return_offset return_size call_type
    more)
  = return_offset;

memory_update ::
  forall a.
    (Fmap Nat (Word (Bit0 (Bit0 (Bit0 Num1)))) ->
      Fmap Nat (Word (Bit0 (Bit0 (Bit0 Num1))))) ->
      Evm_state_ext a -> Evm_state_ext a;
memory_update memorya
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack (memorya memory) memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data halted errora reverted
      call_depth gas_refund new_accounts selfdestruct_set more;

halted_update :: forall a. (Bool -> Bool) -> Evm_state_ext a -> Evm_state_ext a;
halted_update halteda
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas logs return_data (halteda halted) errora
      reverted call_depth gas_refund new_accounts selfdestruct_set more;

saved_state :: forall a. Call_frame_ext a -> Evm_state_ext ();
saved_state
  (Call_frame_ext saved_state saved_env return_offset return_size call_type
    more)
  = saved_state;

return_size :: forall a. Call_frame_ext a -> Nat;
return_size
  (Call_frame_ext saved_state saved_env return_offset return_size call_type
    more)
  = return_size;

logs_update ::
  forall a.
    ([(Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
        ([Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))],
          [Word (Bit0 (Bit0 (Bit0 Num1)))]))] ->
      [(Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
         ([Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))],
           [Word (Bit0 (Bit0 (Bit0 Num1)))]))]) ->
      Evm_state_ext a -> Evm_state_ext a;
logs_update logsa
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys pc gas (logsa logs) return_data halted errora
      reverted call_depth gas_refund new_accounts selfdestruct_set more;

gas_refund :: forall a. Evm_state_ext a -> Nat;
gas_refund
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = gas_refund;

call_depth :: forall a. Evm_state_ext a -> Nat;
call_depth
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = call_depth;

saved_env :: forall a. Call_frame_ext a -> Evm_env_ext ();
saved_env
  (Call_frame_ext saved_state saved_env return_offset return_size call_type
    more)
  = saved_env;

call_type :: forall a. Call_frame_ext a -> Call_type;
call_type
  (Call_frame_ext saved_state saved_env return_offset return_size call_type
    more)
  = call_type;

pc_update :: forall a. (Nat -> Nat) -> Evm_state_ext a -> Evm_state_ext a;
pc_update pca
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = Evm_state_ext stack memory memory_size accounts accessed_addresses
      accessed_storage_keys (pca pc) gas logs return_data halted errora reverted
      call_depth gas_refund new_accounts selfdestruct_set more;

reverted :: forall a. Evm_state_ext a -> Bool;
reverted
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = reverted;

memory ::
  forall a. Evm_state_ext a -> Fmap Nat (Word (Bit0 (Bit0 (Bit0 Num1))));
memory
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = memory;

logs ::
  forall a.
    Evm_state_ext a ->
      [(Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
         ([Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))],
           [Word (Bit0 (Bit0 (Bit0 Num1)))]))];
logs (Evm_state_ext stack memory memory_size accounts accessed_addresses
       accessed_storage_keys pc gas logs return_data halted errora reverted
       call_depth gas_refund new_accounts selfdestruct_set more)
  = logs;

min :: forall a. (Ord a) => a -> a -> a;
min a b = (if less_eq a b then a else b);

memory_write ::
  Nat ->
    [Word (Bit0 (Bit0 (Bit0 Num1)))] ->
      Fmap Nat (Word (Bit0 (Bit0 (Bit0 Num1)))) ->
        Fmap Nat (Word (Bit0 (Bit0 (Bit0 Num1))));
memory_write offset dataa mem =
  foldl (\ m (i, byte) -> fmupd (plus_nat offset i) byte m) mem
    (zip (upt zero_nat (size_list dataa)) dataa);

test_restore_caller_state ::
  Evm_state_ext () ->
    Call_frame_ext () -> Evm_state_ext () -> Bool -> Evm_state_ext ();
test_restore_caller_state caller_state frame callee_state success_flag =
  let {
    ret_data = return_data callee_state;
    ret_offset = return_offset frame;
    ret_size = return_size frame;
    is_reverted = reverted callee_state;
    should_refund_gas = success_flag || is_reverted;
    should_keep_state = success_flag && not is_reverted;
    stack_value = (if should_keep_state then one_word else zero_word);
    actual_ret_size = min ret_size (size_list ret_data);
    old_mem = memory caller_state;
    old_mem_size = memory_size caller_state;
    updated_mem =
      memory_write ret_offset (take actual_ret_size ret_data) old_mem;
    new_mem_size = max old_mem_size (plus_nat ret_offset ret_size);
    saved_pc = pc (saved_state frame);
    saved_gas = gas (saved_state frame);
  } in (case call_type frame of {
         CallOp ->
           accounts_update
             (\ _ ->
               (if should_keep_state then accounts callee_state
                 else accounts (saved_state frame)))
             (logs_update
               (\ _ ->
                 (if should_keep_state then logs callee_state
                   else logs (saved_state frame)))
               (selfdestruct_set_update
                 (\ _ ->
                   (if should_keep_state then selfdestruct_set callee_state
                     else selfdestruct_set (saved_state frame)))
                 (new_accounts_update
                   (\ _ ->
                     (if should_keep_state then new_accounts callee_state
                       else new_accounts (saved_state frame)))
                   (gas_refund_update
                     (\ _ ->
                       (if should_keep_state then gas_refund callee_state
                         else gas_refund (saved_state frame)))
                     (accessed_storage_keys_update
                       (\ _ -> accessed_storage_keys callee_state)
                       (accessed_addresses_update
                         (\ _ -> accessed_addresses callee_state)
                         (return_data_update (\ _ -> ret_data)
                           (memory_size_update (\ _ -> new_mem_size)
                             (memory_update (\ _ -> updated_mem)
                               (stack_update
                                 (\ _ ->
                                   stack_value :
                                     drop (nat_of_integer (7 :: Integer))
                                       (stack caller_state))
                                 (reverted_update (\ _ -> False)
                                   (error_update (\ _ -> False)
                                     (halted_update (\ _ -> False)
                                       (call_depth_update
 (\ _ -> minus_nat (call_depth callee_state) one_nat)
 (gas_update
   (\ _ ->
     plus_nat saved_gas
       (if should_refund_gas then gas callee_state else zero_nat))
   (pc_update (\ _ -> plus_nat saved_pc one_nat) caller_state))))))))))))))));
         StaticCallOp ->
           accounts_update
             (\ _ ->
               (if should_keep_state then accounts callee_state
                 else accounts (saved_state frame)))
             (logs_update
               (\ _ ->
                 (if should_keep_state then logs callee_state
                   else logs (saved_state frame)))
               (selfdestruct_set_update
                 (\ _ ->
                   (if should_keep_state then selfdestruct_set callee_state
                     else selfdestruct_set (saved_state frame)))
                 (new_accounts_update
                   (\ _ ->
                     (if should_keep_state then new_accounts callee_state
                       else new_accounts (saved_state frame)))
                   (gas_refund_update
                     (\ _ ->
                       (if should_keep_state then gas_refund callee_state
                         else gas_refund (saved_state frame)))
                     (accessed_storage_keys_update
                       (\ _ -> accessed_storage_keys callee_state)
                       (accessed_addresses_update
                         (\ _ -> accessed_addresses callee_state)
                         (return_data_update (\ _ -> ret_data)
                           (memory_size_update (\ _ -> new_mem_size)
                             (memory_update (\ _ -> updated_mem)
                               (stack_update
                                 (\ _ ->
                                   stack_value :
                                     drop (nat_of_integer (6 :: Integer))
                                       (stack caller_state))
                                 (reverted_update (\ _ -> False)
                                   (error_update (\ _ -> False)
                                     (halted_update (\ _ -> False)
                                       (call_depth_update
 (\ _ -> minus_nat (call_depth callee_state) one_nat)
 (gas_update
   (\ _ ->
     plus_nat saved_gas
       (if should_refund_gas then gas callee_state else zero_nat))
   (pc_update (\ _ -> plus_nat saved_pc one_nat) caller_state))))))))))))))));
         CallCodeOp _ ->
           accounts_update
             (\ _ ->
               (if should_keep_state then accounts callee_state
                 else accounts caller_state))
             (logs_update
               (\ _ ->
                 (if should_keep_state then logs callee_state
                   else logs (saved_state frame)))
               (selfdestruct_set_update
                 (\ _ ->
                   (if should_keep_state then selfdestruct_set callee_state
                     else selfdestruct_set (saved_state frame)))
                 (new_accounts_update
                   (\ _ ->
                     (if should_keep_state then new_accounts callee_state
                       else new_accounts (saved_state frame)))
                   (gas_refund_update
                     (\ _ ->
                       (if should_keep_state then gas_refund callee_state
                         else gas_refund (saved_state frame)))
                     (accessed_storage_keys_update
                       (\ _ -> accessed_storage_keys callee_state)
                       (accessed_addresses_update
                         (\ _ -> accessed_addresses callee_state)
                         (return_data_update (\ _ -> ret_data)
                           (memory_size_update (\ _ -> new_mem_size)
                             (memory_update (\ _ -> updated_mem)
                               (stack_update
                                 (\ _ ->
                                   stack_value :
                                     drop (nat_of_integer (7 :: Integer))
                                       (stack caller_state))
                                 (reverted_update (\ _ -> False)
                                   (error_update (\ _ -> False)
                                     (halted_update (\ _ -> False)
                                       (call_depth_update
 (\ _ -> minus_nat (call_depth callee_state) one_nat)
 (gas_update
   (\ _ ->
     plus_nat saved_gas
       (if should_refund_gas then gas callee_state else zero_nat))
   (pc_update (\ _ -> plus_nat saved_pc one_nat) caller_state))))))))))))))));
         DelegateCallOp _ ->
           accounts_update
             (\ _ ->
               (if should_keep_state then accounts callee_state
                 else accounts caller_state))
             (logs_update
               (\ _ ->
                 (if should_keep_state then logs callee_state
                   else logs (saved_state frame)))
               (selfdestruct_set_update
                 (\ _ ->
                   (if should_keep_state then selfdestruct_set callee_state
                     else selfdestruct_set (saved_state frame)))
                 (new_accounts_update
                   (\ _ ->
                     (if should_keep_state then new_accounts callee_state
                       else new_accounts (saved_state frame)))
                   (gas_refund_update
                     (\ _ ->
                       (if should_keep_state then gas_refund callee_state
                         else gas_refund (saved_state frame)))
                     (accessed_storage_keys_update
                       (\ _ -> accessed_storage_keys callee_state)
                       (accessed_addresses_update
                         (\ _ -> accessed_addresses callee_state)
                         (return_data_update (\ _ -> ret_data)
                           (memory_size_update (\ _ -> new_mem_size)
                             (memory_update (\ _ -> updated_mem)
                               (stack_update
                                 (\ _ ->
                                   stack_value :
                                     drop (nat_of_integer (6 :: Integer))
                                       (stack caller_state))
                                 (reverted_update (\ _ -> False)
                                   (error_update (\ _ -> False)
                                     (halted_update (\ _ -> False)
                                       (call_depth_update
 (\ _ -> minus_nat (call_depth callee_state) one_nat)
 (gas_update
   (\ _ ->
     plus_nat saved_gas
       (if should_refund_gas then gas callee_state else zero_nat))
   (pc_update (\ _ -> plus_nat saved_pc one_nat) caller_state))))))))))))))));
         CreateOp new_addr ->
           let {
             existing_account = get_account callee_state new_addr;
             return_data_bytes = return_data callee_state;
             code_size = size_list return_data_bytes;
             deposit_cost =
               times_nat (nat_of_integer (200 :: Integer)) code_size;
             callee_gas = gas callee_state;
             is_london_or_later =
               less_eq_schedule LONDON (schedule (saved_env frame));
             starts_with_ef =
               not (null return_data_bytes) &&
                 equal_word (hd return_data_bytes)
                   (of_int (Int_of_integer (239 :: Integer)));
             rejected_by_eip3541 = is_london_or_later && starts_with_ef;
             can_afford_deposit =
               should_keep_state &&
                 less_eq_nat deposit_cost callee_gas && not rejected_by_eip3541;
             gas_after_deposit =
               (if can_afford_deposit then minus_nat callee_gas deposit_cost
                 else callee_gas);
             updated_account =
               (if can_afford_deposit
                 then code_update
                        (\ _ -> Just (IArray.of_list return_data_bytes))
                        existing_account
                 else existing_account);
             callee_state_with_code =
               (if can_afford_deposit
                 then set_account callee_state new_addr updated_account
                 else callee_state);
             stack_result =
               (if can_afford_deposit then cast new_addr else zero_word);
             gas_to_return =
               (if can_afford_deposit then gas_after_deposit
                 else (if should_refund_gas then callee_gas else zero_nat));
             final_accounts =
               (if can_afford_deposit then accounts callee_state_with_code
                 else accounts caller_state);
           } in logs_update
                  (\ _ ->
                    (if can_afford_deposit then logs callee_state
                      else logs (saved_state frame)))
                  (selfdestruct_set_update
                    (\ _ ->
                      (if can_afford_deposit then selfdestruct_set callee_state
                        else selfdestruct_set (saved_state frame)))
                    (new_accounts_update
                      (\ _ ->
                        (if can_afford_deposit then new_accounts callee_state
                          else new_accounts (saved_state frame)))
                      (gas_refund_update
                        (\ _ ->
                          (if can_afford_deposit then gas_refund callee_state
                            else gas_refund (saved_state frame)))
                        (accessed_storage_keys_update
                          (\ _ -> accessed_storage_keys callee_state)
                          (accessed_addresses_update
                            (\ _ -> accessed_addresses callee_state)
                            (accounts_update (\ _ -> final_accounts)
                              (return_data_update (\ _ -> return_data_bytes)
                                (stack_update
                                  (\ _ ->
                                    stack_result : stack (saved_state frame))
                                  (gas_update
                                    (\ _ -> plus_nat saved_gas gas_to_return)
                                    (pc_update
                                      (\ _ -> plus_nat saved_pc one_nat)
                                      (saved_state frame)))))))))));
       });

halted :: forall a. Evm_state_ext a -> Bool;
halted
  (Evm_state_ext stack memory memory_size accounts accessed_addresses
    accessed_storage_keys pc gas logs return_data halted errora reverted
    call_depth gas_refund new_accounts selfdestruct_set more)
  = halted;

rETURNDATASIZE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
rETURNDATASIZE_op env sigma =
  consume_gas (EnvInfo Returndatasize) env sigma
    (\ sigmaa -> let {
                   size = size_list (return_data sigmaa);
                   word_size = of_nat size;
                   stk = stack sigmaa;
                 } in safe_stack_update (word_size : stk) sigmaa);

rETURNDATACOPY_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
rETURNDATACOPY_op env sigma =
  consume_gas (EnvInfo Returndatacopy) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        dest_offset_val : data_offset_val : size_val : stk ->
          let {
            dest_offset = the_nat dest_offset_val;
            data_offset = the_nat data_offset_val;
            size = the_nat size_val;
            ret_data = return_data sigmaa;
            sigmab =
              (if less_nat (size_list ret_data) (plus_nat data_offset size)
                then error_update (\ _ -> True) sigmaa else sigmaa);
            to_copy = take size (drop data_offset ret_data);
            old_mem = memory sigmab;
            updated_mem = memory_write dest_offset to_copy old_mem;
            new_memory_size = required_memory_size dest_offset size;
            updated_mem_size = max (memory_size sigmab) new_memory_size;
          } in (if errora sigmab then CallExit sigmab
                 else Continue
                        (memory_size_update (\ _ -> updated_mem_size)
                          (memory_update (\ _ -> updated_mem)
                            (stack_update (\ _ -> stk) sigmab))));
      }));

mark_address_warm ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Evm_state_ext ();
mark_address_warm sigma addr =
  accessed_addresses_update (\ _ -> inserta addr (accessed_addresses sigma))
    sigma;

test_EXTCODEHASH_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
test_EXTCODEHASH_op env sigma =
  consume_gas (EnvInfo Extcodehash) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        address_val : stk ->
          let {
            address = cast address_val;
            sigmab = mark_address_warm sigmaa address;
            account = get_account sigmab address;
            hash =
              (if is_empty_account account then zero_word
                else (case code account of {
                       Nothing ->
                         (\xs -> int_to_word256 (Int_of_integer (EvmHash.keccak256 (map (integer_of_int . word8_to_int) xs))))
                           [];
                       Just code_array ->
                         (\xs -> int_to_word256 (Int_of_integer (EvmHash.keccak256 (map (integer_of_int . word8_to_int) xs))))
                           (list_of code_array);
                     }));
          } in Continue (stack_update (\ _ -> hash : stk) sigmab);
      }));

set_balance ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Evm_state_ext ();
set_balance sigma addr bal =
  let {
    acc = get_account sigma addr;
  } in set_account sigma addr (balance_update (\ _ -> bal) acc);

get_balance ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
get_balance sigma addr = balancea (get_account sigma addr);

sELFDESTRUCT_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sELFDESTRUCT_op env sigma =
  consume_gas (SystemOp Selfdestruct) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        target_word : _ ->
          let {
            target = cast target_word;
            current = current_address env;
            is_cancun = less_eq_schedule CANCUN (schedule env);
            sigmaaa = mark_address_warm sigmaa target;
            current_balance = get_balance sigmaaa current;
            sigmaab =
              (if less_word zero_word current_balance &&
                    not (equal_word current target)
                then let {
                       target_balance = get_balance sigmaaa target;
                       sigma_tmp =
                         set_balance sigmaaa target
                           (plus_word target_balance current_balance);
                       sigma_tmpa = set_balance sigma_tmp current zero_word;
                     } in sigma_tmpa
                else sigmaaa);
            should_destroy =
              (if is_cancun then member current (fset (new_accounts sigma))
                else True);
            a = (if should_destroy
                  then selfdestruct_set_update
                         (\ _ -> finsert current (selfdestruct_set sigmaab))
                         sigmaab
                  else sigmaab);
          } in CallExit a;
      }));

get_target_code_and_jumpdests ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1)))), Set Nat);
get_target_code_and_jumpdests sigma target_addr =
  let {
    target_account = get_account sigma target_addr;
    target_code = (case code target_account of {
                    Nothing -> IArray.of_list [];
                    Just codea -> codea;
                  });
    a = compute_valid_jumpdests target_code;
  } in (target_code, a);

fmlookup :: forall a b. (Eq a) => Fmap a b -> a -> Maybe b;
fmlookup (Fmap_of_list m) = map_of m;

mem_read_byte ::
  Nat ->
    Fmap Nat (Word (Bit0 (Bit0 (Bit0 Num1)))) -> Word (Bit0 (Bit0 (Bit0 Num1)));
mem_read_byte i mem = (case fmlookup mem i of {
                        Nothing -> zero_word;
                        Just byte -> byte;
                      });

memory_read ::
  Nat ->
    Nat ->
      Fmap Nat (Word (Bit0 (Bit0 (Bit0 Num1)))) ->
        [Word (Bit0 (Bit0 (Bit0 Num1)))];
memory_read offset ret_size mem =
  map (\ i -> mem_read_byte i mem) (upt offset (plus_nat offset ret_size));

expand_memory_for_call ::
  Nat ->
    Nat ->
      Nat ->
        Nat ->
          Evm_state_ext () ->
            ([Word (Bit0 (Bit0 (Bit0 Num1)))], Evm_state_ext ());
expand_memory_for_call args_offset args_size ret_offset ret_size sigma =
  let {
    call_data = memory_read args_offset args_size (memory sigma);
    args_memory_size = required_memory_size args_offset args_size;
    ret_memory_size = required_memory_size ret_offset ret_size;
    new_memory_size = max args_memory_size ret_memory_size;
    updated_mem_size = max (memory_size sigma) new_memory_size;
    a = memory_size_update (\ _ -> updated_mem_size) sigma;
  } in (call_data, a);

caller_address ::
  forall a.
    Evm_env_ext a -> Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
caller_address
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = caller_address;

create_call_frame ::
  Evm_state_ext () ->
    Evm_env_ext () -> Nat -> Nat -> Nat -> Call_type -> Call_frame_ext ();
create_call_frame sigma_saved env gas_after_call ret_offset ret_size
  call_type_tag =
  Call_frame_ext (gas_update (\ _ -> gas_after_call) sigma_saved) env ret_offset
    ret_size call_type_tag ();

call_value ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
call_value
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = call_value;

compute_call_gas ::
  Nat ->
    Nat ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Bool -> (Nat, Nat);
compute_call_gas requested_gas remaining_gas value has_stipend =
  let {
    stipend =
      (if has_stipend && not (equal_word value zero_word)
        then nat_of_integer (2300 :: Integer) else zero_nat);
    gas_cap =
      minus_nat remaining_gas
        (divide_nat remaining_gas (nat_of_integer (64 :: Integer)));
    sent_gas = min requested_gas gas_cap;
    gas_for_call = plus_nat sent_gas stipend;
    a = minus_nat remaining_gas sent_gas;
  } in (gas_for_call, a);

call_depth_check :: Evm_state_ext () -> Bool;
call_depth_check sigma =
  less_nat (call_depth sigma) (nat_of_integer (1024 :: Integer));

fmempty :: forall a b. Fmap a b;
fmempty = Fmap_of_list [];

init_call_state ::
  Evm_state_ext () ->
    Nat ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
        Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
          Evm_state_ext ();
init_call_state sigma gas_for_call caller_addr target_addr =
  accessed_addresses_update
    (\ _ ->
      inserta caller_addr (inserta target_addr (accessed_addresses sigma)))
    (error_update (\ _ -> False)
      (halted_update (\ _ -> False)
        (call_depth_update (\ _ -> plus_nat (call_depth sigma) one_nat)
          (gas_update (\ _ -> gas_for_call)
            (pc_update (\ _ -> zero_nat)
              (memory_size_update (\ _ -> zero_nat)
                (memory_update (\ _ -> fmempty)
                  (stack_update (\ _ -> []) sigma))))))));

dELEGATECALL_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dELEGATECALL_op env sigma =
  consume_gas (SystemOp Delegatecall) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        call_gas_val :
          target_addr_val :
            args_offset_val :
              args_size_val : ret_offset_val : ret_size_val : stk
          -> let {
               call_gas = the_nat call_gas_val;
               target_addr = cast target_addr_val;
               args_offset = the_nat args_offset_val;
               args_size = the_nat args_size_val;
               ret_offset = the_nat ret_offset_val;
               ret_size = the_nat ret_size_val;
             } in (case expand_memory_for_call args_offset args_size ret_offset
                          ret_size sigmaa
                    of {
                    (call_data, sigma_mem) ->
                      (case get_target_code_and_jumpdests sigma_mem target_addr
                        of {
                        (target_code, jumpdests) ->
                          (case compute_call_gas call_gas (gas sigma_mem)
                                  zero_word False
                            of {
                            (gas_for_call, gas_after_call) ->
                              let {
                                new_env =
                                  executing_code_update (\ _ -> target_code)
                                    (valid_jumpdests_update (\ _ -> jumpdests)
                                      (call_data_update (\ _ -> call_data)
(call_value_update (\ _ -> call_value env)
  (code_address_update (\ _ -> target_addr)
    (current_address_update (\ _ -> current_address env)
      (caller_address_update (\ _ -> caller_address env) env))))));
                                new_state =
                                  init_call_state sigma_mem gas_for_call
                                    (current_address env) target_addr;
                                call_frame =
                                  create_call_frame sigma_mem env gas_after_call
                                    ret_offset ret_size
                                    (DelegateCallOp target_addr);
                              } in (if not (call_depth_check sigma_mem)
                                     then Continue
    (return_data_update (\ _ -> [])
      (pc_update (\ _ -> plus_nat (pc sigma_mem) one_nat)
        (stack_update (\ _ -> zero_word : stk) sigma_mem)))
                                     else Call new_env new_state call_frame);
                          });
                      });
                  });
      }));

call_data :: forall a. Evm_env_ext a -> [Word (Bit0 (Bit0 (Bit0 Num1)))];
call_data
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = call_data;

cALLDATASIZE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cALLDATASIZE_op env sigma =
  consume_gas (EnvInfo Calldatasize) env sigma
    (\ sigmaa ->
      safe_stack_update (of_nat (size_list (call_data env)) : stack sigmaa)
        sigmaa);

cALLDATALOAD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cALLDATALOAD_op env sigma =
  consume_gas (EnvInfo Calldataload) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        offset : stk ->
          let {
            off = the_nat offset;
            calldata = call_data env;
            slice =
              take (nat_of_integer (32 :: Integer))
                (drop off calldata ++
                  replicate (nat_of_integer (32 :: Integer)) zero_word);
            value = word_rcat slice;
          } in Continue (stack_update (\ _ -> value : stk) sigmaa);
      }));

cALLDATACOPY_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cALLDATACOPY_op env sigma =
  consume_gas (EnvInfo Calldatacopy) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        mem_offset : data_offset : sz : stk ->
          let {
            off_mem = the_nat mem_offset;
            off_data = the_nat data_offset;
            size_val = the_nat sz;
            calldata = call_data env;
            calldata_len = size_list calldata;
            read_calldata_byte =
              (\ i ->
                (if less_nat (plus_nat off_data i) calldata_len
                  then nth calldata (plus_nat off_data i) else zero_word));
            data_bytes = map read_calldata_byte (upt zero_nat size_val);
            old_mem = memory sigmaa;
            updated_mem = memory_write off_mem data_bytes old_mem;
            new_memory_size = required_memory_size off_mem size_val;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (memory_update (\ _ -> updated_mem)
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

mem_expand :: Nat -> Nat -> Evm_state_ext () -> Evm_state_ext ();
mem_expand offset len state =
  memory_size_update
    (\ _ -> max (memory_size state) (required_memory_size offset len)) state;

mem_read ::
  Nat ->
    Nat ->
      Evm_state_ext () -> (Evm_state_ext (), [Word (Bit0 (Bit0 (Bit0 Num1)))]);
mem_read offset len state = let {
                              statea = mem_expand offset len state;
                              a = memory_read offset len (memory statea);
                            } in (statea, a);

test_KECCAK256_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
test_KECCAK256_op env sigma =
  consume_gas (Comparison Keccak256) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        mem_offset : mem_size : stk ->
          (case mem_read (the_nat mem_offset) (the_nat mem_size) sigmaa of {
            (sigmab, bytes) ->
              let {
                hash =
                  (\xs -> int_to_word256 (Int_of_integer (EvmHash.keccak256 (map (integer_of_int . word8_to_int) xs))))
                    bytes;
              } in Continue (stack_update (\ _ -> hash : stk) sigmab);
          });
      }));

get_current_account :: Evm_env_ext () -> Evm_state_ext () -> Account_ext ();
get_current_account env sigma = get_account sigma (current_address env);

sELFBALANCE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sELFBALANCE_op env sigma =
  consume_gas (BlockInfo Selfbalance) env sigma
    (\ sigmaa ->
      safe_stack_update
        (balancea (get_current_account env sigma) : stack sigmaa) sigmaa);

eXTCODESIZE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
eXTCODESIZE_op env sigma =
  consume_gas (EnvInfo Extcodesize) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        addr_word : rest_stack ->
          let {
            addr = cast addr_word;
            sigmab = mark_address_warm sigmaa addr;
            acc = get_account sigmab addr;
            code_len = (case code acc of {
                         Nothing -> zero_nat;
                         Just a -> length a;
                       });
          } in Continue
                 (stack_update (\ _ -> of_nat code_len : rest_stack) sigmab);
      }));

eXTCODECOPY_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
eXTCODECOPY_op env sigma =
  consume_gas (EnvInfo Extcodecopy) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        addr_word : dest_offset_val : code_offset_val : size_val : stk ->
          let {
            addr = cast addr_word;
            dest_offset = the_nat dest_offset_val;
            code_offset = the_nat code_offset_val;
            size_nat = the_nat size_val;
            sigmab = mark_address_warm sigmaa addr;
            code_bytes = (case code (get_account sigmab addr) of {
                           Nothing -> [];
                           Just a -> list_of a;
                         });
            slice = take size_nat (drop code_offset code_bytes);
            slice_len = size_list slice;
            padded_slice =
              (if less_nat slice_len size_nat
                then slice ++ replicate (minus_nat size_nat slice_len) zero_word
                else slice);
            old_mem = memory sigmab;
            updated_mem = memory_write dest_offset padded_slice old_mem;
            new_memory_size = required_memory_size dest_offset size_nat;
            updated_mem_size = max (memory_size sigmab) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (memory_update (\ _ -> updated_mem)
                     (stack_update (\ _ -> stk) sigmab)));
      }));

blob_base_fee ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
blob_base_fee
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = blob_base_fee;

bLOBBASEFEE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
bLOBBASEFEE_op env sigma =
  consume_gas (BlockInfo Blobbasefee) env sigma
    (\ sigmaa -> safe_stack_update (blob_base_fee env : stack sigmaa) sigmaa);

static_call_update ::
  forall a. (Bool -> Bool) -> Evm_env_ext a -> Evm_env_ext a;
static_call_update static_calla
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = Evm_env_ext origin_address caller_address current_address code_address
      call_value call_data (static_calla static_call) gas_price gas_limit
      schedule coinbase timestamp number prevrandao chain_id base_fee
      original_storage block_hashes blob_hashes blob_base_fee initial_gas
      valid_jumpdests tx_creates_contract executing_code more;

create_call_env ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        [Word (Bit0 (Bit0 (Bit0 Num1)))] ->
          Evm_env_ext () -> Evm_state_ext () -> Evm_env_ext ();
create_call_env caller target value input_data current_env sigma =
  let {
    target_account = get_account sigma target;
    target_code = (case code target_account of {
                    Nothing -> IArray.of_list [];
                    Just codea -> codea;
                  });
    jumpdests = compute_valid_jumpdests target_code;
  } in executing_code_update (\ _ -> target_code)
         (valid_jumpdests_update (\ _ -> jumpdests)
           (call_data_update (\ _ -> input_data)
             (call_value_update (\ _ -> value)
               (code_address_update (\ _ -> target)
                 (current_address_update (\ _ -> target)
                   (caller_address_update (\ _ -> caller) current_env))))));

sTATICCALL_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sTATICCALL_op env sigma =
  consume_gas (SystemOp Staticcall) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        call_gas_val :
          target_addr_val :
            args_offset_val :
              args_size_val : ret_offset_val : ret_size_val : stk
          -> let {
               call_gas = the_nat call_gas_val;
               target_addr = cast target_addr_val;
               args_offset = the_nat args_offset_val;
               args_size = the_nat args_size_val;
               ret_offset = the_nat ret_offset_val;
               ret_size = the_nat ret_size_val;
             } in (case expand_memory_for_call args_offset args_size ret_offset
                          ret_size sigmaa
                    of {
                    (call_data, sigma_mem) ->
                      (case compute_call_gas call_gas (gas sigma_mem) zero_word
                              False
                        of {
                        (gas_for_call, gas_after_call) ->
                          let {
                            new_env =
                              executing_code_update
                                (\ _ ->
                                  (case code (get_account sigma_mem target_addr)
                                    of {
                                    Nothing -> IArray.of_list [];
                                    Just c -> c;
                                  }))
                                (static_call_update (\ _ -> True)
                                  (create_call_env (current_address env)
                                    target_addr zero_word call_data env
                                    sigma_mem));
                            new_state =
                              init_call_state sigma_mem gas_for_call
                                (current_address env) target_addr;
                            call_frame =
                              create_call_frame sigma_mem env gas_after_call
                                ret_offset ret_size StaticCallOp;
                          } in (if not (call_depth_check sigma_mem)
                                 then Continue
(return_data_update (\ _ -> [])
  (pc_update (\ _ -> plus_nat (pc sigma_mem) one_nat)
    (stack_update (\ _ -> zero_word : stk) sigma_mem)))
                                 else Call new_env new_state call_frame);
                      });
                  });
      }));

mask_int :: Nat -> Int;
mask_int n = Int_of_integer (mask_integer n);

mask_word :: forall a. (Len a) => Nat -> Word a;
mask_word n = Word (mask_int (min ((len_of :: Itself a -> Nat) Type) n));

not_int :: Int -> Int;
not_int (Int_of_integer k) = Int_of_integer (Data.Bits.complement k);

not_word :: forall a. (Len a) => Word a -> Word a;
not_word w = of_int (not_int (the_int w));

sIGNEXTEND_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sIGNEXTEND_op env sigma =
  consume_gas (Arithmetic Signextend) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        w_k : w_x : stk ->
          let {
            k = nat (the_int w_k);
          } in (if less_eq_nat (nat_of_integer (32 :: Integer)) k
                 then Continue (stack_update (\ _ -> w_x : stk) sigmaa)
                 else let {
                        bit_pos = times_nat (nat_of_integer (8 :: Integer)) k;
                        byte_val =
                          and_word (drop_bit_word bit_pos w_x)
                            (of_nat (nat_of_integer (255 :: Integer)));
                        sign_bit =
                          and_word byte_val
                            (of_nat (nat_of_integer (128 :: Integer)));
                        sign_extend_bits =
                          not_word
                            (mask_word
                              (plus_nat bit_pos
                                (nat_of_integer (8 :: Integer))));
                        keep_bits =
                          mask_word
                            (plus_nat bit_pos (nat_of_integer (8 :: Integer)));
                        res = (if not (equal_word sign_bit zero_word)
                                then or_word w_x sign_extend_bits
                                else and_word w_x keep_bits);
                      } in Continue (stack_update (\ _ -> res : stk) sigmaa));
      }));

prevrandao ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
prevrandao
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = prevrandao;

pREVRANDAO_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
pREVRANDAO_op env sigma =
  consume_gas (BlockInfo Prevrandao) env sigma
    (\ sigmaa -> safe_stack_update (prevrandao env : stack sigmaa) sigmaa);

mAX_INITCODE_SIZE :: Nat;
mAX_INITCODE_SIZE = nat_of_integer (49152 :: Integer);

less_schedule :: Schedule -> Schedule -> Bool;
less_schedule =
  rec_schedule (\ a -> (case a of {
                         LONDON -> False;
                         SHANGHAI -> True;
                         CANCUN -> True;
                       }))
    (\ a -> (case a of {
              LONDON -> False;
              SHANGHAI -> False;
              CANCUN -> True;
            }))
    (\ a -> (case a of {
              LONDON -> False;
              SHANGHAI -> False;
              CANCUN -> False;
            }));

initcode_size_ok :: Schedule -> Nat -> Bool;
initcode_size_ok sched len =
  less_schedule sched SHANGHAI || less_eq_nat len mAX_INITCODE_SIZE;

word_to_bytesa ::
  forall a. (Len a) => Word a -> [Word (Bit0 (Bit0 (Bit0 Num1)))];
word_to_bytesa w =
  map (\ i ->
        cast (and_word
               (drop_bit_word (times_nat i (nat_of_integer (8 :: Integer))) w)
               (of_int (Int_of_integer (255 :: Integer)))))
    (reverse
      (upt zero_nat
        (divide_nat ((len_of :: Itself a -> Nat) Type)
          (nat_of_integer (8 :: Integer)))));

test_compute_create2_addr ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      [Word (Bit0 (Bit0 (Bit0 Num1)))] ->
        Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
test_compute_create2_addr sender salt init_code =
  take_160_bits
    ((\xs -> int_to_word256 (Int_of_integer (EvmHash.keccak256 (map (integer_of_int . word8_to_int) xs))))
      (of_int (Int_of_integer (255 :: Integer)) :
        word_to_bytesa sender ++
          word_to_bytesa salt ++
            word_to_bytesa
              ((\xs -> int_to_word256 (Int_of_integer (EvmHash.keccak256 (map (integer_of_int . word8_to_int) xs))))
                init_code)));

set_nonce ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Evm_state_ext ();
set_nonce sigma addr n =
  let {
    acc = get_account sigma addr;
  } in set_account sigma addr (nonce_update (\ _ -> n) acc);

test_CREATE2_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
test_CREATE2_op env sigma =
  consume_gas (SystemOp Create2) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        value : offset : mlength : salt : rest_stack ->
          let {
            off = the_nat offset;
            len = the_nat mlength;
            init_code = memory_read off len (memory sigmaa);
            new_memory_size = required_memory_size off len;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
            sigma_mem = memory_size_update (\ _ -> updated_mem_size) sigmaa;
            caller_addr = current_address env;
            caller_account = get_account sigma_mem caller_addr;
            caller_nonce = nonce caller_account;
            caller_balance = balancea caller_account;
            new_address = test_compute_create2_addr caller_addr salt init_code;
            depth_ok = call_depth_check sigma_mem;
            initcode_ok = initcode_size_ok (schedule env) len;
            balance_ok = less_eq_word value caller_balance;
            target_account = get_account sigma_mem new_address;
            has_code = (case code target_account of {
                         Nothing -> False;
                         Just c -> less_nat zero_nat (size_list (list_of c));
                       });
            collision =
              has_code || not (equal_word (nonce target_account) zero_word);
            can_create = depth_ok && balance_ok && not collision;
          } in (if not initcode_ok
                 then CallExit (error_update (\ _ -> True) sigmaa)
                 else (if not can_create
                        then let {
                               sigma_nonce =
                                 set_nonce sigma_mem caller_addr
                                   (plus_word caller_nonce one_word);
                               sigma_warm =
                                 accessed_addresses_update
                                   (\ _ ->
                                     inserta new_address
                                       (accessed_addresses sigma_nonce))
                                   sigma_nonce;
                             } in Continue
                                    (return_data_update (\ _ -> [])
                                      (pc_update
(\ _ -> plus_nat (pc sigma_nonce) one_nat)
(stack_update (\ _ -> zero_word : rest_stack) sigma_warm)))
                        else let {
                               sigma_nonce =
                                 set_nonce sigma_mem caller_addr
                                   (plus_word caller_nonce one_word);
                               new_contract_account =
                                 code_update (\ _ -> Nothing)
                                   (balance_update (\ _ -> value)
                                     (nonce_update (\ _ -> one_word)
                                       empty_account));
                               sigma_created =
                                 set_account sigma_nonce new_address
                                   new_contract_account;
                               sigma_bal =
                                 set_balance
                                   (set_balance sigma_created caller_addr
                                     (minus_word caller_balance value))
                                   new_address value;
                               new_env =
                                 executing_code_update
                                   (\ _ -> IArray.of_list init_code)
                                   (call_data_update (\ _ -> [])
                                     (call_value_update (\ _ -> value)
                                       (caller_address_update
 (\ _ -> caller_addr)
 (code_address_update (\ _ -> new_address)
   (current_address_update (\ _ -> new_address) env)))));
                               available_gas = gas sigma_bal;
                               forwarded_gas =
                                 minus_nat available_gas
                                   (divide_nat available_gas
                                     (nat_of_integer (64 :: Integer)));
                               caller_gas_after =
                                 minus_nat available_gas forwarded_gas;
                               call_frame =
                                 Call_frame_ext
                                   (gas_update (\ _ -> caller_gas_after)
                                     (stack_update (\ _ -> rest_stack)
                                       sigma_bal))
                                   env zero_nat zero_nat (CreateOp new_address)
                                   ();
                               callee_state =
                                 accessed_addresses_update
                                   (\ _ ->
                                     inserta caller_addr
                                       (inserta new_address
 (accessed_addresses (saved_state call_frame))))
                                   (error_update (\ _ -> False)
                                     (halted_update (\ _ -> False)
                                       (gas_update (\ _ -> forwarded_gas)
 (call_depth_update
   (\ _ -> plus_nat (call_depth (saved_state call_frame)) one_nat)
   (return_data_update (\ _ -> [])
     (memory_size_update (\ _ -> zero_nat)
       (memory_update (\ _ -> fmempty)
         (stack_update (\ _ -> [])
           (pc_update (\ _ -> zero_nat) (saved_state call_frame))))))))));
                             } in Call new_env callee_state call_frame));
      }));

timestamp ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
timestamp
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = timestamp;

tIMESTAMP_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
tIMESTAMP_op env sigma =
  consume_gas (BlockInfo Timestamp) env sigma
    (\ sigmaa -> safe_stack_update (timestamp env : stack sigmaa) sigmaa);

cALLVALUE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cALLVALUE_op env sigma =
  consume_gas (EnvInfo Callvalue) env sigma
    (\ sigmaa -> safe_stack_update (call_value env : stack sigmaa) sigmaa);

block_hashes ::
  forall a.
    Evm_env_ext a ->
      Nat ->
        Maybe (Word (Bit0 (Bit0 (Bit0 (Bit0
(Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
block_hashes
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = block_hashes;

bLOCKHASH_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
bLOCKHASH_op env sigma =
  consume_gas (BlockInfo Blockhash) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        block_num : stk ->
          let {
            block_hash = (case block_hashes env (the_nat block_num) of {
                           Nothing -> zero_word;
                           Just hash -> hash;
                         });
          } in Continue (stack_update (\ _ -> block_hash : stk) sigmaa);
      }));

test_CREATE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
test_CREATE_op env sigma =
  consume_gas (SystemOp Create) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        value : offset : mlength : rest_stack ->
          let {
            off = the_nat offset;
            len = the_nat mlength;
            init_code = memory_read off len (memory sigmaa);
            new_memory_size = required_memory_size off len;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
            sigma_mem = memory_size_update (\ _ -> updated_mem_size) sigmaa;
            caller_addr = current_address env;
            caller_account = get_account sigma_mem caller_addr;
            caller_nonce = nonce caller_account;
            caller_balance = balancea caller_account;
            new_address = test_compute_create_addr caller_addr caller_nonce;
            depth_ok = call_depth_check sigma_mem;
            initcode_ok = initcode_size_ok (schedule env) len;
            balance_ok = less_eq_word value caller_balance;
            target_account = get_account sigma_mem new_address;
            has_code = (case code target_account of {
                         Nothing -> False;
                         Just c -> less_nat zero_nat (size_list (list_of c));
                       });
            collision =
              has_code || not (equal_word (nonce target_account) zero_word);
            can_create = depth_ok && balance_ok && not collision;
          } in (if not initcode_ok
                 then CallExit (error_update (\ _ -> True) sigmaa)
                 else (if not can_create
                        then let {
                               sigma_nonce =
                                 set_nonce sigma_mem caller_addr
                                   (plus_word caller_nonce one_word);
                               sigma_warm =
                                 accessed_addresses_update
                                   (\ _ ->
                                     inserta new_address
                                       (accessed_addresses sigma_nonce))
                                   sigma_nonce;
                             } in Continue
                                    (return_data_update (\ _ -> [])
                                      (pc_update
(\ _ -> plus_nat (pc sigma_nonce) one_nat)
(stack_update (\ _ -> zero_word : rest_stack) sigma_warm)))
                        else let {
                               sigma_nonce =
                                 set_nonce sigma_mem caller_addr
                                   (plus_word caller_nonce one_word);
                               new_contract_account =
                                 code_update (\ _ -> Nothing)
                                   (balance_update (\ _ -> value)
                                     (nonce_update (\ _ -> one_word)
                                       empty_account));
                               sigma_created =
                                 set_account sigma_nonce new_address
                                   new_contract_account;
                               sigma_bal =
                                 set_balance
                                   (set_balance sigma_created caller_addr
                                     (minus_word caller_balance value))
                                   new_address value;
                               new_env =
                                 executing_code_update
                                   (\ _ -> IArray.of_list init_code)
                                   (call_data_update (\ _ -> [])
                                     (call_value_update (\ _ -> value)
                                       (caller_address_update
 (\ _ -> caller_addr)
 (code_address_update (\ _ -> new_address)
   (current_address_update (\ _ -> new_address) env)))));
                               available_gas = gas sigma_bal;
                               forwarded_gas =
                                 minus_nat available_gas
                                   (divide_nat available_gas
                                     (nat_of_integer (64 :: Integer)));
                               caller_gas_after =
                                 minus_nat available_gas forwarded_gas;
                               call_frame =
                                 Call_frame_ext
                                   (gas_update (\ _ -> caller_gas_after)
                                     (stack_update (\ _ -> rest_stack)
                                       sigma_bal))
                                   env zero_nat zero_nat (CreateOp new_address)
                                   ();
                               callee_state =
                                 accessed_addresses_update
                                   (\ _ ->
                                     inserta caller_addr
                                       (inserta new_address
 (accessed_addresses (saved_state call_frame))))
                                   (error_update (\ _ -> False)
                                     (halted_update (\ _ -> False)
                                       (gas_update (\ _ -> forwarded_gas)
 (call_depth_update
   (\ _ -> plus_nat (call_depth (saved_state call_frame)) one_nat)
   (return_data_update (\ _ -> [])
     (memory_size_update (\ _ -> zero_nat)
       (memory_update (\ _ -> fmempty)
         (stack_update (\ _ -> [])
           (pc_update (\ _ -> zero_nat) (saved_state call_frame))))))))));
                             } in Call new_env callee_state call_frame));
      }));

jUMPDEST_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
jUMPDEST_op env sigma = consume_gas (ControlFlow Jumpdest) env sigma Continue;

gas_price ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
gas_price
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = gas_price;

gASPRICE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
gASPRICE_op env sigma =
  consume_gas (EnvInfo Gasprice) env sigma
    (\ sigmaa -> safe_stack_update (gas_price env : stack sigmaa) sigmaa);

gas_limit ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
gas_limit
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = gas_limit;

gASLIMIT_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
gASLIMIT_op env sigma =
  consume_gas (BlockInfo Gaslimit) env sigma
    (\ sigmaa -> safe_stack_update (gas_limit env : stack sigmaa) sigmaa);

coinbase ::
  forall a.
    Evm_env_ext a -> Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
coinbase
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = coinbase;

cOINBASE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cOINBASE_op env sigma =
  consume_gas (BlockInfo Coinbase) env sigma
    (\ sigmaa -> safe_stack_update (cast (coinbase env) : stack sigmaa) sigmaa);

executing_code ::
  forall a. Evm_env_ext a -> IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1))));
executing_code
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = executing_code;

get_current_code ::
  Evm_env_ext () ->
    Evm_state_ext () -> IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1))));
get_current_code env sigma = executing_code env;

cODESIZE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cODESIZE_op env sigma =
  consume_gas (EnvInfo Codesize) env sigma
    (\ sigmaa ->
      let {
        code_array = get_current_code env sigmaa;
        code_len = length code_array;
      } in safe_stack_update (of_nat code_len : stack sigmaa) sigmaa);

cODECOPY_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cODECOPY_op env sigma =
  consume_gas (EnvInfo Codecopy) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        dest_offset_val : code_offset_val : size_val : stk ->
          let {
            dest_offset = the_nat dest_offset_val;
            code_offset = the_nat code_offset_val;
            size_nat = the_nat size_val;
            code_array = get_current_code env sigmaa;
            code_bytes = list_of code_array;
            slice = take size_nat (drop code_offset code_bytes);
            slice_len = size_list slice;
            padded_slice =
              (if less_nat slice_len size_nat
                then slice ++ replicate (minus_nat size_nat slice_len) zero_word
                else slice);
            _ = plus_nat dest_offset size_nat;
            old_mem = memory sigmaa;
            updated_mem = memory_write dest_offset padded_slice old_mem;
            new_memory_size = required_memory_size dest_offset size_nat;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (memory_update (\ _ -> updated_mem)
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

cALLCODE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cALLCODE_op env sigma =
  consume_gas (SystemOp Callcode) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        call_gas_val :
          target_addr_val :
            call_value :
              args_offset_val :
                args_size_val : ret_offset_val : ret_size_val : stk
          -> let {
               call_gas = the_nat call_gas_val;
               target_addr = cast target_addr_val;
               args_offset = the_nat args_offset_val;
               args_size = the_nat args_size_val;
               ret_offset = the_nat ret_offset_val;
               ret_size = the_nat ret_size_val;
             } in (case expand_memory_for_call args_offset args_size ret_offset
                          ret_size sigmaa
                    of {
                    (call_data, sigma_mem) ->
                      let {
                        sigma_accessed =
                          accessed_addresses_update
                            (\ _ ->
                              inserta target_addr
                                (accessed_addresses sigma_mem))
                            sigma_mem;
                        current_addr = current_address env;
                        current_balance =
                          get_balance sigma_accessed current_addr;
                        has_sufficient_balance =
                          less_eq_word call_value current_balance;
                      } in (case get_target_code_and_jumpdests sigma_accessed
                                   target_addr
                             of {
                             (target_code, jumpdests) ->
                               let {
                                 stipend =
                                   (if less_word zero_word call_value
                                     then nat_of_integer (2300 :: Integer)
                                     else zero_nat);
                               } in (case compute_call_gas call_gas
    (gas sigma_accessed) call_value True
                                      of {
                                      (gas_for_call, gas_after_call) ->
let {
  new_env =
    executing_code_update (\ _ -> target_code)
      (valid_jumpdests_update (\ _ -> jumpdests)
        (call_data_update (\ _ -> call_data)
          (call_value_update (\ _ -> call_value)
            (code_address_update (\ _ -> target_addr)
              (current_address_update (\ _ -> current_address env)
                (caller_address_update (\ _ -> current_address env) env))))));
  new_state =
    init_call_state sigma_accessed gas_for_call current_addr target_addr;
  call_frame =
    create_call_frame sigma_accessed env gas_after_call ret_offset ret_size
      (CallCodeOp target_addr);
} in (if not (call_depth_check sigma_accessed) || not has_sufficient_balance
       then Continue
              (gas_update (\ _ -> plus_nat (gas sigma_accessed) stipend)
                (return_data_update (\ _ -> [])
                  (pc_update (\ _ -> plus_nat (pc sigma_accessed) one_nat)
                    (stack_update (\ _ -> zero_word : stk) sigma_accessed))))
       else Call new_env new_state call_frame);
                                    });
                           });
                  });
      }));

blob_hashes ::
  forall a.
    Evm_env_ext a ->
      [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))];
blob_hashes
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = blob_hashes;

bLOBHASH_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
bLOBHASH_op env sigma =
  consume_gas (BlockInfo Blobhash) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        idx_word : stk ->
          let {
            idx = the_nat idx_word;
            hashes = blob_hashes env;
            value =
              (if less_nat idx (size_list hashes) then nth hashes idx
                else zero_word);
          } in Continue (stack_update (\ _ -> value : stk) sigmaa);
      }));

mSTORE8_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
mSTORE8_op env sigma =
  consume_gas (StackOp Mstore8) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        offset : value : stk ->
          let {
            off = the_nat offset;
            byte_val =
              cast (and_word value (of_int (Int_of_integer (255 :: Integer))));
            old_mem = memory sigmaa;
            updated_mem = memory_write off [byte_val] old_mem;
            new_memory_size = required_memory_size off one_nat;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (memory_update (\ _ -> updated_mem)
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

iNVALID_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
iNVALID_op uu sigma = CallExit (error_update (\ _ -> True) sigma);

chain_id ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
chain_id
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = chain_id;

cHAINID_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cHAINID_op env sigma =
  consume_gas (BlockInfo Chainid) env sigma
    (\ sigmaa -> safe_stack_update (chain_id env : stack sigmaa) sigmaa);

base_fee ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
base_fee
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = base_fee;

bASEFEE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
bASEFEE_op env sigma =
  consume_gas (BlockInfo Basefee) env sigma
    (\ sigmaa -> safe_stack_update (base_fee env : stack sigmaa) sigmaa);

bALANCE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
bALANCE_op env sigma =
  consume_gas (EnvInfo Balance) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        addr_word : stk ->
          let {
            addr = cast addr_word;
            sigmab = mark_address_warm sigmaa addr;
            bal = balancea (get_account sigmab addr);
          } in Continue (stack_update (\ _ -> bal : stk) sigmab);
      }));

aDDRESS_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
aDDRESS_op env sigma =
  consume_gas (EnvInfo Address) env sigma
    (\ sigmaa ->
      safe_stack_update (cast (current_address env) : stack sigmaa) sigmaa);

transient_storage ::
  forall a.
    Account_ext a ->
      Mapping
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
transient_storage
  (Account_ext balance storage transient_storage code nonce more) =
  transient_storage;

set_Tstorage_slot ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
          Evm_state_ext ();
set_Tstorage_slot sigma addr slot val =
  let {
    acc = get_account sigma addr;
    new_storage = updatea slot val (transient_storage acc);
  } in set_account sigma addr
         (transient_storage_update (\ _ -> new_storage) acc);

tSTORE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
tSTORE_op env sigma =
  consume_gas (StackOp Tstore) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        key : val : stk -> let {
                             addr = current_address env;
                             sigmab = set_Tstorage_slot sigmaa addr key val;
                           } in Continue (stack_update (\ _ -> stk) sigmab);
      }));

swap_n ::
  Nat ->
    [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))] ->
      Maybe [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))];
swap_n n stk =
  (if less_nat n (size_list stk) then let {
x = hd stk;
y = nth stk n;
stka = list_update stk zero_nat y;
a = list_update stka n x;
                                      } in Just a
    else Nothing);

sWAP16_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP16_op env sigma =
  consume_gas (SwapOp Swap16) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (16 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP15_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP15_op env sigma =
  consume_gas (SwapOp Swap15) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (15 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP14_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP14_op env sigma =
  consume_gas (SwapOp Swap14) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (14 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP13_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP13_op env sigma =
  consume_gas (SwapOp Swap13) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (13 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP12_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP12_op env sigma =
  consume_gas (SwapOp Swap12) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (12 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP11_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP11_op env sigma =
  consume_gas (SwapOp Swap11) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (11 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP10_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP10_op env sigma =
  consume_gas (SwapOp Swap10) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (10 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sstore_gas_refund ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) -> Int;
sstore_gas_refund val current orig =
  (if not (equal_word val current)
    then (if equal_word current orig
           then (if not (equal_word orig zero_word) && equal_word val zero_word
                  then Int_of_integer (4800 :: Integer) else zero_int)
           else plus_int
                  (if not (equal_word orig zero_word)
                    then (if equal_word current zero_word
                           then uminus_int (Int_of_integer (4800 :: Integer))
                           else (if equal_word val zero_word
                                  then Int_of_integer (4800 :: Integer)
                                  else zero_int))
                    else zero_int)
                  (if equal_word val orig
                    then (if equal_word orig zero_word
                           then Int_of_integer (19900 :: Integer)
                           else Int_of_integer (2800 :: Integer))
                    else zero_int))
    else zero_int);

storage_update ::
  forall a.
    (Mapping (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
       (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))) ->
      Mapping
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))) ->
      Account_ext a -> Account_ext a;
storage_update storagea
  (Account_ext balance storage transient_storage code nonce more) =
  Account_ext balance (storagea storage) transient_storage code nonce more;

set_storage_slot ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
          Evm_state_ext ();
set_storage_slot sigma addr slot val =
  let {
    acc = get_account sigma addr;
    new_storage = updatea slot val (storage acc);
  } in set_account sigma addr (storage_update (\ _ -> new_storage) acc);

sSTORE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sSTORE_op env sigma =
  consume_gas (StackOp Sstore) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        key : val : stk ->
          let {
            addr = current_address env;
            current = get_storage_slot sigmaa addr key;
            orig = get_original_storage_slot env addr key;
            _ = is_storage_warm sigmaa addr key;
            refund = sstore_gas_refund val current orig;
            sigmab = set_storage_slot sigmaa addr key val;
            current_refund = int_of_nat (gas_refund sigmab);
            new_refund_int = plus_int current_refund refund;
            new_refund =
              (if less_int new_refund_int zero_int then zero_nat
                else nat new_refund_int);
            a = error_update (\ _ -> False)
                  (accessed_storage_keys_update
                    (\ _ -> finsert (addr, key) (accessed_storage_keys sigmab))
                    (gas_refund_update (\ _ -> new_refund)
                      (stack_update (\ _ -> stk) sigmab)));
          } in Continue a;
      }));

rEVERT_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
rEVERT_op env sigma =
  consume_gas (SystemOp Revert) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        offset : ret_size : _ ->
          let {
            off = the_nat offset;
            sz = the_nat ret_size;
            revert_data = memory_read off sz (memory sigmaa);
            new_memory_size = required_memory_size off sz;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
            a = memory_size_update (\ _ -> updated_mem_size)
                  (reverted_update (\ _ -> True)
                    (halted_update (\ _ -> True)
                      (return_data_update (\ _ -> revert_data) sigmaa)));
          } in CallExit a;
      }));

rETURN_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
rETURN_op env sigma =
  consume_gas (SystemOp Return) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        offset : ret_size : _ ->
          let {
            off = the_nat offset;
            sz = the_nat ret_size;
            return_data = memory_read off sz (memory sigmaa);
            new_memory_size = required_memory_size off sz;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
            a = memory_size_update (\ _ -> updated_mem_size)
                  (halted_update (\ _ -> True)
                    (return_data_update (\ _ -> return_data) sigmaa));
          } in CallExit a;
      }));

origin_address ::
  forall a.
    Evm_env_ext a -> Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
origin_address
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = origin_address;

oRIGIN_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
oRIGIN_op env sigma =
  consume_gas (EnvInfo Origin) env sigma
    (\ sigmaa ->
      safe_stack_update (cast (origin_address env) : stack sigmaa) sigmaa);

number ::
  forall a.
    Evm_env_ext a ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
number
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = number;

nUMBER_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
nUMBER_op env sigma =
  consume_gas (BlockInfo Number) env sigma
    (\ sigmaa -> safe_stack_update (number env : stack sigmaa) sigmaa);

mULMOD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
mULMOD_op env sigma =
  consume_gas (Arithmetic Mulmod) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        a : b : m : stk ->
          (if equal_word m zero_word
            then Continue (stack_update (\ _ -> zero_word : stk) sigmaa)
            else Continue
                   (stack_update
                     (\ _ ->
                       of_int
                         (modulo_int (times_int (the_int a) (the_int b))
                           (the_int m)) :
                         stk)
                     sigmaa));
      }));

word_rsplit :: forall a b. (Len a, Len b) => Word a -> [Word b];
word_rsplit w =
  map of_int
    (bin_rsplit ((len_of :: Itself b -> Nat) Type)
      ((len_of :: Itself a -> Nat) Type, the_int w));

mSTORE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
mSTORE_op env sigma =
  consume_gas (StackOp Mstore) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        offset : value : stk ->
          let {
            off = the_nat offset;
            bytes = word_rsplit value;
            old_mem = memory sigmaa;
            updated_mem = memory_write off bytes old_mem;
            new_memory_size =
              required_memory_size off (nat_of_integer (32 :: Integer));
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (memory_update (\ _ -> updated_mem)
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

iSZERO_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
iSZERO_op env sigma =
  consume_gas (Comparison Iszero) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : stk ->
          Continue
            (stack_update
              (\ _ ->
                (if equal_word x zero_word then one_word else zero_word) : stk)
              sigmaa);
      }));

cALLER_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cALLER_op env sigma =
  consume_gas (EnvInfo Caller) env sigma
    (\ sigmaa ->
      safe_stack_update (cast (caller_address env) : stack sigmaa) sigmaa);

aDDMOD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
aDDMOD_op env sigma =
  consume_gas (Arithmetic Addmod) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        a : b : m : stk ->
          (if equal_word m zero_word
            then Continue (stack_update (\ _ -> zero_word : stk) sigmaa)
            else Continue
                   (stack_update
                     (\ _ ->
                       of_int
                         (modulo_int (plus_int (the_int a) (the_int b))
                           (the_int m)) :
                         stk)
                     sigmaa));
      }));

get_Tstorage ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Mapping
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
        (Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))));
get_Tstorage sigma addr = transient_storage (get_account sigma addr);

get_Tstorage_slot ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
get_Tstorage_slot sigma addr slot =
  (case lookupa (get_Tstorage sigma addr) slot of {
    Nothing -> zero_word;
    Just val -> val;
  });

tLOAD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
tLOAD_op env sigma =
  consume_gas (StackOp Tload) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        key : stk -> let {
                       addr = current_address env;
                       val = get_Tstorage_slot sigmaa addr key;
                     } in Continue (stack_update (\ _ -> val : stk) sigmaa);
      }));

sWAP9_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP9_op env sigma =
  consume_gas (SwapOp Swap9) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (9 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP8_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP8_op env sigma =
  consume_gas (SwapOp Swap8) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (8 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP7_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP7_op env sigma =
  consume_gas (SwapOp Swap7) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (7 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP6_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP6_op env sigma =
  consume_gas (SwapOp Swap6) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (6 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP5_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP5_op env sigma =
  consume_gas (SwapOp Swap5) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (5 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP4_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP4_op env sigma =
  consume_gas (SwapOp Swap4) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (4 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP3_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP3_op env sigma =
  consume_gas (SwapOp Swap3) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (3 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP2_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP2_op env sigma =
  consume_gas (SwapOp Swap2) env sigma
    (\ sigmaa ->
      (case swap_n (nat_of_integer (2 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sWAP1_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sWAP1_op env sigma =
  consume_gas (SwapOp Swap1) env sigma
    (\ sigmaa -> (case swap_n one_nat (stack sigmaa) of {
                   Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
                   Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
                 }));

mark_storage_warm ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Evm_state_ext ();
mark_storage_warm sigma addr key =
  accessed_storage_keys_update
    (\ _ -> finsert (addr, key) (accessed_storage_keys sigma)) sigma;

sLOAD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sLOAD_op env sigma =
  consume_gas (StackOp Sload) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        key : stk ->
          let {
            addr = current_address env;
            val = get_storage_slot sigmaa addr key;
            sigmab = mark_storage_warm sigmaa addr key;
          } in Continue
                 (error_update (\ _ -> False)
                   (stack_update (\ _ -> val : stk) sigmab));
      }));

pUSH0_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
pUSH0_op env sigma =
  consume_gas (PushOp Push0) env sigma
    (\ sigmaa -> safe_stack_update (zero_word : stack sigmaa) sigmaa);

mSIZE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
mSIZE_op env sigma =
  consume_gas (StackOp Msize) env sigma
    (\ sigmaa ->
      let {
        mem_size_bytes = memory_size sigmaa;
      } in safe_stack_update (of_nat mem_size_bytes : stack sigmaa) sigmaa);

mLOAD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
mLOAD_op env sigma =
  consume_gas (StackOp Mload) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        offset : stk ->
          let {
            off = the_nat offset;
            old_mem = memory sigmaa;
            bytes = memory_read off (nat_of_integer (32 :: Integer)) old_mem;
            value = word_rcat bytes;
            new_memory_size =
              required_memory_size off (nat_of_integer (32 :: Integer));
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (memory_update (\ _ -> old_mem)
                     (stack_update (\ _ -> value : stk) sigmaa)));
      }));

mCOPY_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
mCOPY_op env sigma =
  consume_gas (StackOp Mcopy) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        dst_offset : src_offset : sz : stk ->
          let {
            d = the_nat dst_offset;
            s = the_nat src_offset;
            n = the_nat sz;
            old_mem = memory sigmaa;
            src_bytes = memory_read s n old_mem;
            updated_mem = memory_write d src_bytes old_mem;
            new_memory_size =
              max (required_memory_size d n) (required_memory_size s n);
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (memory_update (\ _ -> updated_mem)
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

valid_jumpdests :: forall a. Evm_env_ext a -> Set Nat;
valid_jumpdests
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = valid_jumpdests;

jUMPI_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
jUMPI_op env sigma =
  consume_gas (ControlFlow Jumpi) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        dest : cond : stk ->
          let {
            pca = the_nat dest;
          } in (if not (equal_word cond zero_word)
                 then (if member pca (valid_jumpdests env)
                        then Continue
                               (pc_update (\ _ -> pca)
                                 (stack_update (\ _ -> stk) sigmaa))
                        else CallExit
                               (error_update (\ _ -> True)
                                 (stack_update (\ _ -> stk) sigmaa)))
                 else Continue
                        (pc_update (\ _ -> plus_nat (pc sigmaa) one_nat)
                          (stack_update (\ _ -> stk) sigmaa)));
      }));

dUP16_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP16_op env sigma =
  consume_gas (DupOp Dup16) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (16 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP15_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP15_op env sigma =
  consume_gas (DupOp Dup15) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (15 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP14_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP14_op env sigma =
  consume_gas (DupOp Dup14) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (14 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP13_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP13_op env sigma =
  consume_gas (DupOp Dup13) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (13 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP12_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP12_op env sigma =
  consume_gas (DupOp Dup12) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (12 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP11_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP11_op env sigma =
  consume_gas (DupOp Dup11) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (11 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP10_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP10_op env sigma =
  consume_gas (DupOp Dup10) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (10 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

sTOP_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sTOP_op env sigma =
  consume_gas (Arithmetic Stop) env sigma
    (\ sigmaa -> CallExit (halted_update (\ _ -> True) sigmaa));

sdiv_trunc :: Int -> Int -> Int;
sdiv_trunc x y =
  (if equal_int y zero_int then zero_int
    else (if equal_int x
               (uminus_int
                 (power (Int_of_integer (2 :: Integer))
                   (nat_of_integer (255 :: Integer)))) &&
               equal_int y (uminus_int one_int)
           then uminus_int
                  (power (Int_of_integer (2 :: Integer))
                    (nat_of_integer (255 :: Integer)))
           else (if less_eq_int zero_int x == less_eq_int zero_int y
                  then divide_int (abs_int x) (abs_int y)
                  else uminus_int (divide_int (abs_int x) (abs_int y)))));

smod_trunc :: Int -> Int -> Int;
smod_trunc x y =
  (if equal_int y zero_int then zero_int
    else minus_int x (times_int (sdiv_trunc x y) y));

push_bit_int :: Nat -> Int -> Int;
push_bit_int n (Int_of_integer k) = Int_of_integer (push_bit_integer n k);

bit_integer :: Integer -> Nat -> Bool;
bit_integer k n =
  not (k .&. push_bit_integer n (1 :: Integer) == (0 :: Integer));

bit_int :: Int -> Nat -> Bool;
bit_int (Int_of_integer k) n = bit_integer k n;

the_signed_int :: forall a. (Len a) => Word a -> Int;
the_signed_int w =
  let {
    k = the_int w;
  } in (if bit_int k
             (minus_nat ((len_of :: Itself a -> Nat) Type) (suc zero_nat))
         then plus_int k
                (push_bit_int ((len_of :: Itself a -> Nat) Type)
                  (uminus_int one_int))
         else k);

sMOD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sMOD_op env sigma =
  consume_gas (Arithmetic Smod) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          (if equal_word y zero_word
            then Continue (stack_update (\ _ -> zero_word : stk) sigmaa)
            else Continue
                   (stack_update
                     (\ _ ->
                       of_int
                         (smod_trunc (the_signed_int x) (the_signed_int y)) :
                         stk)
                     sigmaa));
      }));

sDIV_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sDIV_op env sigma =
  consume_gas (Arithmetic Sdiv) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          (if equal_word y zero_word
            then Continue (stack_update (\ _ -> zero_word : stk) sigmaa)
            else Continue
                   (stack_update
                     (\ _ ->
                       of_int
                         (sdiv_trunc (the_signed_int x) (the_signed_int y)) :
                         stk)
                     sigmaa));
      }));

lOG4_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
lOG4_op env sigma =
  consume_gas (LogOp Log4) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        topic4 : topic3 : topic2 : topic1 : mem_offset : sz : stk ->
          let {
            off_mem = the_nat mem_offset;
            size_val = the_nat sz;
            data_bytes = memory_read off_mem size_val (memory sigmaa);
            new_log =
              (current_address env,
                ([topic1, topic2, topic3, topic4], data_bytes));
            new_memory_size = required_memory_size off_mem size_val;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (logs_update (\ _ -> logs sigmaa ++ [new_log])
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

lOG3_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
lOG3_op env sigma =
  consume_gas (LogOp Log3) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        topic3 : topic2 : topic1 : mem_offset : sz : stk ->
          let {
            off_mem = the_nat mem_offset;
            size_val = the_nat sz;
            data_bytes = memory_read off_mem size_val (memory sigmaa);
            new_log =
              (current_address env, ([topic1, topic2, topic3], data_bytes));
            new_memory_size = required_memory_size off_mem size_val;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (logs_update (\ _ -> logs sigmaa ++ [new_log])
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

lOG2_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
lOG2_op env sigma =
  consume_gas (LogOp Log2) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        topic2 : topic1 : mem_offset : sz : stk ->
          let {
            off_mem = the_nat mem_offset;
            size_val = the_nat sz;
            data_bytes = memory_read off_mem size_val (memory sigmaa);
            new_log = (current_address env, ([topic1, topic2], data_bytes));
            new_memory_size = required_memory_size off_mem size_val;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (logs_update (\ _ -> logs sigmaa ++ [new_log])
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

lOG1_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
lOG1_op env sigma =
  consume_gas (LogOp Log1) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        topic1 : mem_offset : sz : stk ->
          let {
            off_mem = the_nat mem_offset;
            size_val = the_nat sz;
            data_bytes = memory_read off_mem size_val (memory sigmaa);
            new_log = (current_address env, ([topic1], data_bytes));
            new_memory_size = required_memory_size off_mem size_val;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (logs_update (\ _ -> logs sigmaa ++ [new_log])
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

lOG0_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
lOG0_op env sigma =
  consume_gas (LogOp Log0) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        mem_offset : sz : stk ->
          let {
            off_mem = the_nat mem_offset;
            size_val = the_nat sz;
            data_bytes = memory_read off_mem size_val (memory sigmaa);
            new_log = (current_address env, ([], data_bytes));
            new_memory_size = required_memory_size off_mem size_val;
            updated_mem_size = max (memory_size sigmaa) new_memory_size;
          } in Continue
                 (memory_size_update (\ _ -> updated_mem_size)
                   (logs_update (\ _ -> logs sigmaa ++ [new_log])
                     (stack_update (\ _ -> stk) sigmaa)));
      }));

jUMP_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
jUMP_op env sigma =
  consume_gas (ControlFlow Jump) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : stk ->
          let {
            pc = the_nat x;
          } in (if member pc (valid_jumpdests env)
                 then Continue
                        (pc_update (\ _ -> pc)
                          (stack_update (\ _ -> stk) sigmaa))
                 else CallExit
                        (error_update (\ _ -> True)
                          (stack_update (\ _ -> stk) sigmaa)));
      }));

dUP9_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP9_op env sigma =
  consume_gas (DupOp Dup9) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (9 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP8_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP8_op env sigma =
  consume_gas (DupOp Dup8) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (8 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP7_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP7_op env sigma =
  consume_gas (DupOp Dup7) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (7 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP6_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP6_op env sigma =
  consume_gas (DupOp Dup6) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (6 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP5_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP5_op env sigma =
  consume_gas (DupOp Dup5) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (5 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP4_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP4_op env sigma =
  consume_gas (DupOp Dup4) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (4 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP3_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP3_op env sigma =
  consume_gas (DupOp Dup3) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (3 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP2_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP2_op env sigma =
  consume_gas (DupOp Dup2) env sigma
    (\ sigmaa ->
      (case dup_n (nat_of_integer (2 :: Integer)) (stack sigmaa) of {
        Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
        Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
      }));

dUP1_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dUP1_op env sigma =
  consume_gas (DupOp Dup1) env sigma
    (\ sigmaa -> (case dup_n one_nat (stack sigmaa) of {
                   Nothing -> CallExit (error_update (\ _ -> True) sigmaa);
                   Just stk -> Continue (stack_update (\ _ -> stk) sigmaa);
                 }));

static_call :: forall a. Evm_env_ext a -> Bool;
static_call
  (Evm_env_ext origin_address caller_address current_address code_address
    call_value call_data static_call gas_price gas_limit schedule coinbase
    timestamp number prevrandao chain_id base_fee original_storage block_hashes
    blob_hashes blob_base_fee initial_gas valid_jumpdests tx_creates_contract
    executing_code more)
  = static_call;

cALL_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
cALL_op env sigma =
  consume_gas (SystemOp Calla) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_, _, _, _, _, _] -> CallExit (error_update (\ _ -> True) sigmaa);
        call_gas_val :
          target_addr_val :
            call_value :
              args_offset_val :
                args_size_val : ret_offset_val : ret_size_val : stk
          -> (if static_call env && less_word zero_word call_value
               then CallExit (error_update (\ _ -> True) sigmaa)
               else let {
                      call_gas = the_nat call_gas_val;
                      target_addr = cast target_addr_val;
                      args_offset = the_nat args_offset_val;
                      args_size = the_nat args_size_val;
                      ret_offset = the_nat ret_offset_val;
                      ret_size = the_nat ret_size_val;
                    } in (case expand_memory_for_call args_offset args_size
                                 ret_offset ret_size sigmaa
                           of {
                           (call_data, sigma_mem) ->
                             let {
                               caller_addr = current_address env;
                               caller_balance =
                                 get_balance sigma_mem caller_addr;
                               has_sufficient_balance =
                                 less_eq_word call_value caller_balance;
                               depth_ok = call_depth_check sigma_mem;
                               stipend =
                                 (if less_word zero_word call_value
                                   then nat_of_integer (2300 :: Integer)
                                   else zero_nat);
                             } in (if not depth_ok || not has_sufficient_balance
                                    then Continue
   (gas_update (\ _ -> plus_nat (gas sigma_mem) stipend)
     (return_data_update (\ _ -> [])
       (pc_update (\ _ -> plus_nat (pc sigma_mem) one_nat)
         (stack_update (\ _ -> zero_word : stk) sigma_mem))))
                                    else let {
   callee_balance = get_balance sigma_mem target_addr;
   sigma_after_caller_bal =
     set_balance sigma_mem caller_addr (minus_word caller_balance call_value);
   sigma_transferred =
     set_balance sigma_after_caller_bal target_addr
       (plus_word callee_balance call_value);
 } in (case compute_call_gas call_gas (gas sigma_transferred) call_value
              (less_word zero_word call_value)
        of {
        (gas_for_call, gas_after_call) ->
          let {
            new_env =
              create_call_env caller_addr target_addr call_value call_data env
                sigma_transferred;
            new_state =
              init_call_state sigma_transferred gas_for_call caller_addr
                target_addr;
            a = create_call_frame sigma_mem env gas_after_call ret_offset
                  ret_size CallOp;
          } in Call new_env new_state a;
      }));
                         }));
      }));

bYTE_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
bYTE_op env sigma =
  consume_gas (Bitwise Byte) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        i : x : stk ->
          (if less_eq_int (Int_of_integer (32 :: Integer)) (the_int i)
            then Continue (stack_update (\ _ -> of_int zero_int : stk) sigmaa)
            else let {
                   bytes =
                     (word_rsplit ::
                       Word (Bit0 (Bit0 (Bit0
  (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
                         [Word (Bit0 (Bit0 (Bit0 Num1)))])
                       x;
                   y = (cast ::
                         Word (Bit0 (Bit0 (Bit0 Num1))) ->
                           Word (Bit0 (Bit0
(Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))))
                         (nth bytes (nat (the_int i)));
                 } in Continue (stack_update (\ _ -> y : stk) sigmaa));
      }));

xor_int :: Int -> Int -> Int;
xor_int (Int_of_integer k) (Int_of_integer l) = Int_of_integer (k .^. l);

xor_word :: forall a. (Len a) => Word a -> Word a -> Word a;
xor_word v w = Word (xor_int (the_int v) (the_int w));

xOR_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
xOR_op env sigma =
  consume_gas (Bitwise Xor) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue (stack_update (\ _ -> xor_word x y : stk) sigmaa);
      }));

sUB_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sUB_op env sigma =
  consume_gas (Arithmetic Sub) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue (stack_update (\ _ -> minus_word x y : stk) sigmaa);
      }));

sLT_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sLT_op env sigma =
  consume_gas (Comparison Slt) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue
            (stack_update
              (\ _ ->
                (if less_int (the_signed_int x) (the_signed_int y) then one_word
                  else zero_word) :
                  stk)
              sigmaa);
      }));

sHR_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sHR_op env sigma =
  consume_gas (Bitwise Shr) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        shift : value : stk ->
          let {
            shift_amount =
              min (the_nat shift) (nat_of_integer (256 :: Integer));
          } in (if less_eq_nat (nat_of_integer (256 :: Integer)) shift_amount
                 then Continue (stack_update (\ _ -> zero_word : stk) sigmaa)
                 else Continue
                        (stack_update
                          (\ _ -> drop_bit_word shift_amount value : stk)
                          sigmaa));
      }));

push_bit_word :: forall a. (Len a) => Nat -> Word a -> Word a;
push_bit_word n w =
  times_word w (power (of_int (Int_of_integer (2 :: Integer))) n);

sHL_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sHL_op env sigma =
  consume_gas (Bitwise Shl) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        shift : value : stk ->
          let {
            shift_amount =
              min (nat (the_int shift)) (nat_of_integer (256 :: Integer));
          } in (if less_eq_nat (nat_of_integer (256 :: Integer)) shift_amount
                 then Continue (stack_update (\ _ -> zero_word : stk) sigmaa)
                 else Continue
                        (stack_update
                          (\ _ -> push_bit_word shift_amount value : stk)
                          sigmaa));
      }));

sGT_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sGT_op env sigma =
  consume_gas (Comparison Sgt) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue
            (stack_update
              (\ _ ->
                (if less_int (the_signed_int y) (the_signed_int x) then one_word
                  else zero_word) :
                  stk)
              sigmaa);
      }));

signed_drop_bit :: forall a. (Len a) => Nat -> Word a -> Word a;
signed_drop_bit n w =
  Word (take_bit_int ((len_of :: Itself a -> Nat) Type)
         (drop_bit_int n (the_signed_int w)));

sAR_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
sAR_op env sigma =
  consume_gas (Bitwise Sar) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        shift : value : stk ->
          let {
            shift_amount =
              min (nat (the_int shift)) (nat_of_integer (255 :: Integer));
          } in Continue
                 (stack_update (\ _ -> signed_drop_bit shift_amount value : stk)
                   sigmaa);
      }));

pOP_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
pOP_op env sigma =
  consume_gas (StackOp Pop) env sigma
    (\ sigmaa -> (case stack sigmaa of {
                   [] -> CallExit (error_update (\ _ -> True) sigmaa);
                   _ : stk -> Continue (stack_update (\ _ -> stk) sigmaa);
                 }));

nOT_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
nOT_op env sigma =
  consume_gas (Bitwise Not) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : stk -> Continue (stack_update (\ _ -> not_word x : stk) sigmaa);
      }));

mUL_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
mUL_op env sigma =
  consume_gas (Arithmetic Mul) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue (stack_update (\ _ -> times_word x y : stk) sigmaa);
      }));

mOD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
mOD_op env sigma =
  consume_gas (Arithmetic Mod) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          (if equal_word y zero_word
            then Continue (stack_update (\ _ -> zero_word : stk) sigmaa)
            else Continue
                   (stack_update
                     (\ _ -> of_int (modulo_int (the_int x) (the_int y)) : stk)
                     sigmaa));
      }));

gAS_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
gAS_op env sigma =
  consume_gas (StackOp Gas) env sigma
    (\ sigmaa -> safe_stack_update (of_nat (gas sigmaa) : stack sigmaa) sigmaa);

mod_exp_aux ::
  forall a. (Euclidean_semiring_cancel a) => a -> a -> a -> Nat -> a;
mod_exp_aux m y x n =
  (if equal_nat n zero_nat then y
    else (if equal_nat n one_nat then modulo (times x y) m
           else (if dvd (nat_of_integer (2 :: Integer)) n
                  then mod_exp_aux m y (modulo (times x x) m)
                         (divide_nat n (nat_of_integer (2 :: Integer)))
                  else mod_exp_aux m (modulo (times x y) m)
                         (modulo (times x x) m)
                         (divide_nat n (nat_of_integer (2 :: Integer))))));

mod_exp :: forall a. (Euclidean_semiring_cancel a) => a -> Nat -> a -> a;
mod_exp b e m = modulo (mod_exp_aux m one b e) m;

eXP_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
eXP_op env sigma =
  consume_gas (Arithmetic Exp) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        a : e : stk ->
          let {
            result =
              (if equal_word e zero_word then one_int
                else (if equal_word a zero_word then zero_int
                       else mod_exp (the_int a) (nat (the_int e))
                              (power (Int_of_integer (2 :: Integer))
                                (nat_of_integer (256 :: Integer)))));
          } in Continue (stack_update (\ _ -> of_int result : stk) sigmaa);
      }));

dIV_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
dIV_op env sigma =
  consume_gas (Arithmetic Div) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          (if equal_word y zero_word
            then Continue (stack_update (\ _ -> zero_word : stk) sigmaa)
            else Continue
                   (stack_update
                     (\ _ -> of_int (divide_int (the_int x) (the_int y)) : stk)
                     sigmaa));
      }));

aND_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
aND_op env sigma =
  consume_gas (Bitwise And) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue (stack_update (\ _ -> and_word x y : stk) sigmaa);
      }));

aDD_op :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
aDD_op env sigma =
  consume_gas (Arithmetic Add) env sigma
    (\ sigmaa ->
      (case stack sigmaa of {
        [] -> CallExit (error_update (\ _ -> True) sigmaa);
        [_] -> CallExit (error_update (\ _ -> True) sigmaa);
        x : y : stk ->
          Continue (stack_update (\ _ -> plus_word x y : stk) sigmaa);
      }));

test_address_generator_all_opcodes :: [Opcode_entry_ext ()];
test_address_generator_all_opcodes =
  [Opcode_entry_ext zero_word (Arithmetic Stop) sTOP_op (),
    Opcode_entry_ext one_word (Arithmetic Add) aDD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (2 :: Integer))) (Arithmetic Mul)
      mUL_op (),
    Opcode_entry_ext (of_int (Int_of_integer (3 :: Integer))) (Arithmetic Sub)
      sUB_op (),
    Opcode_entry_ext (of_int (Int_of_integer (4 :: Integer))) (Arithmetic Div)
      dIV_op (),
    Opcode_entry_ext (of_int (Int_of_integer (5 :: Integer))) (Arithmetic Sdiv)
      sDIV_op (),
    Opcode_entry_ext (of_int (Int_of_integer (6 :: Integer))) (Arithmetic Mod)
      mOD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (7 :: Integer))) (Arithmetic Smod)
      sMOD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (8 :: Integer)))
      (Arithmetic Addmod) aDDMOD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (9 :: Integer)))
      (Arithmetic Mulmod) mULMOD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (10 :: Integer))) (Arithmetic Exp)
      eXP_op (),
    Opcode_entry_ext (of_int (Int_of_integer (11 :: Integer)))
      (Arithmetic Signextend) sIGNEXTEND_op (),
    Opcode_entry_ext (of_int (Int_of_integer (16 :: Integer))) (Comparison Lt)
      lT_op (),
    Opcode_entry_ext (of_int (Int_of_integer (17 :: Integer))) (Comparison Gt)
      gT_op (),
    Opcode_entry_ext (of_int (Int_of_integer (18 :: Integer))) (Comparison Slt)
      sLT_op (),
    Opcode_entry_ext (of_int (Int_of_integer (19 :: Integer))) (Comparison Sgt)
      sGT_op (),
    Opcode_entry_ext (of_int (Int_of_integer (20 :: Integer))) (Comparison Eqa)
      eQ_op (),
    Opcode_entry_ext (of_int (Int_of_integer (21 :: Integer)))
      (Comparison Iszero) iSZERO_op (),
    Opcode_entry_ext (of_int (Int_of_integer (22 :: Integer))) (Bitwise And)
      aND_op (),
    Opcode_entry_ext (of_int (Int_of_integer (23 :: Integer))) (Bitwise Or)
      oR_op (),
    Opcode_entry_ext (of_int (Int_of_integer (24 :: Integer))) (Bitwise Xor)
      xOR_op (),
    Opcode_entry_ext (of_int (Int_of_integer (25 :: Integer))) (Bitwise Not)
      nOT_op (),
    Opcode_entry_ext (of_int (Int_of_integer (26 :: Integer))) (Bitwise Byte)
      bYTE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (27 :: Integer))) (Bitwise Shl)
      sHL_op (),
    Opcode_entry_ext (of_int (Int_of_integer (28 :: Integer))) (Bitwise Shr)
      sHR_op (),
    Opcode_entry_ext (of_int (Int_of_integer (29 :: Integer))) (Bitwise Sar)
      sAR_op (),
    Opcode_entry_ext (of_int (Int_of_integer (32 :: Integer)))
      (Comparison Keccak256) test_KECCAK256_op (),
    Opcode_entry_ext (of_int (Int_of_integer (48 :: Integer))) (EnvInfo Address)
      aDDRESS_op (),
    Opcode_entry_ext (of_int (Int_of_integer (49 :: Integer))) (EnvInfo Balance)
      bALANCE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (50 :: Integer))) (EnvInfo Origin)
      oRIGIN_op (),
    Opcode_entry_ext (of_int (Int_of_integer (51 :: Integer))) (EnvInfo Caller)
      cALLER_op (),
    Opcode_entry_ext (of_int (Int_of_integer (52 :: Integer)))
      (EnvInfo Callvalue) cALLVALUE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (53 :: Integer)))
      (EnvInfo Calldataload) cALLDATALOAD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (54 :: Integer)))
      (EnvInfo Calldatasize) cALLDATASIZE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (55 :: Integer)))
      (EnvInfo Calldatacopy) cALLDATACOPY_op (),
    Opcode_entry_ext (of_int (Int_of_integer (56 :: Integer)))
      (EnvInfo Codesize) cODESIZE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (57 :: Integer)))
      (EnvInfo Codecopy) cODECOPY_op (),
    Opcode_entry_ext (of_int (Int_of_integer (58 :: Integer)))
      (EnvInfo Gasprice) gASPRICE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (59 :: Integer)))
      (EnvInfo Extcodesize) eXTCODESIZE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (60 :: Integer)))
      (EnvInfo Extcodecopy) eXTCODECOPY_op (),
    Opcode_entry_ext (of_int (Int_of_integer (61 :: Integer)))
      (EnvInfo Returndatasize) rETURNDATASIZE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (62 :: Integer)))
      (EnvInfo Returndatacopy) rETURNDATACOPY_op (),
    Opcode_entry_ext (of_int (Int_of_integer (63 :: Integer)))
      (EnvInfo Extcodehash) test_EXTCODEHASH_op (),
    Opcode_entry_ext (of_int (Int_of_integer (64 :: Integer)))
      (BlockInfo Blockhash) bLOCKHASH_op (),
    Opcode_entry_ext (of_int (Int_of_integer (65 :: Integer)))
      (BlockInfo Coinbase) cOINBASE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (66 :: Integer)))
      (BlockInfo Timestamp) tIMESTAMP_op (),
    Opcode_entry_ext (of_int (Int_of_integer (67 :: Integer)))
      (BlockInfo Number) nUMBER_op (),
    Opcode_entry_ext (of_int (Int_of_integer (68 :: Integer)))
      (BlockInfo Prevrandao) pREVRANDAO_op (),
    Opcode_entry_ext (of_int (Int_of_integer (69 :: Integer)))
      (BlockInfo Gaslimit) gASLIMIT_op (),
    Opcode_entry_ext (of_int (Int_of_integer (70 :: Integer)))
      (BlockInfo Chainid) cHAINID_op (),
    Opcode_entry_ext (of_int (Int_of_integer (71 :: Integer)))
      (BlockInfo Selfbalance) sELFBALANCE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (72 :: Integer)))
      (BlockInfo Basefee) bASEFEE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (73 :: Integer)))
      (BlockInfo Blobhash) bLOBHASH_op (),
    Opcode_entry_ext (of_int (Int_of_integer (74 :: Integer)))
      (BlockInfo Blobbasefee) bLOBBASEFEE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (80 :: Integer))) (StackOp Pop)
      pOP_op (),
    Opcode_entry_ext (of_int (Int_of_integer (81 :: Integer))) (StackOp Mload)
      mLOAD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (82 :: Integer))) (StackOp Mstore)
      mSTORE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (83 :: Integer))) (StackOp Mstore8)
      mSTORE8_op (),
    Opcode_entry_ext (of_int (Int_of_integer (84 :: Integer))) (StackOp Sload)
      sLOAD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (85 :: Integer))) (StackOp Sstore)
      sSTORE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (86 :: Integer)))
      (ControlFlow Jump) jUMP_op (),
    Opcode_entry_ext (of_int (Int_of_integer (87 :: Integer)))
      (ControlFlow Jumpi) jUMPI_op (),
    Opcode_entry_ext (of_int (Int_of_integer (88 :: Integer))) (StackOp Pc)
      pC_op (),
    Opcode_entry_ext (of_int (Int_of_integer (89 :: Integer))) (StackOp Msize)
      mSIZE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (90 :: Integer))) (StackOp Gas)
      gAS_op (),
    Opcode_entry_ext (of_int (Int_of_integer (91 :: Integer)))
      (ControlFlow Jumpdest) jUMPDEST_op (),
    Opcode_entry_ext (of_int (Int_of_integer (92 :: Integer))) (StackOp Tload)
      tLOAD_op (),
    Opcode_entry_ext (of_int (Int_of_integer (93 :: Integer))) (StackOp Tstore)
      tSTORE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (94 :: Integer))) (StackOp Mcopy)
      mCOPY_op (),
    Opcode_entry_ext (of_int (Int_of_integer (95 :: Integer))) (PushOp Push0)
      pUSH0_op (),
    Opcode_entry_ext (of_int (Int_of_integer (128 :: Integer))) (DupOp Dup1)
      dUP1_op (),
    Opcode_entry_ext (of_int (Int_of_integer (129 :: Integer))) (DupOp Dup2)
      dUP2_op (),
    Opcode_entry_ext (of_int (Int_of_integer (130 :: Integer))) (DupOp Dup3)
      dUP3_op (),
    Opcode_entry_ext (of_int (Int_of_integer (131 :: Integer))) (DupOp Dup4)
      dUP4_op (),
    Opcode_entry_ext (of_int (Int_of_integer (132 :: Integer))) (DupOp Dup5)
      dUP5_op (),
    Opcode_entry_ext (of_int (Int_of_integer (133 :: Integer))) (DupOp Dup6)
      dUP6_op (),
    Opcode_entry_ext (of_int (Int_of_integer (134 :: Integer))) (DupOp Dup7)
      dUP7_op (),
    Opcode_entry_ext (of_int (Int_of_integer (135 :: Integer))) (DupOp Dup8)
      dUP8_op (),
    Opcode_entry_ext (of_int (Int_of_integer (136 :: Integer))) (DupOp Dup9)
      dUP9_op (),
    Opcode_entry_ext (of_int (Int_of_integer (137 :: Integer))) (DupOp Dup10)
      dUP10_op (),
    Opcode_entry_ext (of_int (Int_of_integer (138 :: Integer))) (DupOp Dup11)
      dUP11_op (),
    Opcode_entry_ext (of_int (Int_of_integer (139 :: Integer))) (DupOp Dup12)
      dUP12_op (),
    Opcode_entry_ext (of_int (Int_of_integer (140 :: Integer))) (DupOp Dup13)
      dUP13_op (),
    Opcode_entry_ext (of_int (Int_of_integer (141 :: Integer))) (DupOp Dup14)
      dUP14_op (),
    Opcode_entry_ext (of_int (Int_of_integer (142 :: Integer))) (DupOp Dup15)
      dUP15_op (),
    Opcode_entry_ext (of_int (Int_of_integer (143 :: Integer))) (DupOp Dup16)
      dUP16_op (),
    Opcode_entry_ext (of_int (Int_of_integer (144 :: Integer))) (SwapOp Swap1)
      sWAP1_op (),
    Opcode_entry_ext (of_int (Int_of_integer (145 :: Integer))) (SwapOp Swap2)
      sWAP2_op (),
    Opcode_entry_ext (of_int (Int_of_integer (146 :: Integer))) (SwapOp Swap3)
      sWAP3_op (),
    Opcode_entry_ext (of_int (Int_of_integer (147 :: Integer))) (SwapOp Swap4)
      sWAP4_op (),
    Opcode_entry_ext (of_int (Int_of_integer (148 :: Integer))) (SwapOp Swap5)
      sWAP5_op (),
    Opcode_entry_ext (of_int (Int_of_integer (149 :: Integer))) (SwapOp Swap6)
      sWAP6_op (),
    Opcode_entry_ext (of_int (Int_of_integer (150 :: Integer))) (SwapOp Swap7)
      sWAP7_op (),
    Opcode_entry_ext (of_int (Int_of_integer (151 :: Integer))) (SwapOp Swap8)
      sWAP8_op (),
    Opcode_entry_ext (of_int (Int_of_integer (152 :: Integer))) (SwapOp Swap9)
      sWAP9_op (),
    Opcode_entry_ext (of_int (Int_of_integer (153 :: Integer))) (SwapOp Swap10)
      sWAP10_op (),
    Opcode_entry_ext (of_int (Int_of_integer (154 :: Integer))) (SwapOp Swap11)
      sWAP11_op (),
    Opcode_entry_ext (of_int (Int_of_integer (155 :: Integer))) (SwapOp Swap12)
      sWAP12_op (),
    Opcode_entry_ext (of_int (Int_of_integer (156 :: Integer))) (SwapOp Swap13)
      sWAP13_op (),
    Opcode_entry_ext (of_int (Int_of_integer (157 :: Integer))) (SwapOp Swap14)
      sWAP14_op (),
    Opcode_entry_ext (of_int (Int_of_integer (158 :: Integer))) (SwapOp Swap15)
      sWAP15_op (),
    Opcode_entry_ext (of_int (Int_of_integer (159 :: Integer))) (SwapOp Swap16)
      sWAP16_op (),
    Opcode_entry_ext (of_int (Int_of_integer (160 :: Integer))) (LogOp Log0)
      lOG0_op (),
    Opcode_entry_ext (of_int (Int_of_integer (161 :: Integer))) (LogOp Log1)
      lOG1_op (),
    Opcode_entry_ext (of_int (Int_of_integer (162 :: Integer))) (LogOp Log2)
      lOG2_op (),
    Opcode_entry_ext (of_int (Int_of_integer (163 :: Integer))) (LogOp Log3)
      lOG3_op (),
    Opcode_entry_ext (of_int (Int_of_integer (164 :: Integer))) (LogOp Log4)
      lOG4_op (),
    Opcode_entry_ext (of_int (Int_of_integer (240 :: Integer)))
      (SystemOp Create) test_CREATE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (241 :: Integer))) (SystemOp Calla)
      cALL_op (),
    Opcode_entry_ext (of_int (Int_of_integer (242 :: Integer)))
      (SystemOp Callcode) cALLCODE_op (),
    Opcode_entry_ext (of_int (Int_of_integer (243 :: Integer)))
      (SystemOp Return) rETURN_op (),
    Opcode_entry_ext (of_int (Int_of_integer (244 :: Integer)))
      (SystemOp Delegatecall) dELEGATECALL_op (),
    Opcode_entry_ext (of_int (Int_of_integer (245 :: Integer)))
      (SystemOp Create2) test_CREATE2_op (),
    Opcode_entry_ext (of_int (Int_of_integer (250 :: Integer)))
      (SystemOp Staticcall) sTATICCALL_op (),
    Opcode_entry_ext (of_int (Int_of_integer (253 :: Integer)))
      (SystemOp Revert) rEVERT_op (),
    Opcode_entry_ext (of_int (Int_of_integer (254 :: Integer)))
      (SystemOp Invalid) iNVALID_op (),
    Opcode_entry_ext (of_int (Int_of_integer (255 :: Integer)))
      (SystemOp Selfdestruct) sELFDESTRUCT_op ()];

hex :: forall a. Opcode_entry_ext a -> Word (Bit0 (Bit0 (Bit0 Num1)));
hex (Opcode_entry_ext hex op fn more) = hex;

test_address_generator_byte_to_opcode ::
  Word (Bit0 (Bit0 (Bit0 Num1))) -> Maybe (Opcode_entry_ext ());
test_address_generator_byte_to_opcode code =
  find (\ entry -> equal_word (hex entry) code)
    test_address_generator_all_opcodes;

extract_push_bytes ::
  [Word (Bit0 (Bit0 (Bit0 Num1)))] ->
    Nat -> Nat -> Maybe [Word (Bit0 (Bit0 (Bit0 Num1)))];
extract_push_bytes code pos n = let {
                                  available = drop pos code;
                                  taken = take n available;
                                  needed = minus_nat n (size_list taken);
                                  padding = replicate needed zero_word;
                                } in Just (taken ++ padding);

op :: forall a. Opcode_entry_ext a -> Mnemonic;
op (Opcode_entry_ext hex op fn more) = op;

force_range :: Nat -> Nat;
force_range n =
  (if less_nat n one_nat then one_nat
    else (if less_nat (nat_of_integer (32 :: Integer)) n
           then nat_of_integer (32 :: Integer) else n));

mk_push_size :: Nat -> Push_size;
mk_push_size xa = Push_size (force_range xa);

test_evm_get_current_instruction ::
  Evm_env_ext () -> Evm_state_ext () -> Maybe Mnemonic;
test_evm_get_current_instruction env sigma =
  let {
    current_code = get_current_code env sigma;
    pca = pc sigma;
  } in (if less_nat pca (length current_code)
         then let {
                b = sub current_code pca;
              } in (if less_eq_word (of_int (Int_of_integer (96 :: Integer)))
                         b &&
                         less_eq_word b
                           (of_int (Int_of_integer (127 :: Integer)))
                     then let {
                            n = the_nat
                                  (minus_word b
                                    (of_int (Int_of_integer (95 :: Integer))));
                          } in (case extract_push_bytes (list_of current_code)
                                       (plus_nat pca one_nat) n
                                 of {
                                 Nothing -> Nothing;
                                 Just val_bytes ->
                                   let {
                                     val = word_rcat val_bytes;
                                   } in Just
  (PushOp (Push (mk_push_size n) val));
                               })
                     else (case test_address_generator_byte_to_opcode b of {
                            Nothing -> Nothing;
                            Just entry -> Just (op entry);
                          }))
         else Nothing);

instruction_byte_size :: Word (Bit0 (Bit0 (Bit0 Num1))) -> Nat;
instruction_byte_size b =
  (if less_eq_word (of_int (Int_of_integer (96 :: Integer))) b &&
        less_eq_word b (of_int (Int_of_integer (127 :: Integer)))
    then plus_nat
           (the_nat (minus_word b (of_int (Int_of_integer (95 :: Integer)))))
           one_nat
    else one_nat);

opcode_modifies_pc :: Mnemonic -> Bool;
opcode_modifies_pc (ControlFlow Jump) = True;
opcode_modifies_pc (ControlFlow Jumpi) = True;
opcode_modifies_pc (Arithmetic v) = False;
opcode_modifies_pc (Comparison v) = False;
opcode_modifies_pc (Bitwise v) = False;
opcode_modifies_pc (EnvInfo v) = False;
opcode_modifies_pc (BlockInfo v) = False;
opcode_modifies_pc (StackOp v) = False;
opcode_modifies_pc (PushOp v) = False;
opcode_modifies_pc (DupOp v) = False;
opcode_modifies_pc (SwapOp v) = False;
opcode_modifies_pc (LogOp v) = False;
opcode_modifies_pc (SystemOp v) = False;
opcode_modifies_pc (ControlFlow Jumpdest) = False;

equal_comparison_op :: Comparison_op -> Comparison_op -> Bool;
equal_comparison_op Iszero Keccak256 = False;
equal_comparison_op Keccak256 Iszero = False;
equal_comparison_op Eqa Keccak256 = False;
equal_comparison_op Keccak256 Eqa = False;
equal_comparison_op Eqa Iszero = False;
equal_comparison_op Iszero Eqa = False;
equal_comparison_op Sgt Keccak256 = False;
equal_comparison_op Keccak256 Sgt = False;
equal_comparison_op Sgt Iszero = False;
equal_comparison_op Iszero Sgt = False;
equal_comparison_op Sgt Eqa = False;
equal_comparison_op Eqa Sgt = False;
equal_comparison_op Slt Keccak256 = False;
equal_comparison_op Keccak256 Slt = False;
equal_comparison_op Slt Iszero = False;
equal_comparison_op Iszero Slt = False;
equal_comparison_op Slt Eqa = False;
equal_comparison_op Eqa Slt = False;
equal_comparison_op Slt Sgt = False;
equal_comparison_op Sgt Slt = False;
equal_comparison_op Gt Keccak256 = False;
equal_comparison_op Keccak256 Gt = False;
equal_comparison_op Gt Iszero = False;
equal_comparison_op Iszero Gt = False;
equal_comparison_op Gt Eqa = False;
equal_comparison_op Eqa Gt = False;
equal_comparison_op Gt Sgt = False;
equal_comparison_op Sgt Gt = False;
equal_comparison_op Gt Slt = False;
equal_comparison_op Slt Gt = False;
equal_comparison_op Lt Keccak256 = False;
equal_comparison_op Keccak256 Lt = False;
equal_comparison_op Lt Iszero = False;
equal_comparison_op Iszero Lt = False;
equal_comparison_op Lt Eqa = False;
equal_comparison_op Eqa Lt = False;
equal_comparison_op Lt Sgt = False;
equal_comparison_op Sgt Lt = False;
equal_comparison_op Lt Slt = False;
equal_comparison_op Slt Lt = False;
equal_comparison_op Lt Gt = False;
equal_comparison_op Gt Lt = False;
equal_comparison_op Keccak256 Keccak256 = True;
equal_comparison_op Iszero Iszero = True;
equal_comparison_op Eqa Eqa = True;
equal_comparison_op Sgt Sgt = True;
equal_comparison_op Slt Slt = True;
equal_comparison_op Gt Gt = True;
equal_comparison_op Lt Lt = True;

equal_env_info_op :: Env_info_op -> Env_info_op -> Bool;
equal_env_info_op Returndatacopy Extcodehash = False;
equal_env_info_op Extcodehash Returndatacopy = False;
equal_env_info_op Returndatasize Extcodehash = False;
equal_env_info_op Extcodehash Returndatasize = False;
equal_env_info_op Returndatasize Returndatacopy = False;
equal_env_info_op Returndatacopy Returndatasize = False;
equal_env_info_op Extcodecopy Extcodehash = False;
equal_env_info_op Extcodehash Extcodecopy = False;
equal_env_info_op Extcodecopy Returndatacopy = False;
equal_env_info_op Returndatacopy Extcodecopy = False;
equal_env_info_op Extcodecopy Returndatasize = False;
equal_env_info_op Returndatasize Extcodecopy = False;
equal_env_info_op Extcodesize Extcodehash = False;
equal_env_info_op Extcodehash Extcodesize = False;
equal_env_info_op Extcodesize Returndatacopy = False;
equal_env_info_op Returndatacopy Extcodesize = False;
equal_env_info_op Extcodesize Returndatasize = False;
equal_env_info_op Returndatasize Extcodesize = False;
equal_env_info_op Extcodesize Extcodecopy = False;
equal_env_info_op Extcodecopy Extcodesize = False;
equal_env_info_op Gasprice Extcodehash = False;
equal_env_info_op Extcodehash Gasprice = False;
equal_env_info_op Gasprice Returndatacopy = False;
equal_env_info_op Returndatacopy Gasprice = False;
equal_env_info_op Gasprice Returndatasize = False;
equal_env_info_op Returndatasize Gasprice = False;
equal_env_info_op Gasprice Extcodecopy = False;
equal_env_info_op Extcodecopy Gasprice = False;
equal_env_info_op Gasprice Extcodesize = False;
equal_env_info_op Extcodesize Gasprice = False;
equal_env_info_op Codecopy Extcodehash = False;
equal_env_info_op Extcodehash Codecopy = False;
equal_env_info_op Codecopy Returndatacopy = False;
equal_env_info_op Returndatacopy Codecopy = False;
equal_env_info_op Codecopy Returndatasize = False;
equal_env_info_op Returndatasize Codecopy = False;
equal_env_info_op Codecopy Extcodecopy = False;
equal_env_info_op Extcodecopy Codecopy = False;
equal_env_info_op Codecopy Extcodesize = False;
equal_env_info_op Extcodesize Codecopy = False;
equal_env_info_op Codecopy Gasprice = False;
equal_env_info_op Gasprice Codecopy = False;
equal_env_info_op Codesize Extcodehash = False;
equal_env_info_op Extcodehash Codesize = False;
equal_env_info_op Codesize Returndatacopy = False;
equal_env_info_op Returndatacopy Codesize = False;
equal_env_info_op Codesize Returndatasize = False;
equal_env_info_op Returndatasize Codesize = False;
equal_env_info_op Codesize Extcodecopy = False;
equal_env_info_op Extcodecopy Codesize = False;
equal_env_info_op Codesize Extcodesize = False;
equal_env_info_op Extcodesize Codesize = False;
equal_env_info_op Codesize Gasprice = False;
equal_env_info_op Gasprice Codesize = False;
equal_env_info_op Codesize Codecopy = False;
equal_env_info_op Codecopy Codesize = False;
equal_env_info_op Calldatacopy Extcodehash = False;
equal_env_info_op Extcodehash Calldatacopy = False;
equal_env_info_op Calldatacopy Returndatacopy = False;
equal_env_info_op Returndatacopy Calldatacopy = False;
equal_env_info_op Calldatacopy Returndatasize = False;
equal_env_info_op Returndatasize Calldatacopy = False;
equal_env_info_op Calldatacopy Extcodecopy = False;
equal_env_info_op Extcodecopy Calldatacopy = False;
equal_env_info_op Calldatacopy Extcodesize = False;
equal_env_info_op Extcodesize Calldatacopy = False;
equal_env_info_op Calldatacopy Gasprice = False;
equal_env_info_op Gasprice Calldatacopy = False;
equal_env_info_op Calldatacopy Codecopy = False;
equal_env_info_op Codecopy Calldatacopy = False;
equal_env_info_op Calldatacopy Codesize = False;
equal_env_info_op Codesize Calldatacopy = False;
equal_env_info_op Calldatasize Extcodehash = False;
equal_env_info_op Extcodehash Calldatasize = False;
equal_env_info_op Calldatasize Returndatacopy = False;
equal_env_info_op Returndatacopy Calldatasize = False;
equal_env_info_op Calldatasize Returndatasize = False;
equal_env_info_op Returndatasize Calldatasize = False;
equal_env_info_op Calldatasize Extcodecopy = False;
equal_env_info_op Extcodecopy Calldatasize = False;
equal_env_info_op Calldatasize Extcodesize = False;
equal_env_info_op Extcodesize Calldatasize = False;
equal_env_info_op Calldatasize Gasprice = False;
equal_env_info_op Gasprice Calldatasize = False;
equal_env_info_op Calldatasize Codecopy = False;
equal_env_info_op Codecopy Calldatasize = False;
equal_env_info_op Calldatasize Codesize = False;
equal_env_info_op Codesize Calldatasize = False;
equal_env_info_op Calldatasize Calldatacopy = False;
equal_env_info_op Calldatacopy Calldatasize = False;
equal_env_info_op Calldataload Extcodehash = False;
equal_env_info_op Extcodehash Calldataload = False;
equal_env_info_op Calldataload Returndatacopy = False;
equal_env_info_op Returndatacopy Calldataload = False;
equal_env_info_op Calldataload Returndatasize = False;
equal_env_info_op Returndatasize Calldataload = False;
equal_env_info_op Calldataload Extcodecopy = False;
equal_env_info_op Extcodecopy Calldataload = False;
equal_env_info_op Calldataload Extcodesize = False;
equal_env_info_op Extcodesize Calldataload = False;
equal_env_info_op Calldataload Gasprice = False;
equal_env_info_op Gasprice Calldataload = False;
equal_env_info_op Calldataload Codecopy = False;
equal_env_info_op Codecopy Calldataload = False;
equal_env_info_op Calldataload Codesize = False;
equal_env_info_op Codesize Calldataload = False;
equal_env_info_op Calldataload Calldatacopy = False;
equal_env_info_op Calldatacopy Calldataload = False;
equal_env_info_op Calldataload Calldatasize = False;
equal_env_info_op Calldatasize Calldataload = False;
equal_env_info_op Callvalue Extcodehash = False;
equal_env_info_op Extcodehash Callvalue = False;
equal_env_info_op Callvalue Returndatacopy = False;
equal_env_info_op Returndatacopy Callvalue = False;
equal_env_info_op Callvalue Returndatasize = False;
equal_env_info_op Returndatasize Callvalue = False;
equal_env_info_op Callvalue Extcodecopy = False;
equal_env_info_op Extcodecopy Callvalue = False;
equal_env_info_op Callvalue Extcodesize = False;
equal_env_info_op Extcodesize Callvalue = False;
equal_env_info_op Callvalue Gasprice = False;
equal_env_info_op Gasprice Callvalue = False;
equal_env_info_op Callvalue Codecopy = False;
equal_env_info_op Codecopy Callvalue = False;
equal_env_info_op Callvalue Codesize = False;
equal_env_info_op Codesize Callvalue = False;
equal_env_info_op Callvalue Calldatacopy = False;
equal_env_info_op Calldatacopy Callvalue = False;
equal_env_info_op Callvalue Calldatasize = False;
equal_env_info_op Calldatasize Callvalue = False;
equal_env_info_op Callvalue Calldataload = False;
equal_env_info_op Calldataload Callvalue = False;
equal_env_info_op Caller Extcodehash = False;
equal_env_info_op Extcodehash Caller = False;
equal_env_info_op Caller Returndatacopy = False;
equal_env_info_op Returndatacopy Caller = False;
equal_env_info_op Caller Returndatasize = False;
equal_env_info_op Returndatasize Caller = False;
equal_env_info_op Caller Extcodecopy = False;
equal_env_info_op Extcodecopy Caller = False;
equal_env_info_op Caller Extcodesize = False;
equal_env_info_op Extcodesize Caller = False;
equal_env_info_op Caller Gasprice = False;
equal_env_info_op Gasprice Caller = False;
equal_env_info_op Caller Codecopy = False;
equal_env_info_op Codecopy Caller = False;
equal_env_info_op Caller Codesize = False;
equal_env_info_op Codesize Caller = False;
equal_env_info_op Caller Calldatacopy = False;
equal_env_info_op Calldatacopy Caller = False;
equal_env_info_op Caller Calldatasize = False;
equal_env_info_op Calldatasize Caller = False;
equal_env_info_op Caller Calldataload = False;
equal_env_info_op Calldataload Caller = False;
equal_env_info_op Caller Callvalue = False;
equal_env_info_op Callvalue Caller = False;
equal_env_info_op Origin Extcodehash = False;
equal_env_info_op Extcodehash Origin = False;
equal_env_info_op Origin Returndatacopy = False;
equal_env_info_op Returndatacopy Origin = False;
equal_env_info_op Origin Returndatasize = False;
equal_env_info_op Returndatasize Origin = False;
equal_env_info_op Origin Extcodecopy = False;
equal_env_info_op Extcodecopy Origin = False;
equal_env_info_op Origin Extcodesize = False;
equal_env_info_op Extcodesize Origin = False;
equal_env_info_op Origin Gasprice = False;
equal_env_info_op Gasprice Origin = False;
equal_env_info_op Origin Codecopy = False;
equal_env_info_op Codecopy Origin = False;
equal_env_info_op Origin Codesize = False;
equal_env_info_op Codesize Origin = False;
equal_env_info_op Origin Calldatacopy = False;
equal_env_info_op Calldatacopy Origin = False;
equal_env_info_op Origin Calldatasize = False;
equal_env_info_op Calldatasize Origin = False;
equal_env_info_op Origin Calldataload = False;
equal_env_info_op Calldataload Origin = False;
equal_env_info_op Origin Callvalue = False;
equal_env_info_op Callvalue Origin = False;
equal_env_info_op Origin Caller = False;
equal_env_info_op Caller Origin = False;
equal_env_info_op Balance Extcodehash = False;
equal_env_info_op Extcodehash Balance = False;
equal_env_info_op Balance Returndatacopy = False;
equal_env_info_op Returndatacopy Balance = False;
equal_env_info_op Balance Returndatasize = False;
equal_env_info_op Returndatasize Balance = False;
equal_env_info_op Balance Extcodecopy = False;
equal_env_info_op Extcodecopy Balance = False;
equal_env_info_op Balance Extcodesize = False;
equal_env_info_op Extcodesize Balance = False;
equal_env_info_op Balance Gasprice = False;
equal_env_info_op Gasprice Balance = False;
equal_env_info_op Balance Codecopy = False;
equal_env_info_op Codecopy Balance = False;
equal_env_info_op Balance Codesize = False;
equal_env_info_op Codesize Balance = False;
equal_env_info_op Balance Calldatacopy = False;
equal_env_info_op Calldatacopy Balance = False;
equal_env_info_op Balance Calldatasize = False;
equal_env_info_op Calldatasize Balance = False;
equal_env_info_op Balance Calldataload = False;
equal_env_info_op Calldataload Balance = False;
equal_env_info_op Balance Callvalue = False;
equal_env_info_op Callvalue Balance = False;
equal_env_info_op Balance Caller = False;
equal_env_info_op Caller Balance = False;
equal_env_info_op Balance Origin = False;
equal_env_info_op Origin Balance = False;
equal_env_info_op Address Extcodehash = False;
equal_env_info_op Extcodehash Address = False;
equal_env_info_op Address Returndatacopy = False;
equal_env_info_op Returndatacopy Address = False;
equal_env_info_op Address Returndatasize = False;
equal_env_info_op Returndatasize Address = False;
equal_env_info_op Address Extcodecopy = False;
equal_env_info_op Extcodecopy Address = False;
equal_env_info_op Address Extcodesize = False;
equal_env_info_op Extcodesize Address = False;
equal_env_info_op Address Gasprice = False;
equal_env_info_op Gasprice Address = False;
equal_env_info_op Address Codecopy = False;
equal_env_info_op Codecopy Address = False;
equal_env_info_op Address Codesize = False;
equal_env_info_op Codesize Address = False;
equal_env_info_op Address Calldatacopy = False;
equal_env_info_op Calldatacopy Address = False;
equal_env_info_op Address Calldatasize = False;
equal_env_info_op Calldatasize Address = False;
equal_env_info_op Address Calldataload = False;
equal_env_info_op Calldataload Address = False;
equal_env_info_op Address Callvalue = False;
equal_env_info_op Callvalue Address = False;
equal_env_info_op Address Caller = False;
equal_env_info_op Caller Address = False;
equal_env_info_op Address Origin = False;
equal_env_info_op Origin Address = False;
equal_env_info_op Address Balance = False;
equal_env_info_op Balance Address = False;
equal_env_info_op Extcodehash Extcodehash = True;
equal_env_info_op Returndatacopy Returndatacopy = True;
equal_env_info_op Returndatasize Returndatasize = True;
equal_env_info_op Extcodecopy Extcodecopy = True;
equal_env_info_op Extcodesize Extcodesize = True;
equal_env_info_op Gasprice Gasprice = True;
equal_env_info_op Codecopy Codecopy = True;
equal_env_info_op Codesize Codesize = True;
equal_env_info_op Calldatacopy Calldatacopy = True;
equal_env_info_op Calldatasize Calldatasize = True;
equal_env_info_op Calldataload Calldataload = True;
equal_env_info_op Callvalue Callvalue = True;
equal_env_info_op Caller Caller = True;
equal_env_info_op Origin Origin = True;
equal_env_info_op Balance Balance = True;
equal_env_info_op Address Address = True;

equal_control_op :: Control_op -> Control_op -> Bool;
equal_control_op Jumpi Jumpdest = False;
equal_control_op Jumpdest Jumpi = False;
equal_control_op Jump Jumpdest = False;
equal_control_op Jumpdest Jump = False;
equal_control_op Jump Jumpi = False;
equal_control_op Jumpi Jump = False;
equal_control_op Jumpdest Jumpdest = True;
equal_control_op Jumpi Jumpi = True;
equal_control_op Jump Jump = True;

equal_bitwise_op :: Bitwise_op -> Bitwise_op -> Bool;
equal_bitwise_op Shr Sar = False;
equal_bitwise_op Sar Shr = False;
equal_bitwise_op Shl Sar = False;
equal_bitwise_op Sar Shl = False;
equal_bitwise_op Shl Shr = False;
equal_bitwise_op Shr Shl = False;
equal_bitwise_op Byte Sar = False;
equal_bitwise_op Sar Byte = False;
equal_bitwise_op Byte Shr = False;
equal_bitwise_op Shr Byte = False;
equal_bitwise_op Byte Shl = False;
equal_bitwise_op Shl Byte = False;
equal_bitwise_op Not Sar = False;
equal_bitwise_op Sar Not = False;
equal_bitwise_op Not Shr = False;
equal_bitwise_op Shr Not = False;
equal_bitwise_op Not Shl = False;
equal_bitwise_op Shl Not = False;
equal_bitwise_op Not Byte = False;
equal_bitwise_op Byte Not = False;
equal_bitwise_op Xor Sar = False;
equal_bitwise_op Sar Xor = False;
equal_bitwise_op Xor Shr = False;
equal_bitwise_op Shr Xor = False;
equal_bitwise_op Xor Shl = False;
equal_bitwise_op Shl Xor = False;
equal_bitwise_op Xor Byte = False;
equal_bitwise_op Byte Xor = False;
equal_bitwise_op Xor Not = False;
equal_bitwise_op Not Xor = False;
equal_bitwise_op Or Sar = False;
equal_bitwise_op Sar Or = False;
equal_bitwise_op Or Shr = False;
equal_bitwise_op Shr Or = False;
equal_bitwise_op Or Shl = False;
equal_bitwise_op Shl Or = False;
equal_bitwise_op Or Byte = False;
equal_bitwise_op Byte Or = False;
equal_bitwise_op Or Not = False;
equal_bitwise_op Not Or = False;
equal_bitwise_op Or Xor = False;
equal_bitwise_op Xor Or = False;
equal_bitwise_op And Sar = False;
equal_bitwise_op Sar And = False;
equal_bitwise_op And Shr = False;
equal_bitwise_op Shr And = False;
equal_bitwise_op And Shl = False;
equal_bitwise_op Shl And = False;
equal_bitwise_op And Byte = False;
equal_bitwise_op Byte And = False;
equal_bitwise_op And Not = False;
equal_bitwise_op Not And = False;
equal_bitwise_op And Xor = False;
equal_bitwise_op Xor And = False;
equal_bitwise_op And Or = False;
equal_bitwise_op Or And = False;
equal_bitwise_op Sar Sar = True;
equal_bitwise_op Shr Shr = True;
equal_bitwise_op Shl Shl = True;
equal_bitwise_op Byte Byte = True;
equal_bitwise_op Not Not = True;
equal_bitwise_op Xor Xor = True;
equal_bitwise_op Or Or = True;
equal_bitwise_op And And = True;

equal_system_op :: System_op -> System_op -> Bool;
equal_system_op Invalid Selfdestruct = False;
equal_system_op Selfdestruct Invalid = False;
equal_system_op Revert Selfdestruct = False;
equal_system_op Selfdestruct Revert = False;
equal_system_op Revert Invalid = False;
equal_system_op Invalid Revert = False;
equal_system_op Staticcall Selfdestruct = False;
equal_system_op Selfdestruct Staticcall = False;
equal_system_op Staticcall Invalid = False;
equal_system_op Invalid Staticcall = False;
equal_system_op Staticcall Revert = False;
equal_system_op Revert Staticcall = False;
equal_system_op Delegatecall Selfdestruct = False;
equal_system_op Selfdestruct Delegatecall = False;
equal_system_op Delegatecall Invalid = False;
equal_system_op Invalid Delegatecall = False;
equal_system_op Delegatecall Revert = False;
equal_system_op Revert Delegatecall = False;
equal_system_op Delegatecall Staticcall = False;
equal_system_op Staticcall Delegatecall = False;
equal_system_op Return Selfdestruct = False;
equal_system_op Selfdestruct Return = False;
equal_system_op Return Invalid = False;
equal_system_op Invalid Return = False;
equal_system_op Return Revert = False;
equal_system_op Revert Return = False;
equal_system_op Return Staticcall = False;
equal_system_op Staticcall Return = False;
equal_system_op Return Delegatecall = False;
equal_system_op Delegatecall Return = False;
equal_system_op Callcode Selfdestruct = False;
equal_system_op Selfdestruct Callcode = False;
equal_system_op Callcode Invalid = False;
equal_system_op Invalid Callcode = False;
equal_system_op Callcode Revert = False;
equal_system_op Revert Callcode = False;
equal_system_op Callcode Staticcall = False;
equal_system_op Staticcall Callcode = False;
equal_system_op Callcode Delegatecall = False;
equal_system_op Delegatecall Callcode = False;
equal_system_op Callcode Return = False;
equal_system_op Return Callcode = False;
equal_system_op Calla Selfdestruct = False;
equal_system_op Selfdestruct Calla = False;
equal_system_op Calla Invalid = False;
equal_system_op Invalid Calla = False;
equal_system_op Calla Revert = False;
equal_system_op Revert Calla = False;
equal_system_op Calla Staticcall = False;
equal_system_op Staticcall Calla = False;
equal_system_op Calla Delegatecall = False;
equal_system_op Delegatecall Calla = False;
equal_system_op Calla Return = False;
equal_system_op Return Calla = False;
equal_system_op Calla Callcode = False;
equal_system_op Callcode Calla = False;
equal_system_op Create2 Selfdestruct = False;
equal_system_op Selfdestruct Create2 = False;
equal_system_op Create2 Invalid = False;
equal_system_op Invalid Create2 = False;
equal_system_op Create2 Revert = False;
equal_system_op Revert Create2 = False;
equal_system_op Create2 Staticcall = False;
equal_system_op Staticcall Create2 = False;
equal_system_op Create2 Delegatecall = False;
equal_system_op Delegatecall Create2 = False;
equal_system_op Create2 Return = False;
equal_system_op Return Create2 = False;
equal_system_op Create2 Callcode = False;
equal_system_op Callcode Create2 = False;
equal_system_op Create2 Calla = False;
equal_system_op Calla Create2 = False;
equal_system_op Create Selfdestruct = False;
equal_system_op Selfdestruct Create = False;
equal_system_op Create Invalid = False;
equal_system_op Invalid Create = False;
equal_system_op Create Revert = False;
equal_system_op Revert Create = False;
equal_system_op Create Staticcall = False;
equal_system_op Staticcall Create = False;
equal_system_op Create Delegatecall = False;
equal_system_op Delegatecall Create = False;
equal_system_op Create Return = False;
equal_system_op Return Create = False;
equal_system_op Create Callcode = False;
equal_system_op Callcode Create = False;
equal_system_op Create Calla = False;
equal_system_op Calla Create = False;
equal_system_op Create Create2 = False;
equal_system_op Create2 Create = False;
equal_system_op Selfdestruct Selfdestruct = True;
equal_system_op Invalid Invalid = True;
equal_system_op Revert Revert = True;
equal_system_op Staticcall Staticcall = True;
equal_system_op Delegatecall Delegatecall = True;
equal_system_op Return Return = True;
equal_system_op Callcode Callcode = True;
equal_system_op Calla Calla = True;
equal_system_op Create2 Create2 = True;
equal_system_op Create Create = True;

equal_stack_op :: Stack_op -> Stack_op -> Bool;
equal_stack_op Tload Tstore = False;
equal_stack_op Tstore Tload = False;
equal_stack_op Gas Tstore = False;
equal_stack_op Tstore Gas = False;
equal_stack_op Gas Tload = False;
equal_stack_op Tload Gas = False;
equal_stack_op Pc Tstore = False;
equal_stack_op Tstore Pc = False;
equal_stack_op Pc Tload = False;
equal_stack_op Tload Pc = False;
equal_stack_op Pc Gas = False;
equal_stack_op Gas Pc = False;
equal_stack_op Sstore Tstore = False;
equal_stack_op Tstore Sstore = False;
equal_stack_op Sstore Tload = False;
equal_stack_op Tload Sstore = False;
equal_stack_op Sstore Gas = False;
equal_stack_op Gas Sstore = False;
equal_stack_op Sstore Pc = False;
equal_stack_op Pc Sstore = False;
equal_stack_op Sload Tstore = False;
equal_stack_op Tstore Sload = False;
equal_stack_op Sload Tload = False;
equal_stack_op Tload Sload = False;
equal_stack_op Sload Gas = False;
equal_stack_op Gas Sload = False;
equal_stack_op Sload Pc = False;
equal_stack_op Pc Sload = False;
equal_stack_op Sload Sstore = False;
equal_stack_op Sstore Sload = False;
equal_stack_op Mcopy Tstore = False;
equal_stack_op Tstore Mcopy = False;
equal_stack_op Mcopy Tload = False;
equal_stack_op Tload Mcopy = False;
equal_stack_op Mcopy Gas = False;
equal_stack_op Gas Mcopy = False;
equal_stack_op Mcopy Pc = False;
equal_stack_op Pc Mcopy = False;
equal_stack_op Mcopy Sstore = False;
equal_stack_op Sstore Mcopy = False;
equal_stack_op Mcopy Sload = False;
equal_stack_op Sload Mcopy = False;
equal_stack_op Msize Tstore = False;
equal_stack_op Tstore Msize = False;
equal_stack_op Msize Tload = False;
equal_stack_op Tload Msize = False;
equal_stack_op Msize Gas = False;
equal_stack_op Gas Msize = False;
equal_stack_op Msize Pc = False;
equal_stack_op Pc Msize = False;
equal_stack_op Msize Sstore = False;
equal_stack_op Sstore Msize = False;
equal_stack_op Msize Sload = False;
equal_stack_op Sload Msize = False;
equal_stack_op Msize Mcopy = False;
equal_stack_op Mcopy Msize = False;
equal_stack_op Mstore8 Tstore = False;
equal_stack_op Tstore Mstore8 = False;
equal_stack_op Mstore8 Tload = False;
equal_stack_op Tload Mstore8 = False;
equal_stack_op Mstore8 Gas = False;
equal_stack_op Gas Mstore8 = False;
equal_stack_op Mstore8 Pc = False;
equal_stack_op Pc Mstore8 = False;
equal_stack_op Mstore8 Sstore = False;
equal_stack_op Sstore Mstore8 = False;
equal_stack_op Mstore8 Sload = False;
equal_stack_op Sload Mstore8 = False;
equal_stack_op Mstore8 Mcopy = False;
equal_stack_op Mcopy Mstore8 = False;
equal_stack_op Mstore8 Msize = False;
equal_stack_op Msize Mstore8 = False;
equal_stack_op Mstore Tstore = False;
equal_stack_op Tstore Mstore = False;
equal_stack_op Mstore Tload = False;
equal_stack_op Tload Mstore = False;
equal_stack_op Mstore Gas = False;
equal_stack_op Gas Mstore = False;
equal_stack_op Mstore Pc = False;
equal_stack_op Pc Mstore = False;
equal_stack_op Mstore Sstore = False;
equal_stack_op Sstore Mstore = False;
equal_stack_op Mstore Sload = False;
equal_stack_op Sload Mstore = False;
equal_stack_op Mstore Mcopy = False;
equal_stack_op Mcopy Mstore = False;
equal_stack_op Mstore Msize = False;
equal_stack_op Msize Mstore = False;
equal_stack_op Mstore Mstore8 = False;
equal_stack_op Mstore8 Mstore = False;
equal_stack_op Mload Tstore = False;
equal_stack_op Tstore Mload = False;
equal_stack_op Mload Tload = False;
equal_stack_op Tload Mload = False;
equal_stack_op Mload Gas = False;
equal_stack_op Gas Mload = False;
equal_stack_op Mload Pc = False;
equal_stack_op Pc Mload = False;
equal_stack_op Mload Sstore = False;
equal_stack_op Sstore Mload = False;
equal_stack_op Mload Sload = False;
equal_stack_op Sload Mload = False;
equal_stack_op Mload Mcopy = False;
equal_stack_op Mcopy Mload = False;
equal_stack_op Mload Msize = False;
equal_stack_op Msize Mload = False;
equal_stack_op Mload Mstore8 = False;
equal_stack_op Mstore8 Mload = False;
equal_stack_op Mload Mstore = False;
equal_stack_op Mstore Mload = False;
equal_stack_op Pop Tstore = False;
equal_stack_op Tstore Pop = False;
equal_stack_op Pop Tload = False;
equal_stack_op Tload Pop = False;
equal_stack_op Pop Gas = False;
equal_stack_op Gas Pop = False;
equal_stack_op Pop Pc = False;
equal_stack_op Pc Pop = False;
equal_stack_op Pop Sstore = False;
equal_stack_op Sstore Pop = False;
equal_stack_op Pop Sload = False;
equal_stack_op Sload Pop = False;
equal_stack_op Pop Mcopy = False;
equal_stack_op Mcopy Pop = False;
equal_stack_op Pop Msize = False;
equal_stack_op Msize Pop = False;
equal_stack_op Pop Mstore8 = False;
equal_stack_op Mstore8 Pop = False;
equal_stack_op Pop Mstore = False;
equal_stack_op Mstore Pop = False;
equal_stack_op Pop Mload = False;
equal_stack_op Mload Pop = False;
equal_stack_op Tstore Tstore = True;
equal_stack_op Tload Tload = True;
equal_stack_op Gas Gas = True;
equal_stack_op Pc Pc = True;
equal_stack_op Sstore Sstore = True;
equal_stack_op Sload Sload = True;
equal_stack_op Mcopy Mcopy = True;
equal_stack_op Msize Msize = True;
equal_stack_op Mstore8 Mstore8 = True;
equal_stack_op Mstore Mstore = True;
equal_stack_op Mload Mload = True;
equal_stack_op Pop Pop = True;

equal_block_op :: Block_op -> Block_op -> Bool;
equal_block_op Blobhash Blobbasefee = False;
equal_block_op Blobbasefee Blobhash = False;
equal_block_op Basefee Blobbasefee = False;
equal_block_op Blobbasefee Basefee = False;
equal_block_op Basefee Blobhash = False;
equal_block_op Blobhash Basefee = False;
equal_block_op Selfbalance Blobbasefee = False;
equal_block_op Blobbasefee Selfbalance = False;
equal_block_op Selfbalance Blobhash = False;
equal_block_op Blobhash Selfbalance = False;
equal_block_op Selfbalance Basefee = False;
equal_block_op Basefee Selfbalance = False;
equal_block_op Chainid Blobbasefee = False;
equal_block_op Blobbasefee Chainid = False;
equal_block_op Chainid Blobhash = False;
equal_block_op Blobhash Chainid = False;
equal_block_op Chainid Basefee = False;
equal_block_op Basefee Chainid = False;
equal_block_op Chainid Selfbalance = False;
equal_block_op Selfbalance Chainid = False;
equal_block_op Gaslimit Blobbasefee = False;
equal_block_op Blobbasefee Gaslimit = False;
equal_block_op Gaslimit Blobhash = False;
equal_block_op Blobhash Gaslimit = False;
equal_block_op Gaslimit Basefee = False;
equal_block_op Basefee Gaslimit = False;
equal_block_op Gaslimit Selfbalance = False;
equal_block_op Selfbalance Gaslimit = False;
equal_block_op Gaslimit Chainid = False;
equal_block_op Chainid Gaslimit = False;
equal_block_op Prevrandao Blobbasefee = False;
equal_block_op Blobbasefee Prevrandao = False;
equal_block_op Prevrandao Blobhash = False;
equal_block_op Blobhash Prevrandao = False;
equal_block_op Prevrandao Basefee = False;
equal_block_op Basefee Prevrandao = False;
equal_block_op Prevrandao Selfbalance = False;
equal_block_op Selfbalance Prevrandao = False;
equal_block_op Prevrandao Chainid = False;
equal_block_op Chainid Prevrandao = False;
equal_block_op Prevrandao Gaslimit = False;
equal_block_op Gaslimit Prevrandao = False;
equal_block_op Number Blobbasefee = False;
equal_block_op Blobbasefee Number = False;
equal_block_op Number Blobhash = False;
equal_block_op Blobhash Number = False;
equal_block_op Number Basefee = False;
equal_block_op Basefee Number = False;
equal_block_op Number Selfbalance = False;
equal_block_op Selfbalance Number = False;
equal_block_op Number Chainid = False;
equal_block_op Chainid Number = False;
equal_block_op Number Gaslimit = False;
equal_block_op Gaslimit Number = False;
equal_block_op Number Prevrandao = False;
equal_block_op Prevrandao Number = False;
equal_block_op Timestamp Blobbasefee = False;
equal_block_op Blobbasefee Timestamp = False;
equal_block_op Timestamp Blobhash = False;
equal_block_op Blobhash Timestamp = False;
equal_block_op Timestamp Basefee = False;
equal_block_op Basefee Timestamp = False;
equal_block_op Timestamp Selfbalance = False;
equal_block_op Selfbalance Timestamp = False;
equal_block_op Timestamp Chainid = False;
equal_block_op Chainid Timestamp = False;
equal_block_op Timestamp Gaslimit = False;
equal_block_op Gaslimit Timestamp = False;
equal_block_op Timestamp Prevrandao = False;
equal_block_op Prevrandao Timestamp = False;
equal_block_op Timestamp Number = False;
equal_block_op Number Timestamp = False;
equal_block_op Coinbase Blobbasefee = False;
equal_block_op Blobbasefee Coinbase = False;
equal_block_op Coinbase Blobhash = False;
equal_block_op Blobhash Coinbase = False;
equal_block_op Coinbase Basefee = False;
equal_block_op Basefee Coinbase = False;
equal_block_op Coinbase Selfbalance = False;
equal_block_op Selfbalance Coinbase = False;
equal_block_op Coinbase Chainid = False;
equal_block_op Chainid Coinbase = False;
equal_block_op Coinbase Gaslimit = False;
equal_block_op Gaslimit Coinbase = False;
equal_block_op Coinbase Prevrandao = False;
equal_block_op Prevrandao Coinbase = False;
equal_block_op Coinbase Number = False;
equal_block_op Number Coinbase = False;
equal_block_op Coinbase Timestamp = False;
equal_block_op Timestamp Coinbase = False;
equal_block_op Blockhash Blobbasefee = False;
equal_block_op Blobbasefee Blockhash = False;
equal_block_op Blockhash Blobhash = False;
equal_block_op Blobhash Blockhash = False;
equal_block_op Blockhash Basefee = False;
equal_block_op Basefee Blockhash = False;
equal_block_op Blockhash Selfbalance = False;
equal_block_op Selfbalance Blockhash = False;
equal_block_op Blockhash Chainid = False;
equal_block_op Chainid Blockhash = False;
equal_block_op Blockhash Gaslimit = False;
equal_block_op Gaslimit Blockhash = False;
equal_block_op Blockhash Prevrandao = False;
equal_block_op Prevrandao Blockhash = False;
equal_block_op Blockhash Number = False;
equal_block_op Number Blockhash = False;
equal_block_op Blockhash Timestamp = False;
equal_block_op Timestamp Blockhash = False;
equal_block_op Blockhash Coinbase = False;
equal_block_op Coinbase Blockhash = False;
equal_block_op Blobbasefee Blobbasefee = True;
equal_block_op Blobhash Blobhash = True;
equal_block_op Basefee Basefee = True;
equal_block_op Selfbalance Selfbalance = True;
equal_block_op Chainid Chainid = True;
equal_block_op Gaslimit Gaslimit = True;
equal_block_op Prevrandao Prevrandao = True;
equal_block_op Number Number = True;
equal_block_op Timestamp Timestamp = True;
equal_block_op Coinbase Coinbase = True;
equal_block_op Blockhash Blockhash = True;

equal_arith_op :: Arith_op -> Arith_op -> Bool;
equal_arith_op Exp Signextend = False;
equal_arith_op Signextend Exp = False;
equal_arith_op Mulmod Signextend = False;
equal_arith_op Signextend Mulmod = False;
equal_arith_op Mulmod Exp = False;
equal_arith_op Exp Mulmod = False;
equal_arith_op Addmod Signextend = False;
equal_arith_op Signextend Addmod = False;
equal_arith_op Addmod Exp = False;
equal_arith_op Exp Addmod = False;
equal_arith_op Addmod Mulmod = False;
equal_arith_op Mulmod Addmod = False;
equal_arith_op Smod Signextend = False;
equal_arith_op Signextend Smod = False;
equal_arith_op Smod Exp = False;
equal_arith_op Exp Smod = False;
equal_arith_op Smod Mulmod = False;
equal_arith_op Mulmod Smod = False;
equal_arith_op Smod Addmod = False;
equal_arith_op Addmod Smod = False;
equal_arith_op Mod Signextend = False;
equal_arith_op Signextend Mod = False;
equal_arith_op Mod Exp = False;
equal_arith_op Exp Mod = False;
equal_arith_op Mod Mulmod = False;
equal_arith_op Mulmod Mod = False;
equal_arith_op Mod Addmod = False;
equal_arith_op Addmod Mod = False;
equal_arith_op Mod Smod = False;
equal_arith_op Smod Mod = False;
equal_arith_op Sdiv Signextend = False;
equal_arith_op Signextend Sdiv = False;
equal_arith_op Sdiv Exp = False;
equal_arith_op Exp Sdiv = False;
equal_arith_op Sdiv Mulmod = False;
equal_arith_op Mulmod Sdiv = False;
equal_arith_op Sdiv Addmod = False;
equal_arith_op Addmod Sdiv = False;
equal_arith_op Sdiv Smod = False;
equal_arith_op Smod Sdiv = False;
equal_arith_op Sdiv Mod = False;
equal_arith_op Mod Sdiv = False;
equal_arith_op Div Signextend = False;
equal_arith_op Signextend Div = False;
equal_arith_op Div Exp = False;
equal_arith_op Exp Div = False;
equal_arith_op Div Mulmod = False;
equal_arith_op Mulmod Div = False;
equal_arith_op Div Addmod = False;
equal_arith_op Addmod Div = False;
equal_arith_op Div Smod = False;
equal_arith_op Smod Div = False;
equal_arith_op Div Mod = False;
equal_arith_op Mod Div = False;
equal_arith_op Div Sdiv = False;
equal_arith_op Sdiv Div = False;
equal_arith_op Sub Signextend = False;
equal_arith_op Signextend Sub = False;
equal_arith_op Sub Exp = False;
equal_arith_op Exp Sub = False;
equal_arith_op Sub Mulmod = False;
equal_arith_op Mulmod Sub = False;
equal_arith_op Sub Addmod = False;
equal_arith_op Addmod Sub = False;
equal_arith_op Sub Smod = False;
equal_arith_op Smod Sub = False;
equal_arith_op Sub Mod = False;
equal_arith_op Mod Sub = False;
equal_arith_op Sub Sdiv = False;
equal_arith_op Sdiv Sub = False;
equal_arith_op Sub Div = False;
equal_arith_op Div Sub = False;
equal_arith_op Mul Signextend = False;
equal_arith_op Signextend Mul = False;
equal_arith_op Mul Exp = False;
equal_arith_op Exp Mul = False;
equal_arith_op Mul Mulmod = False;
equal_arith_op Mulmod Mul = False;
equal_arith_op Mul Addmod = False;
equal_arith_op Addmod Mul = False;
equal_arith_op Mul Smod = False;
equal_arith_op Smod Mul = False;
equal_arith_op Mul Mod = False;
equal_arith_op Mod Mul = False;
equal_arith_op Mul Sdiv = False;
equal_arith_op Sdiv Mul = False;
equal_arith_op Mul Div = False;
equal_arith_op Div Mul = False;
equal_arith_op Mul Sub = False;
equal_arith_op Sub Mul = False;
equal_arith_op Add Signextend = False;
equal_arith_op Signextend Add = False;
equal_arith_op Add Exp = False;
equal_arith_op Exp Add = False;
equal_arith_op Add Mulmod = False;
equal_arith_op Mulmod Add = False;
equal_arith_op Add Addmod = False;
equal_arith_op Addmod Add = False;
equal_arith_op Add Smod = False;
equal_arith_op Smod Add = False;
equal_arith_op Add Mod = False;
equal_arith_op Mod Add = False;
equal_arith_op Add Sdiv = False;
equal_arith_op Sdiv Add = False;
equal_arith_op Add Div = False;
equal_arith_op Div Add = False;
equal_arith_op Add Sub = False;
equal_arith_op Sub Add = False;
equal_arith_op Add Mul = False;
equal_arith_op Mul Add = False;
equal_arith_op Stop Signextend = False;
equal_arith_op Signextend Stop = False;
equal_arith_op Stop Exp = False;
equal_arith_op Exp Stop = False;
equal_arith_op Stop Mulmod = False;
equal_arith_op Mulmod Stop = False;
equal_arith_op Stop Addmod = False;
equal_arith_op Addmod Stop = False;
equal_arith_op Stop Smod = False;
equal_arith_op Smod Stop = False;
equal_arith_op Stop Mod = False;
equal_arith_op Mod Stop = False;
equal_arith_op Stop Sdiv = False;
equal_arith_op Sdiv Stop = False;
equal_arith_op Stop Div = False;
equal_arith_op Div Stop = False;
equal_arith_op Stop Sub = False;
equal_arith_op Sub Stop = False;
equal_arith_op Stop Mul = False;
equal_arith_op Mul Stop = False;
equal_arith_op Stop Add = False;
equal_arith_op Add Stop = False;
equal_arith_op Signextend Signextend = True;
equal_arith_op Exp Exp = True;
equal_arith_op Mulmod Mulmod = True;
equal_arith_op Addmod Addmod = True;
equal_arith_op Smod Smod = True;
equal_arith_op Mod Mod = True;
equal_arith_op Sdiv Sdiv = True;
equal_arith_op Div Div = True;
equal_arith_op Sub Sub = True;
equal_arith_op Mul Mul = True;
equal_arith_op Add Add = True;
equal_arith_op Stop Stop = True;

equal_swap_op :: Swap_op -> Swap_op -> Bool;
equal_swap_op Swap15 Swap16 = False;
equal_swap_op Swap16 Swap15 = False;
equal_swap_op Swap14 Swap16 = False;
equal_swap_op Swap16 Swap14 = False;
equal_swap_op Swap14 Swap15 = False;
equal_swap_op Swap15 Swap14 = False;
equal_swap_op Swap13 Swap16 = False;
equal_swap_op Swap16 Swap13 = False;
equal_swap_op Swap13 Swap15 = False;
equal_swap_op Swap15 Swap13 = False;
equal_swap_op Swap13 Swap14 = False;
equal_swap_op Swap14 Swap13 = False;
equal_swap_op Swap12 Swap16 = False;
equal_swap_op Swap16 Swap12 = False;
equal_swap_op Swap12 Swap15 = False;
equal_swap_op Swap15 Swap12 = False;
equal_swap_op Swap12 Swap14 = False;
equal_swap_op Swap14 Swap12 = False;
equal_swap_op Swap12 Swap13 = False;
equal_swap_op Swap13 Swap12 = False;
equal_swap_op Swap11 Swap16 = False;
equal_swap_op Swap16 Swap11 = False;
equal_swap_op Swap11 Swap15 = False;
equal_swap_op Swap15 Swap11 = False;
equal_swap_op Swap11 Swap14 = False;
equal_swap_op Swap14 Swap11 = False;
equal_swap_op Swap11 Swap13 = False;
equal_swap_op Swap13 Swap11 = False;
equal_swap_op Swap11 Swap12 = False;
equal_swap_op Swap12 Swap11 = False;
equal_swap_op Swap10 Swap16 = False;
equal_swap_op Swap16 Swap10 = False;
equal_swap_op Swap10 Swap15 = False;
equal_swap_op Swap15 Swap10 = False;
equal_swap_op Swap10 Swap14 = False;
equal_swap_op Swap14 Swap10 = False;
equal_swap_op Swap10 Swap13 = False;
equal_swap_op Swap13 Swap10 = False;
equal_swap_op Swap10 Swap12 = False;
equal_swap_op Swap12 Swap10 = False;
equal_swap_op Swap10 Swap11 = False;
equal_swap_op Swap11 Swap10 = False;
equal_swap_op Swap9 Swap16 = False;
equal_swap_op Swap16 Swap9 = False;
equal_swap_op Swap9 Swap15 = False;
equal_swap_op Swap15 Swap9 = False;
equal_swap_op Swap9 Swap14 = False;
equal_swap_op Swap14 Swap9 = False;
equal_swap_op Swap9 Swap13 = False;
equal_swap_op Swap13 Swap9 = False;
equal_swap_op Swap9 Swap12 = False;
equal_swap_op Swap12 Swap9 = False;
equal_swap_op Swap9 Swap11 = False;
equal_swap_op Swap11 Swap9 = False;
equal_swap_op Swap9 Swap10 = False;
equal_swap_op Swap10 Swap9 = False;
equal_swap_op Swap8 Swap16 = False;
equal_swap_op Swap16 Swap8 = False;
equal_swap_op Swap8 Swap15 = False;
equal_swap_op Swap15 Swap8 = False;
equal_swap_op Swap8 Swap14 = False;
equal_swap_op Swap14 Swap8 = False;
equal_swap_op Swap8 Swap13 = False;
equal_swap_op Swap13 Swap8 = False;
equal_swap_op Swap8 Swap12 = False;
equal_swap_op Swap12 Swap8 = False;
equal_swap_op Swap8 Swap11 = False;
equal_swap_op Swap11 Swap8 = False;
equal_swap_op Swap8 Swap10 = False;
equal_swap_op Swap10 Swap8 = False;
equal_swap_op Swap8 Swap9 = False;
equal_swap_op Swap9 Swap8 = False;
equal_swap_op Swap7 Swap16 = False;
equal_swap_op Swap16 Swap7 = False;
equal_swap_op Swap7 Swap15 = False;
equal_swap_op Swap15 Swap7 = False;
equal_swap_op Swap7 Swap14 = False;
equal_swap_op Swap14 Swap7 = False;
equal_swap_op Swap7 Swap13 = False;
equal_swap_op Swap13 Swap7 = False;
equal_swap_op Swap7 Swap12 = False;
equal_swap_op Swap12 Swap7 = False;
equal_swap_op Swap7 Swap11 = False;
equal_swap_op Swap11 Swap7 = False;
equal_swap_op Swap7 Swap10 = False;
equal_swap_op Swap10 Swap7 = False;
equal_swap_op Swap7 Swap9 = False;
equal_swap_op Swap9 Swap7 = False;
equal_swap_op Swap7 Swap8 = False;
equal_swap_op Swap8 Swap7 = False;
equal_swap_op Swap6 Swap16 = False;
equal_swap_op Swap16 Swap6 = False;
equal_swap_op Swap6 Swap15 = False;
equal_swap_op Swap15 Swap6 = False;
equal_swap_op Swap6 Swap14 = False;
equal_swap_op Swap14 Swap6 = False;
equal_swap_op Swap6 Swap13 = False;
equal_swap_op Swap13 Swap6 = False;
equal_swap_op Swap6 Swap12 = False;
equal_swap_op Swap12 Swap6 = False;
equal_swap_op Swap6 Swap11 = False;
equal_swap_op Swap11 Swap6 = False;
equal_swap_op Swap6 Swap10 = False;
equal_swap_op Swap10 Swap6 = False;
equal_swap_op Swap6 Swap9 = False;
equal_swap_op Swap9 Swap6 = False;
equal_swap_op Swap6 Swap8 = False;
equal_swap_op Swap8 Swap6 = False;
equal_swap_op Swap6 Swap7 = False;
equal_swap_op Swap7 Swap6 = False;
equal_swap_op Swap5 Swap16 = False;
equal_swap_op Swap16 Swap5 = False;
equal_swap_op Swap5 Swap15 = False;
equal_swap_op Swap15 Swap5 = False;
equal_swap_op Swap5 Swap14 = False;
equal_swap_op Swap14 Swap5 = False;
equal_swap_op Swap5 Swap13 = False;
equal_swap_op Swap13 Swap5 = False;
equal_swap_op Swap5 Swap12 = False;
equal_swap_op Swap12 Swap5 = False;
equal_swap_op Swap5 Swap11 = False;
equal_swap_op Swap11 Swap5 = False;
equal_swap_op Swap5 Swap10 = False;
equal_swap_op Swap10 Swap5 = False;
equal_swap_op Swap5 Swap9 = False;
equal_swap_op Swap9 Swap5 = False;
equal_swap_op Swap5 Swap8 = False;
equal_swap_op Swap8 Swap5 = False;
equal_swap_op Swap5 Swap7 = False;
equal_swap_op Swap7 Swap5 = False;
equal_swap_op Swap5 Swap6 = False;
equal_swap_op Swap6 Swap5 = False;
equal_swap_op Swap4 Swap16 = False;
equal_swap_op Swap16 Swap4 = False;
equal_swap_op Swap4 Swap15 = False;
equal_swap_op Swap15 Swap4 = False;
equal_swap_op Swap4 Swap14 = False;
equal_swap_op Swap14 Swap4 = False;
equal_swap_op Swap4 Swap13 = False;
equal_swap_op Swap13 Swap4 = False;
equal_swap_op Swap4 Swap12 = False;
equal_swap_op Swap12 Swap4 = False;
equal_swap_op Swap4 Swap11 = False;
equal_swap_op Swap11 Swap4 = False;
equal_swap_op Swap4 Swap10 = False;
equal_swap_op Swap10 Swap4 = False;
equal_swap_op Swap4 Swap9 = False;
equal_swap_op Swap9 Swap4 = False;
equal_swap_op Swap4 Swap8 = False;
equal_swap_op Swap8 Swap4 = False;
equal_swap_op Swap4 Swap7 = False;
equal_swap_op Swap7 Swap4 = False;
equal_swap_op Swap4 Swap6 = False;
equal_swap_op Swap6 Swap4 = False;
equal_swap_op Swap4 Swap5 = False;
equal_swap_op Swap5 Swap4 = False;
equal_swap_op Swap3 Swap16 = False;
equal_swap_op Swap16 Swap3 = False;
equal_swap_op Swap3 Swap15 = False;
equal_swap_op Swap15 Swap3 = False;
equal_swap_op Swap3 Swap14 = False;
equal_swap_op Swap14 Swap3 = False;
equal_swap_op Swap3 Swap13 = False;
equal_swap_op Swap13 Swap3 = False;
equal_swap_op Swap3 Swap12 = False;
equal_swap_op Swap12 Swap3 = False;
equal_swap_op Swap3 Swap11 = False;
equal_swap_op Swap11 Swap3 = False;
equal_swap_op Swap3 Swap10 = False;
equal_swap_op Swap10 Swap3 = False;
equal_swap_op Swap3 Swap9 = False;
equal_swap_op Swap9 Swap3 = False;
equal_swap_op Swap3 Swap8 = False;
equal_swap_op Swap8 Swap3 = False;
equal_swap_op Swap3 Swap7 = False;
equal_swap_op Swap7 Swap3 = False;
equal_swap_op Swap3 Swap6 = False;
equal_swap_op Swap6 Swap3 = False;
equal_swap_op Swap3 Swap5 = False;
equal_swap_op Swap5 Swap3 = False;
equal_swap_op Swap3 Swap4 = False;
equal_swap_op Swap4 Swap3 = False;
equal_swap_op Swap2 Swap16 = False;
equal_swap_op Swap16 Swap2 = False;
equal_swap_op Swap2 Swap15 = False;
equal_swap_op Swap15 Swap2 = False;
equal_swap_op Swap2 Swap14 = False;
equal_swap_op Swap14 Swap2 = False;
equal_swap_op Swap2 Swap13 = False;
equal_swap_op Swap13 Swap2 = False;
equal_swap_op Swap2 Swap12 = False;
equal_swap_op Swap12 Swap2 = False;
equal_swap_op Swap2 Swap11 = False;
equal_swap_op Swap11 Swap2 = False;
equal_swap_op Swap2 Swap10 = False;
equal_swap_op Swap10 Swap2 = False;
equal_swap_op Swap2 Swap9 = False;
equal_swap_op Swap9 Swap2 = False;
equal_swap_op Swap2 Swap8 = False;
equal_swap_op Swap8 Swap2 = False;
equal_swap_op Swap2 Swap7 = False;
equal_swap_op Swap7 Swap2 = False;
equal_swap_op Swap2 Swap6 = False;
equal_swap_op Swap6 Swap2 = False;
equal_swap_op Swap2 Swap5 = False;
equal_swap_op Swap5 Swap2 = False;
equal_swap_op Swap2 Swap4 = False;
equal_swap_op Swap4 Swap2 = False;
equal_swap_op Swap2 Swap3 = False;
equal_swap_op Swap3 Swap2 = False;
equal_swap_op Swap1 Swap16 = False;
equal_swap_op Swap16 Swap1 = False;
equal_swap_op Swap1 Swap15 = False;
equal_swap_op Swap15 Swap1 = False;
equal_swap_op Swap1 Swap14 = False;
equal_swap_op Swap14 Swap1 = False;
equal_swap_op Swap1 Swap13 = False;
equal_swap_op Swap13 Swap1 = False;
equal_swap_op Swap1 Swap12 = False;
equal_swap_op Swap12 Swap1 = False;
equal_swap_op Swap1 Swap11 = False;
equal_swap_op Swap11 Swap1 = False;
equal_swap_op Swap1 Swap10 = False;
equal_swap_op Swap10 Swap1 = False;
equal_swap_op Swap1 Swap9 = False;
equal_swap_op Swap9 Swap1 = False;
equal_swap_op Swap1 Swap8 = False;
equal_swap_op Swap8 Swap1 = False;
equal_swap_op Swap1 Swap7 = False;
equal_swap_op Swap7 Swap1 = False;
equal_swap_op Swap1 Swap6 = False;
equal_swap_op Swap6 Swap1 = False;
equal_swap_op Swap1 Swap5 = False;
equal_swap_op Swap5 Swap1 = False;
equal_swap_op Swap1 Swap4 = False;
equal_swap_op Swap4 Swap1 = False;
equal_swap_op Swap1 Swap3 = False;
equal_swap_op Swap3 Swap1 = False;
equal_swap_op Swap1 Swap2 = False;
equal_swap_op Swap2 Swap1 = False;
equal_swap_op Swap16 Swap16 = True;
equal_swap_op Swap15 Swap15 = True;
equal_swap_op Swap14 Swap14 = True;
equal_swap_op Swap13 Swap13 = True;
equal_swap_op Swap12 Swap12 = True;
equal_swap_op Swap11 Swap11 = True;
equal_swap_op Swap10 Swap10 = True;
equal_swap_op Swap9 Swap9 = True;
equal_swap_op Swap8 Swap8 = True;
equal_swap_op Swap7 Swap7 = True;
equal_swap_op Swap6 Swap6 = True;
equal_swap_op Swap5 Swap5 = True;
equal_swap_op Swap4 Swap4 = True;
equal_swap_op Swap3 Swap3 = True;
equal_swap_op Swap2 Swap2 = True;
equal_swap_op Swap1 Swap1 = True;

nat_of_push_size :: Push_size -> Nat;
nat_of_push_size (Push_size x) = x;

equal_push_size :: Push_size -> Push_size -> Bool;
equal_push_size p1 p2 = equal_nat (nat_of_push_size p1) (nat_of_push_size p2);

equal_push_op :: Push_op -> Push_op -> Bool;
equal_push_op Push0 (Push x21 x22) = False;
equal_push_op (Push x21 x22) Push0 = False;
equal_push_op (Push x21 x22) (Push y21 y22) =
  equal_push_size x21 y21 && equal_word x22 y22;
equal_push_op Push0 Push0 = True;

equal_log_op :: Log_op -> Log_op -> Bool;
equal_log_op Log3 Log4 = False;
equal_log_op Log4 Log3 = False;
equal_log_op Log2 Log4 = False;
equal_log_op Log4 Log2 = False;
equal_log_op Log2 Log3 = False;
equal_log_op Log3 Log2 = False;
equal_log_op Log1 Log4 = False;
equal_log_op Log4 Log1 = False;
equal_log_op Log1 Log3 = False;
equal_log_op Log3 Log1 = False;
equal_log_op Log1 Log2 = False;
equal_log_op Log2 Log1 = False;
equal_log_op Log0 Log4 = False;
equal_log_op Log4 Log0 = False;
equal_log_op Log0 Log3 = False;
equal_log_op Log3 Log0 = False;
equal_log_op Log0 Log2 = False;
equal_log_op Log2 Log0 = False;
equal_log_op Log0 Log1 = False;
equal_log_op Log1 Log0 = False;
equal_log_op Log4 Log4 = True;
equal_log_op Log3 Log3 = True;
equal_log_op Log2 Log2 = True;
equal_log_op Log1 Log1 = True;
equal_log_op Log0 Log0 = True;

equal_dup_op :: Dup_op -> Dup_op -> Bool;
equal_dup_op Dup15 Dup16 = False;
equal_dup_op Dup16 Dup15 = False;
equal_dup_op Dup14 Dup16 = False;
equal_dup_op Dup16 Dup14 = False;
equal_dup_op Dup14 Dup15 = False;
equal_dup_op Dup15 Dup14 = False;
equal_dup_op Dup13 Dup16 = False;
equal_dup_op Dup16 Dup13 = False;
equal_dup_op Dup13 Dup15 = False;
equal_dup_op Dup15 Dup13 = False;
equal_dup_op Dup13 Dup14 = False;
equal_dup_op Dup14 Dup13 = False;
equal_dup_op Dup12 Dup16 = False;
equal_dup_op Dup16 Dup12 = False;
equal_dup_op Dup12 Dup15 = False;
equal_dup_op Dup15 Dup12 = False;
equal_dup_op Dup12 Dup14 = False;
equal_dup_op Dup14 Dup12 = False;
equal_dup_op Dup12 Dup13 = False;
equal_dup_op Dup13 Dup12 = False;
equal_dup_op Dup11 Dup16 = False;
equal_dup_op Dup16 Dup11 = False;
equal_dup_op Dup11 Dup15 = False;
equal_dup_op Dup15 Dup11 = False;
equal_dup_op Dup11 Dup14 = False;
equal_dup_op Dup14 Dup11 = False;
equal_dup_op Dup11 Dup13 = False;
equal_dup_op Dup13 Dup11 = False;
equal_dup_op Dup11 Dup12 = False;
equal_dup_op Dup12 Dup11 = False;
equal_dup_op Dup10 Dup16 = False;
equal_dup_op Dup16 Dup10 = False;
equal_dup_op Dup10 Dup15 = False;
equal_dup_op Dup15 Dup10 = False;
equal_dup_op Dup10 Dup14 = False;
equal_dup_op Dup14 Dup10 = False;
equal_dup_op Dup10 Dup13 = False;
equal_dup_op Dup13 Dup10 = False;
equal_dup_op Dup10 Dup12 = False;
equal_dup_op Dup12 Dup10 = False;
equal_dup_op Dup10 Dup11 = False;
equal_dup_op Dup11 Dup10 = False;
equal_dup_op Dup9 Dup16 = False;
equal_dup_op Dup16 Dup9 = False;
equal_dup_op Dup9 Dup15 = False;
equal_dup_op Dup15 Dup9 = False;
equal_dup_op Dup9 Dup14 = False;
equal_dup_op Dup14 Dup9 = False;
equal_dup_op Dup9 Dup13 = False;
equal_dup_op Dup13 Dup9 = False;
equal_dup_op Dup9 Dup12 = False;
equal_dup_op Dup12 Dup9 = False;
equal_dup_op Dup9 Dup11 = False;
equal_dup_op Dup11 Dup9 = False;
equal_dup_op Dup9 Dup10 = False;
equal_dup_op Dup10 Dup9 = False;
equal_dup_op Dup8 Dup16 = False;
equal_dup_op Dup16 Dup8 = False;
equal_dup_op Dup8 Dup15 = False;
equal_dup_op Dup15 Dup8 = False;
equal_dup_op Dup8 Dup14 = False;
equal_dup_op Dup14 Dup8 = False;
equal_dup_op Dup8 Dup13 = False;
equal_dup_op Dup13 Dup8 = False;
equal_dup_op Dup8 Dup12 = False;
equal_dup_op Dup12 Dup8 = False;
equal_dup_op Dup8 Dup11 = False;
equal_dup_op Dup11 Dup8 = False;
equal_dup_op Dup8 Dup10 = False;
equal_dup_op Dup10 Dup8 = False;
equal_dup_op Dup8 Dup9 = False;
equal_dup_op Dup9 Dup8 = False;
equal_dup_op Dup7 Dup16 = False;
equal_dup_op Dup16 Dup7 = False;
equal_dup_op Dup7 Dup15 = False;
equal_dup_op Dup15 Dup7 = False;
equal_dup_op Dup7 Dup14 = False;
equal_dup_op Dup14 Dup7 = False;
equal_dup_op Dup7 Dup13 = False;
equal_dup_op Dup13 Dup7 = False;
equal_dup_op Dup7 Dup12 = False;
equal_dup_op Dup12 Dup7 = False;
equal_dup_op Dup7 Dup11 = False;
equal_dup_op Dup11 Dup7 = False;
equal_dup_op Dup7 Dup10 = False;
equal_dup_op Dup10 Dup7 = False;
equal_dup_op Dup7 Dup9 = False;
equal_dup_op Dup9 Dup7 = False;
equal_dup_op Dup7 Dup8 = False;
equal_dup_op Dup8 Dup7 = False;
equal_dup_op Dup6 Dup16 = False;
equal_dup_op Dup16 Dup6 = False;
equal_dup_op Dup6 Dup15 = False;
equal_dup_op Dup15 Dup6 = False;
equal_dup_op Dup6 Dup14 = False;
equal_dup_op Dup14 Dup6 = False;
equal_dup_op Dup6 Dup13 = False;
equal_dup_op Dup13 Dup6 = False;
equal_dup_op Dup6 Dup12 = False;
equal_dup_op Dup12 Dup6 = False;
equal_dup_op Dup6 Dup11 = False;
equal_dup_op Dup11 Dup6 = False;
equal_dup_op Dup6 Dup10 = False;
equal_dup_op Dup10 Dup6 = False;
equal_dup_op Dup6 Dup9 = False;
equal_dup_op Dup9 Dup6 = False;
equal_dup_op Dup6 Dup8 = False;
equal_dup_op Dup8 Dup6 = False;
equal_dup_op Dup6 Dup7 = False;
equal_dup_op Dup7 Dup6 = False;
equal_dup_op Dup5 Dup16 = False;
equal_dup_op Dup16 Dup5 = False;
equal_dup_op Dup5 Dup15 = False;
equal_dup_op Dup15 Dup5 = False;
equal_dup_op Dup5 Dup14 = False;
equal_dup_op Dup14 Dup5 = False;
equal_dup_op Dup5 Dup13 = False;
equal_dup_op Dup13 Dup5 = False;
equal_dup_op Dup5 Dup12 = False;
equal_dup_op Dup12 Dup5 = False;
equal_dup_op Dup5 Dup11 = False;
equal_dup_op Dup11 Dup5 = False;
equal_dup_op Dup5 Dup10 = False;
equal_dup_op Dup10 Dup5 = False;
equal_dup_op Dup5 Dup9 = False;
equal_dup_op Dup9 Dup5 = False;
equal_dup_op Dup5 Dup8 = False;
equal_dup_op Dup8 Dup5 = False;
equal_dup_op Dup5 Dup7 = False;
equal_dup_op Dup7 Dup5 = False;
equal_dup_op Dup5 Dup6 = False;
equal_dup_op Dup6 Dup5 = False;
equal_dup_op Dup4 Dup16 = False;
equal_dup_op Dup16 Dup4 = False;
equal_dup_op Dup4 Dup15 = False;
equal_dup_op Dup15 Dup4 = False;
equal_dup_op Dup4 Dup14 = False;
equal_dup_op Dup14 Dup4 = False;
equal_dup_op Dup4 Dup13 = False;
equal_dup_op Dup13 Dup4 = False;
equal_dup_op Dup4 Dup12 = False;
equal_dup_op Dup12 Dup4 = False;
equal_dup_op Dup4 Dup11 = False;
equal_dup_op Dup11 Dup4 = False;
equal_dup_op Dup4 Dup10 = False;
equal_dup_op Dup10 Dup4 = False;
equal_dup_op Dup4 Dup9 = False;
equal_dup_op Dup9 Dup4 = False;
equal_dup_op Dup4 Dup8 = False;
equal_dup_op Dup8 Dup4 = False;
equal_dup_op Dup4 Dup7 = False;
equal_dup_op Dup7 Dup4 = False;
equal_dup_op Dup4 Dup6 = False;
equal_dup_op Dup6 Dup4 = False;
equal_dup_op Dup4 Dup5 = False;
equal_dup_op Dup5 Dup4 = False;
equal_dup_op Dup3 Dup16 = False;
equal_dup_op Dup16 Dup3 = False;
equal_dup_op Dup3 Dup15 = False;
equal_dup_op Dup15 Dup3 = False;
equal_dup_op Dup3 Dup14 = False;
equal_dup_op Dup14 Dup3 = False;
equal_dup_op Dup3 Dup13 = False;
equal_dup_op Dup13 Dup3 = False;
equal_dup_op Dup3 Dup12 = False;
equal_dup_op Dup12 Dup3 = False;
equal_dup_op Dup3 Dup11 = False;
equal_dup_op Dup11 Dup3 = False;
equal_dup_op Dup3 Dup10 = False;
equal_dup_op Dup10 Dup3 = False;
equal_dup_op Dup3 Dup9 = False;
equal_dup_op Dup9 Dup3 = False;
equal_dup_op Dup3 Dup8 = False;
equal_dup_op Dup8 Dup3 = False;
equal_dup_op Dup3 Dup7 = False;
equal_dup_op Dup7 Dup3 = False;
equal_dup_op Dup3 Dup6 = False;
equal_dup_op Dup6 Dup3 = False;
equal_dup_op Dup3 Dup5 = False;
equal_dup_op Dup5 Dup3 = False;
equal_dup_op Dup3 Dup4 = False;
equal_dup_op Dup4 Dup3 = False;
equal_dup_op Dup2 Dup16 = False;
equal_dup_op Dup16 Dup2 = False;
equal_dup_op Dup2 Dup15 = False;
equal_dup_op Dup15 Dup2 = False;
equal_dup_op Dup2 Dup14 = False;
equal_dup_op Dup14 Dup2 = False;
equal_dup_op Dup2 Dup13 = False;
equal_dup_op Dup13 Dup2 = False;
equal_dup_op Dup2 Dup12 = False;
equal_dup_op Dup12 Dup2 = False;
equal_dup_op Dup2 Dup11 = False;
equal_dup_op Dup11 Dup2 = False;
equal_dup_op Dup2 Dup10 = False;
equal_dup_op Dup10 Dup2 = False;
equal_dup_op Dup2 Dup9 = False;
equal_dup_op Dup9 Dup2 = False;
equal_dup_op Dup2 Dup8 = False;
equal_dup_op Dup8 Dup2 = False;
equal_dup_op Dup2 Dup7 = False;
equal_dup_op Dup7 Dup2 = False;
equal_dup_op Dup2 Dup6 = False;
equal_dup_op Dup6 Dup2 = False;
equal_dup_op Dup2 Dup5 = False;
equal_dup_op Dup5 Dup2 = False;
equal_dup_op Dup2 Dup4 = False;
equal_dup_op Dup4 Dup2 = False;
equal_dup_op Dup2 Dup3 = False;
equal_dup_op Dup3 Dup2 = False;
equal_dup_op Dup1 Dup16 = False;
equal_dup_op Dup16 Dup1 = False;
equal_dup_op Dup1 Dup15 = False;
equal_dup_op Dup15 Dup1 = False;
equal_dup_op Dup1 Dup14 = False;
equal_dup_op Dup14 Dup1 = False;
equal_dup_op Dup1 Dup13 = False;
equal_dup_op Dup13 Dup1 = False;
equal_dup_op Dup1 Dup12 = False;
equal_dup_op Dup12 Dup1 = False;
equal_dup_op Dup1 Dup11 = False;
equal_dup_op Dup11 Dup1 = False;
equal_dup_op Dup1 Dup10 = False;
equal_dup_op Dup10 Dup1 = False;
equal_dup_op Dup1 Dup9 = False;
equal_dup_op Dup9 Dup1 = False;
equal_dup_op Dup1 Dup8 = False;
equal_dup_op Dup8 Dup1 = False;
equal_dup_op Dup1 Dup7 = False;
equal_dup_op Dup7 Dup1 = False;
equal_dup_op Dup1 Dup6 = False;
equal_dup_op Dup6 Dup1 = False;
equal_dup_op Dup1 Dup5 = False;
equal_dup_op Dup5 Dup1 = False;
equal_dup_op Dup1 Dup4 = False;
equal_dup_op Dup4 Dup1 = False;
equal_dup_op Dup1 Dup3 = False;
equal_dup_op Dup3 Dup1 = False;
equal_dup_op Dup1 Dup2 = False;
equal_dup_op Dup2 Dup1 = False;
equal_dup_op Dup16 Dup16 = True;
equal_dup_op Dup15 Dup15 = True;
equal_dup_op Dup14 Dup14 = True;
equal_dup_op Dup13 Dup13 = True;
equal_dup_op Dup12 Dup12 = True;
equal_dup_op Dup11 Dup11 = True;
equal_dup_op Dup10 Dup10 = True;
equal_dup_op Dup9 Dup9 = True;
equal_dup_op Dup8 Dup8 = True;
equal_dup_op Dup7 Dup7 = True;
equal_dup_op Dup6 Dup6 = True;
equal_dup_op Dup5 Dup5 = True;
equal_dup_op Dup4 Dup4 = True;
equal_dup_op Dup3 Dup3 = True;
equal_dup_op Dup2 Dup2 = True;
equal_dup_op Dup1 Dup1 = True;

equal_mnemonic :: Mnemonic -> Mnemonic -> Bool;
equal_mnemonic (SystemOp x11) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (SystemOp x11) = False;
equal_mnemonic (LogOp x10) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (LogOp x10) = False;
equal_mnemonic (SwapOp x9) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (SwapOp x9) = False;
equal_mnemonic (DupOp x8) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (DupOp x8) = False;
equal_mnemonic (PushOp x7) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (PushOp x7) = False;
equal_mnemonic (StackOp x6) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (StackOp x6) = False;
equal_mnemonic (BlockInfo x5) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (BlockInfo x5) = False;
equal_mnemonic (EnvInfo x4) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (EnvInfo x4) = False;
equal_mnemonic (Bitwise x3) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (Bitwise x3) = False;
equal_mnemonic (Comparison x2) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (Comparison x2) = False;
equal_mnemonic (Arithmetic x1) (ControlFlow x12) = False;
equal_mnemonic (ControlFlow x12) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (SystemOp x11) = False;
equal_mnemonic (SystemOp x11) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (LogOp x10) = False;
equal_mnemonic (LogOp x10) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (SwapOp x9) = False;
equal_mnemonic (SwapOp x9) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (DupOp x8) = False;
equal_mnemonic (DupOp x8) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (PushOp x7) = False;
equal_mnemonic (PushOp x7) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (StackOp x6) = False;
equal_mnemonic (StackOp x6) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (BlockInfo x5) = False;
equal_mnemonic (BlockInfo x5) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (EnvInfo x4) = False;
equal_mnemonic (EnvInfo x4) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (Bitwise x3) = False;
equal_mnemonic (Bitwise x3) (Arithmetic x1) = False;
equal_mnemonic (Arithmetic x1) (Comparison x2) = False;
equal_mnemonic (Comparison x2) (Arithmetic x1) = False;
equal_mnemonic (ControlFlow x12) (ControlFlow y12) = equal_control_op x12 y12;
equal_mnemonic (SystemOp x11) (SystemOp y11) = equal_system_op x11 y11;
equal_mnemonic (LogOp x10) (LogOp y10) = equal_log_op x10 y10;
equal_mnemonic (SwapOp x9) (SwapOp y9) = equal_swap_op x9 y9;
equal_mnemonic (DupOp x8) (DupOp y8) = equal_dup_op x8 y8;
equal_mnemonic (PushOp x7) (PushOp y7) = equal_push_op x7 y7;
equal_mnemonic (StackOp x6) (StackOp y6) = equal_stack_op x6 y6;
equal_mnemonic (BlockInfo x5) (BlockInfo y5) = equal_block_op x5 y5;
equal_mnemonic (EnvInfo x4) (EnvInfo y4) = equal_env_info_op x4 y4;
equal_mnemonic (Bitwise x3) (Bitwise y3) = equal_bitwise_op x3 y3;
equal_mnemonic (Comparison x2) (Comparison y2) = equal_comparison_op x2 y2;
equal_mnemonic (Arithmetic x1) (Arithmetic y1) = equal_arith_op x1 y1;

test_mnemonic_to_opcode_entry :: Mnemonic -> Maybe (Opcode_entry_ext ());
test_mnemonic_to_opcode_entry m =
  find (\ entry -> equal_mnemonic (op entry) m)
    test_address_generator_all_opcodes;

nonstatic_opcode :: Mnemonic -> Bool;
nonstatic_opcode (StackOp Sstore) = True;
nonstatic_opcode (SystemOp Create) = True;
nonstatic_opcode (SystemOp Create2) = True;
nonstatic_opcode (SystemOp Selfdestruct) = True;
nonstatic_opcode (LogOp Log0) = True;
nonstatic_opcode (LogOp Log1) = True;
nonstatic_opcode (LogOp Log2) = True;
nonstatic_opcode (LogOp Log3) = True;
nonstatic_opcode (LogOp Log4) = True;
nonstatic_opcode (Arithmetic v) = False;
nonstatic_opcode (Comparison v) = False;
nonstatic_opcode (Bitwise v) = False;
nonstatic_opcode (EnvInfo v) = False;
nonstatic_opcode (BlockInfo v) = False;
nonstatic_opcode (StackOp Pop) = False;
nonstatic_opcode (StackOp Mload) = False;
nonstatic_opcode (StackOp Mstore) = False;
nonstatic_opcode (StackOp Mstore8) = False;
nonstatic_opcode (StackOp Msize) = False;
nonstatic_opcode (StackOp Mcopy) = False;
nonstatic_opcode (StackOp Sload) = False;
nonstatic_opcode (StackOp Pc) = False;
nonstatic_opcode (StackOp Gas) = False;
nonstatic_opcode (StackOp Tload) = False;
nonstatic_opcode (StackOp Tstore) = False;
nonstatic_opcode (PushOp v) = False;
nonstatic_opcode (DupOp v) = False;
nonstatic_opcode (SwapOp v) = False;
nonstatic_opcode (SystemOp Calla) = False;
nonstatic_opcode (SystemOp Callcode) = False;
nonstatic_opcode (SystemOp Return) = False;
nonstatic_opcode (SystemOp Delegatecall) = False;
nonstatic_opcode (SystemOp Staticcall) = False;
nonstatic_opcode (SystemOp Revert) = False;
nonstatic_opcode (SystemOp Invalid) = False;
nonstatic_opcode (ControlFlow v) = False;

fn :: forall a.
        Opcode_entry_ext a -> Evm_env_ext () -> Evm_state_ext () -> Exec_result;
fn (Opcode_entry_ext hex op fn more) = fn;

pUSH_op ::
  Push_size ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Evm_env_ext () -> Evm_state_ext () -> Exec_result;
pUSH_op sz x env sigma =
  consume_gas (PushOp (Push sz x)) env sigma
    (\ sigmaa -> safe_stack_update (cast x : stack sigmaa) sigmaa);

test_execute_mnemonic ::
  Mnemonic -> Evm_env_ext () -> Evm_state_ext () -> Exec_result;
test_execute_mnemonic (PushOp (Push sz x)) env sigma = pUSH_op sz x env sigma;
test_execute_mnemonic (Arithmetic v) env sigma =
  (if nonstatic_opcode (Arithmetic v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (Arithmetic v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (Comparison v) env sigma =
  (if nonstatic_opcode (Comparison v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (Comparison v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (Bitwise v) env sigma =
  (if nonstatic_opcode (Bitwise v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (Bitwise v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (EnvInfo v) env sigma =
  (if nonstatic_opcode (EnvInfo v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (EnvInfo v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (BlockInfo v) env sigma =
  (if nonstatic_opcode (BlockInfo v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (BlockInfo v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (StackOp v) env sigma =
  (if nonstatic_opcode (StackOp v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (StackOp v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (PushOp Push0) env sigma =
  (if nonstatic_opcode (PushOp Push0) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (PushOp Push0) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (DupOp v) env sigma =
  (if nonstatic_opcode (DupOp v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (DupOp v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (SwapOp v) env sigma =
  (if nonstatic_opcode (SwapOp v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (SwapOp v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (LogOp v) env sigma =
  (if nonstatic_opcode (LogOp v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (LogOp v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (SystemOp v) env sigma =
  (if nonstatic_opcode (SystemOp v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (SystemOp v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));
test_execute_mnemonic (ControlFlow v) env sigma =
  (if nonstatic_opcode (ControlFlow v) && static_call env
    then CallExit (error_update (\ _ -> True) sigma)
    else (case test_mnemonic_to_opcode_entry (ControlFlow v) of {
           Nothing -> CallExit (error_update (\ _ -> True) sigma);
           Just entry -> fn entry env sigma;
         }));

test_step :: Evm_env_ext () -> Evm_state_ext () -> Exec_result;
test_step env sigma =
  let {
    current_code = get_current_code env sigma;
    pca = pc sigma;
  } in (if less_eq_nat (length current_code) pca
         then CallExit (halted_update (\ _ -> True) sigma)
         else (case test_evm_get_current_instruction env sigma of {
                Nothing -> CallExit (error_update (\ _ -> True) sigma);
                Just instr ->
                  let {
                    opcode_byte = sub current_code pca;
                    instr_byte_size = instruction_byte_size opcode_byte;
                  } in (case test_execute_mnemonic instr env sigma of {
                         Continue sigmaa ->
                           (if halted sigmaa || errora sigmaa
                             then CallExit sigmaa
                             else (if opcode_modifies_pc instr
                                    then Continue sigmaa
                                    else Continue
   (pc_update (\ _ -> plus_nat (pc sigma) instr_byte_size) sigmaa)));
                         CallExit a -> CallExit a;
                         Call a b c -> Call a b c;
                       });
              }));

test_exec_loop ::
  Evm_env_ext () -> Evm_state_ext () -> [Call_frame_ext ()] -> Evm_state_ext ();
test_exec_loop env sigma call_stack =
  (if halted sigma || errora sigma then sigma
    else (case test_step env sigma of {
           Continue sigmaa -> test_exec_loop env sigmaa call_stack;
           CallExit exit_state ->
             (case call_stack of {
               [] -> top_level_cleanup env exit_state;
               frame : rest_stack ->
                 let {
                   success = not (errora exit_state);
                   restored_state =
                     test_restore_caller_state (saved_state frame) frame
                       exit_state success;
                 } in test_exec_loop (saved_env frame) restored_state
                        rest_stack;
             });
           Call new_env new_state frame ->
             test_exec_loop new_env new_state (frame : call_stack);
         }));

make_accounts ::
  Evm_state_ext () ->
    [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))] ->
      [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))] ->
        [Maybe (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1)))))] ->
          [[(Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))),
              Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0
     (Bit0 (Bit0 (Bit0 Num1)))))))))]] ->
            [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0
    (Bit0 (Bit0 (Bit0 Num1))))))))] ->
              Evm_state_ext ();
make_accounts sigma [] [] [] [] [] = sigma;
make_accounts sigma (a : asa) (b : bs) (c : cs) (s : ss) (n : ns) =
  let {
    sigma_1 =
      set_account sigma a
        (nonce_update (\ _ -> n)
          (code_update (\ _ -> c) (balance_update (\ _ -> b) empty_account)));
    sigma_2 =
      fold (\ (slot, val) sigma_acc -> set_storage_slot sigma_acc a slot val) s
        sigma_1;
  } in make_accounts sigma_2 asa bs cs ss ns;
make_accounts sigma (v : va) [] uw ux uy = sigma;
make_accounts sigma (v : va) uv [] ux uy = sigma;
make_accounts sigma (v : va) uv uw [] uy = sigma;
make_accounts sigma (v : va) uv uw ux [] = sigma;
make_accounts sigma [] (v : va) uw ux uy = sigma;
make_accounts sigma uu (v : va) [] ux uy = sigma;
make_accounts sigma uu (v : va) uw [] uy = sigma;
make_accounts sigma uu (v : va) uw ux [] = sigma;
make_accounts sigma [] uv (v : va) ux uy = sigma;
make_accounts sigma uu [] (v : va) ux uy = sigma;
make_accounts sigma uu uv (v : va) [] uy = sigma;
make_accounts sigma uu uv (v : va) ux [] = sigma;
make_accounts sigma [] uv uw (v : va) uy = sigma;
make_accounts sigma uu [] uw (v : va) uy = sigma;
make_accounts sigma uu uv [] (v : va) uy = sigma;
make_accounts sigma uu uv uw (v : va) [] = sigma;
make_accounts sigma [] uv uw ux (v : va) = sigma;
make_accounts sigma uu [] uw ux (v : va) = sigma;
make_accounts sigma uu uv [] ux (v : va) = sigma;
make_accounts sigma uu uv uw [] (v : va) = sigma;

empty_state :: Evm_state_ext ();
empty_state =
  Evm_state_ext [] fmempty zero_nat emptya bot_set bot_fset zero_nat zero_nat []
    [] False False False zero_nat zero_nat bot_fset bot_fset ();

empty_env :: Evm_env_ext ();
empty_env =
  Evm_env_ext zero_word zero_word zero_word zero_word zero_word [] False
    zero_word zero_word CANCUN zero_word zero_word zero_word zero_word zero_word
    zero_word (\ _ -> emptya) (\ _ -> Nothing) [] zero_word (gas empty_state)
    bot_set False (IArray.of_list []) ();

make_run ::
  [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))] ->
    [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))] ->
      [Maybe (IArray.IArray (Word (Bit0 (Bit0 (Bit0 Num1)))))] ->
        [[(Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))),
            Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0
   (Bit0 (Bit0 (Bit0 Num1)))))))))]] ->
          [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))] ->
            Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
              Maybe (Word (Bit0 (Bit0 (Bit0
(Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))) ->
                Nat ->
                  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
                    Word (Bit0 (Bit0 (Bit0 (Bit0
     (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
                      Word (Bit0 (Bit0 (Bit0
 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
                        Word (Bit0 (Bit0 (Bit0
   (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
                          Word (Bit0 (Bit0 (Bit0
     (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
                            Word (Bit0 (Bit0
 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
                              Word (Bit0 (Bit0
   (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
                                Word (Bit0 (Bit0
     (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
                                  [Word (Bit0 (Bit0 (Bit0 Num1)))] ->
                                    [(Word
(Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))),
                                       [Word
  (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))])] ->
                                      (Evm_state_ext (), Nat);
make_run addrs bals codes storages nonces sender_addr contract_addr_opt
  gas_allocated coinbase_addr timestamp_val number_val gas_limit_val
  base_fee_val prevrandao_val gas_price_val call_value_val call_data access_list
  = let {
      is_creation = is_none contract_addr_opt;
      al_cost = access_list_cost access_list;
      intrinsic = plus_nat (intrinsic_gas call_data is_creation) al_cost;
      available_gas = minus_nat gas_allocated intrinsic;
      sigma_0 = gas_update (\ _ -> available_gas) empty_state;
      sigma_A = make_accounts sigma_0 addrs bals codes storages nonces;
      sender = sender_addr;
      original_storage_fn = init_original_storage sigma_A;
      precompiled =
        inserta one_word
          (inserta (of_int (Int_of_integer (2 :: Integer)))
            (inserta (of_int (Int_of_integer (3 :: Integer)))
              (inserta (of_int (Int_of_integer (4 :: Integer)))
                (inserta (of_int (Int_of_integer (5 :: Integer)))
                  (inserta (of_int (Int_of_integer (6 :: Integer)))
                    (inserta (of_int (Int_of_integer (7 :: Integer)))
                      (inserta (of_int (Int_of_integer (8 :: Integer)))
                        (inserta (of_int (Int_of_integer (9 :: Integer)))
                          (inserta (of_int (Int_of_integer (10 :: Integer)))
                            bot_set)))))))));
    } in (case process_access_list access_list of {
           (al_addrs, al_keys) ->
             let {
               max_gas_cost = times_word gas_price_val (of_nat gas_allocated);
               total_deduction = plus_word max_gas_cost call_value_val;
               sender_account = get_account sigma_A sender;
               sender_balance = balancea sender_account;
               sender_balance_after = minus_word sender_balance total_deduction;
               sigma_Aa = set_balance sigma_A sender sender_balance_after;
               result =
                 (if is_creation
                   then let {
                          sender_nonce = nonce (get_account sigma_Aa sender);
                          new_contract_addr =
                            test_compute_create_addr sender sender_nonce;
                          sender_accounta = get_account sigma_Aa sender;
                          sigma_B =
                            set_account sigma_Aa sender
                              (nonce_update
                                (\ _ ->
                                  plus_word (nonce sender_accounta) one_word)
                                sender_accounta);
                          new_contract_account =
                            balance_update (\ _ -> call_value_val)
                              (nonce_update (\ _ -> one_word) empty_account);
                          sigma_C =
                            set_account sigma_B new_contract_addr
                              new_contract_account;
                          jumpdests =
                            compute_valid_jumpdests (IArray.of_list call_data);
                          env = executing_code_update
                                  (\ _ -> IArray.of_list call_data)
                                  (original_storage_update
                                    (\ _ -> original_storage_fn)
                                    (tx_creates_contract_update (\ _ -> True)
                                      (valid_jumpdests_update (\ _ -> jumpdests)
(initial_gas_update (\ _ -> gas_allocated)
  (call_data_update (\ _ -> [])
    (call_value_update (\ _ -> call_value_val)
      (gas_price_update (\ _ -> gas_price_val)
        (code_address_update (\ _ -> new_contract_addr)
          (current_address_update (\ _ -> new_contract_addr)
            (caller_address_update (\ _ -> sender)
              (origin_address_update (\ _ -> sender)
                (prevrandao_update (\ _ -> prevrandao_val)
                  (base_fee_update (\ _ -> base_fee_val)
                    (gas_limit_update (\ _ -> gas_limit_val)
                      (number_update (\ _ -> number_val)
                        (timestamp_update (\ _ -> timestamp_val)
                          (coinbase_update (\ _ -> coinbase_addr)
                            empty_env)))))))))))))))));
                          sigma_D = sigma_C;
                          sigma_D_warm =
                            accessed_storage_keys_update (\ _ -> al_keys)
                              (accessed_addresses_update
                                (\ _ ->
                                  sup_set
                                    (sup_set
                                      (inserta sender
(inserta new_contract_addr (inserta coinbase_addr bot_set)))
                                      precompiled)
                                    al_addrs)
                                sigma_D);
                          exec_result_raw = test_exec_loop env sigma_D_warm [];
                          exec_result =
                            (if errora exec_result_raw
                              then gas_update (\ _ -> zero_nat) exec_result_raw
                              else exec_result_raw);
                          return_data_bytes = return_data exec_result;
                          is_london_or_later =
                            less_eq_schedule LONDON (schedule env);
                          starts_with_ef =
                            not (null return_data_bytes) &&
                              equal_word (hd return_data_bytes)
                                (of_int (Int_of_integer (239 :: Integer)));
                          rejected_by_eip3541 =
                            is_london_or_later && starts_with_ef;
                          success =
                            not (errora exec_result) && not rejected_by_eip3541;
                          sigma_E =
                            (if success
                              then let {
                                     final_account =
                                       get_account exec_result
 new_contract_addr;
                                     deployed_account =
                                       code_update
 (\ _ -> Just (IArray.of_list (return_data exec_result))) final_account;
                                     sigma_with_code =
                                       set_account exec_result new_contract_addr
 deployed_account;
                                   } in sigma_with_code
                              else let {
                                     failed_contract =
                                       balance_update (\ _ -> zero_word)
 (nonce_update (\ _ -> one_word) empty_account);
                                     sigma_reverted =
                                       accounts_update (\ _ -> accounts sigma_C)
 exec_result;
                                     sender_accountb =
                                       get_account sigma_reverted sender;
                                     restored_sender =
                                       balance_update
 (\ _ -> plus_word (balancea sender_accountb) call_value_val) sender_accountb;
                                     sigma_sender_restored =
                                       set_account sigma_reverted sender
 restored_sender;
                                     sigma_with_failed =
                                       set_account sigma_sender_restored
 new_contract_addr failed_contract;
                                   } in sigma_with_failed);
                        } in sigma_E
                   else let {
                          contract = the contract_addr_opt;
                          sender_accounta = get_account sigma_Aa sender;
                          sigma_B =
                            set_account sigma_Aa sender
                              (nonce_update
                                (\ _ ->
                                  plus_word (nonce sender_accounta) one_word)
                                sender_accounta);
                          recipient_balance =
                            balancea (get_account sigma_B contract);
                          sigma_B_with_value =
                            set_balance sigma_B contract
                              (plus_word recipient_balance call_value_val);
                          sigma_B_warm =
                            accessed_storage_keys_update (\ _ -> al_keys)
                              (accessed_addresses_update
                                (\ _ ->
                                  sup_set
                                    (sup_set
                                      (inserta sender
(inserta contract (inserta coinbase_addr bot_set)))
                                      precompiled)
                                    al_addrs)
                                sigma_B_with_value);
                          contract_account = get_account sigma_B_warm contract;
                          contract_code = (case code contract_account of {
    Nothing -> IArray.of_list [];
    Just codea -> codea;
  });
                          jumpdests = compute_valid_jumpdests contract_code;
                          env = executing_code_update (\ _ -> contract_code)
                                  (original_storage_update
                                    (\ _ -> original_storage_fn)
                                    (tx_creates_contract_update (\ _ -> False)
                                      (valid_jumpdests_update (\ _ -> jumpdests)
(initial_gas_update (\ _ -> gas_allocated)
  (call_data_update (\ _ -> call_data)
    (call_value_update (\ _ -> call_value_val)
      (gas_price_update (\ _ -> gas_price_val)
        (code_address_update (\ _ -> contract)
          (current_address_update (\ _ -> contract)
            (caller_address_update (\ _ -> sender)
              (origin_address_update (\ _ -> sender)
                (prevrandao_update (\ _ -> prevrandao_val)
                  (base_fee_update (\ _ -> base_fee_val)
                    (gas_limit_update (\ _ -> gas_limit_val)
                      (number_update (\ _ -> number_val)
                        (timestamp_update (\ _ -> timestamp_val)
                          (coinbase_update (\ _ -> coinbase_addr)
                            empty_env)))))))))))))))));
                          exec_result = test_exec_loop env sigma_B_warm [];
                        } in (if errora exec_result
                               then let {
                                      sigma_reverted =
accounts_update (\ _ -> accounts sigma_B) exec_result;
                                      sender_accountb =
get_account sigma_reverted sender;
                                      restored_sender =
balance_update (\ _ -> plus_word (balancea sender_accountb) call_value_val)
  sender_accountb;
                                      sigma_final =
set_account sigma_reverted sender restored_sender;
                                    } in sigma_final
                               else exec_result));
             } in (result, intrinsic);
         });

has_error :: forall a. Evm_state_ext a -> Bool;
has_error sigma = errora sigma;

is_halted :: forall a. Evm_state_ext a -> Bool;
is_halted sigma = halted sigma;

int_to_word8 :: Int -> Word (Bit0 (Bit0 (Bit0 Num1)));
int_to_word8 w = of_int w;

word8_of_int :: Int -> Word (Bit0 (Bit0 (Bit0 Num1)));
word8_of_int x = of_int x;

word8_to_int :: Word (Bit0 (Bit0 (Bit0 Num1))) -> Int;
word8_to_int w = the_int w;

char_of_integer :: Integer -> Char;
char_of_integer k =
  Chr (if (0 :: Integer) <= k && k < (256 :: Integer) then k
        else modulo_integer k (256 :: Integer));

explode :: String -> [Char];
explode s = map char_of_integer (Str_Literal.asciisOfLiteral s);

get_nonce_int ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) -> Int;
get_nonce_int sigma addr = the_int (nonce (get_account sigma addr));

hex_byte_of_chars :: Char -> Char -> Word (Bit0 (Bit0 (Bit0 Num1)));
hex_byte_of_chars c1 c2 =
  of_nat
    (plus_nat (times_nat (hexread c1) (nat_of_integer (16 :: Integer)))
      (hexread c2));

debug_gas_info :: Evm_state_ext () -> (Nat, Nat);
debug_gas_info sigma = (gas sigma, gas_refund sigma);

get_call_depth :: forall a. Evm_state_ext a -> Nat;
get_call_depth sigma = call_depth sigma;

get_gas_refund :: forall a. Evm_state_ext a -> Nat;
get_gas_refund sigma = gas_refund sigma;

get_logs_count :: forall a. Evm_state_ext a -> Nat;
get_logs_count sigma = size_list (logs sigma);

get_stack_list :: forall a. Evm_state_ext a -> [Nat];
get_stack_list sigma = map (nat . the_int) (stack sigma);

int_to_word160 ::
  Int -> Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
int_to_word160 w = of_int w;

int_to_word256 ::
  Int -> Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))));
int_to_word256 w = of_int w;

word160_to_int ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) -> Int;
word160_to_int w = the_int w;

word160_to_nat ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) -> Nat;
word160_to_nat w = the_nat w;

word256_to_int ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) -> Int;
word256_to_int w = the_int w;

word256_to_nat ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) -> Nat;
word256_to_nat w = the_nat w;

hex_chars_to_bytesa ::
  [Char] ->
    [Word (Bit0 (Bit0 (Bit0 Num1)))] -> [Word (Bit0 (Bit0 (Bit0 Num1)))];
hex_chars_to_bytesa [] acc = reverse acc;
hex_chars_to_bytesa (c1 : c2 : cs) acc =
  hex_chars_to_bytesa cs (hex_byte_of_chars c1 c2 : acc);
hex_chars_to_bytesa [uu] acc = reverse acc;

hex_chars_to_bytes :: [Char] -> [Word (Bit0 (Bit0 (Bit0 Num1)))];
hex_chars_to_bytes cs = hex_chars_to_bytesa cs [];

get_balance_int ::
  Evm_state_ext () ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) -> Int;
get_balance_int sigma addr = the_int (balancea (get_account sigma addr));

debug_create_addr ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))));
debug_create_addr sender nonce = test_compute_create_addr sender nonce;

finalize_balances ::
  Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
    Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1))))))) ->
      Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
        Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1)))))))) ->
          Nat -> Nat -> Evm_state_ext () -> Evm_state_ext ();
finalize_balances sender coinbase_addr gas_price_val base_fee_val gas_allocated
  intrinsic result =
  let {
    gas_left = gas result;
    gas_used_so_far = minus_nat gas_allocated gas_left;
    refund_cap = divide_nat gas_used_so_far (nat_of_integer (5 :: Integer));
    actual_refund = min (gas_refund result) refund_cap;
    remaining_gas = plus_nat gas_left actual_refund;
    total_gas_used = minus_nat gas_allocated remaining_gas;
    priority_fee =
      (if less_word base_fee_val gas_price_val
        then minus_word gas_price_val base_fee_val else zero_word);
    coinbase_payment = times_word priority_fee (of_nat total_gas_used);
    coinbase_account = get_account result coinbase_addr;
    coinbase_new_balance =
      plus_word (balancea coinbase_account) coinbase_payment;
    result_with_coinbase =
      set_account result coinbase_addr
        (balance_update (\ _ -> coinbase_new_balance) coinbase_account);
    sender_refund = times_word gas_price_val (of_nat remaining_gas);
    sender_account = get_account result_with_coinbase sender;
    sender_new_balance = plus_word (balancea sender_account) sender_refund;
    result_final =
      set_account result_with_coinbase sender
        (balance_update (\ _ -> sender_new_balance) sender_account);
  } in gas_refund_update (\ _ -> zero_nat)
         (gas_update (\ _ -> remaining_gas) result_final);

stack_to_int_list :: Evm_state_ext () -> [Int];
stack_to_int_list sigma = map word256_to_int (stack sigma);

bytes_to_mnemonics :: [Word (Bit0 (Bit0 (Bit0 Num1)))] -> [Mnemonic];
bytes_to_mnemonics [] = [];
bytes_to_mnemonics (b : bs) =
  (if less_eq_word (of_int (Int_of_integer (96 :: Integer))) b &&
        less_eq_word b (of_int (Int_of_integer (127 :: Integer)))
    then let {
           n = the_nat (minus_word b (of_int (Int_of_integer (95 :: Integer))));
           val_bytes_raw = take n bs;
           padding =
             replicate (minus_nat n (size_list val_bytes_raw)) zero_word;
           val_bytes = val_bytes_raw ++ padding;
           rest = drop n bs;
           val = word_rcat val_bytes;
         } in PushOp (Push (mk_push_size n) val) : bytes_to_mnemonics rest
    else (case test_address_generator_byte_to_opcode b of {
           Nothing -> bytes_to_mnemonics bs;
           Just entry -> op entry : bytes_to_mnemonics bs;
         }));

get_accessed_slots ::
  Evm_state_ext () ->
    [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 Num1))))))))];
get_accessed_slots sigma =
  sorted_list_of_fset (fimage snd (accessed_storage_keys sigma));

get_return_data_size :: forall a. Evm_state_ext a -> Nat;
get_return_data_size sigma = size_list (return_data sigma);

test_str_to_mnemonics :: [Char] -> IArray.IArray Mnemonic;
test_str_to_mnemonics blah =
  IArray.of_list (bytes_to_mnemonics (hex_chars_to_bytes blah));

get_accessed_addresses ::
  Evm_state_ext () ->
    [Word (Bit0 (Bit0 (Bit0 (Bit0 (Bit0 (Bit1 (Bit0 Num1)))))))];
get_accessed_addresses sigma =
  sorted_list_of_fset (fimage fst (accessed_storage_keys sigma));

}
