theory Utils
imports Main "HOL-Library.Word" Word_Lib.Rsplit Word_Lib.More_Word_Operations
begin

(* hex to decimal *)

fun hexread :: "char \<Rightarrow> nat" where
  "hexread c =
    (let n = nat (of_char c) in
     if n \<le> 57 then n - 48      \<comment>\<open> '0'-'9' \<close>
     else if n \<le> 70 then n - 55 \<comment>\<open> 'A'-'F' \<close>
     else n - 87)"              \<comment>\<open> 'a'-'f' \<close>

fun hex_byte_of_chars :: "char \<Rightarrow> char \<Rightarrow> 8 word" where
  "hex_byte_of_chars c1 c2 =
     word_of_nat ((hexread c1) * 16 + hexread c2)"

fun hex_chars_to_bytes' :: "char list \<Rightarrow> 8 word list \<Rightarrow> 8 word list" where
  "hex_chars_to_bytes' [] acc = rev acc"
| "hex_chars_to_bytes' (c1 # c2 # cs) acc =
     hex_chars_to_bytes' cs (hex_byte_of_chars c1 c2 # acc)"
| "hex_chars_to_bytes' [_] acc = rev acc"  (* odd number of chars *)

definition hex_chars_to_bytes :: "char list \<Rightarrow> 8 word list" where
  "hex_chars_to_bytes cs = hex_chars_to_bytes' cs []"


fun word_to_bytes :: "'a::len word \<Rightarrow> 8 word list" where
  "word_to_bytes w = (
    let n = LENGTH('a) div 8 in
    map (\<lambda>i. ucast (w >> (8 * (n - 1 - i)))) [0..<n]
  )"

fun bytes_to_word :: "8 word list \<Rightarrow> 'a::len word" where
  "bytes_to_word [] = 0"
| "bytes_to_word bs =
    foldr (\<lambda>b acc. (ucast b) + (acc << 8)) bs 0"

fun val_to_bytes :: "256 word \<Rightarrow> nat \<Rightarrow> 8 word list" where
  "val_to_bytes _ 0 = []" |
  "val_to_bytes v n =
    val_to_bytes (v div 256) (n - 1) @ [ucast (v mod 256)]"

fun combine_bytes :: "8 word list \<Rightarrow> 256 word" where
  "combine_bytes [] = 0" |
  "combine_bytes (b # bs) = (ucast b) * (256 ^ length bs) + combine_bytes bs"

fun word256_to_nat :: "256 word \<Rightarrow> nat" where
  "word256_to_nat w = unat w"

fun word160_to_nat :: "160 word \<Rightarrow> nat" where
  "word160_to_nat w = unat w"

fun word256_to_int :: "256 word \<Rightarrow> int" where
  "word256_to_int w = uint w"

fun word160_to_int :: "160 word \<Rightarrow> int" where
  "word160_to_int w = uint w"

fun int_to_word160 :: "int \<Rightarrow> 160 word" where
  "int_to_word160 w = of_int w"

fun int_to_word256 :: "int \<Rightarrow> 256 word" where
  "int_to_word256 w = of_int w"

fun word8_to_int :: "8 word \<Rightarrow> int" where
  "word8_to_int w = uint w"

fun int_to_word8 :: "int \<Rightarrow> 8 word" where
  "int_to_word8 w = of_int w"

fun byte_length :: "256 word \<Rightarrow> nat" where
  "byte_length w = (if w = 0 then 0 else
    (256 - word_clz w + 7) div 8)"

(* for codecopy_op and extcodehash_op *)
fun word_rsplit_n :: "nat \<Rightarrow> 256 word \<Rightarrow> 8 word list" where
  "word_rsplit_n n w = take n (word_rsplit w @ replicate n 0)"


fun be_encode :: "nat \<Rightarrow> 8 word list" where
  "be_encode 0 = []"
| "be_encode n = be_encode (n div 256) @ [word_of_nat (n mod 256)]"

fun rlp_encode_item :: "8 word list \<Rightarrow> 8 word list" where
  "rlp_encode_item [] = [0x80]"
| "rlp_encode_item [b] =
    (if unat b \<le> 0x7f then [b]
     else [0x81, b])"
| "rlp_encode_item bs =
    (let n = length bs in
      if n \<le> 55
        then word_of_nat (0x80 + n) # bs
        else let l = be_encode n
             in word_of_nat (0xb7 + length l) # l @ bs)"

fun rlp_encode :: "8 word list list \<Rightarrow> 8 word list" where
  "rlp_encode items =
    (let payload = concat (map rlp_encode_item items);
         n       = length payload
     in if n \<le> 55
          then word_of_nat (0xc0 + n) # payload
          else let l = be_encode n
               in word_of_nat (0xf7 + length l) # l @ payload)"

end
