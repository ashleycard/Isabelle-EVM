theory Utils
imports EVM_State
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

value "hex_chars_to_bytes ''0x1a8451e600000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000003''"

value "hex_chars_to_bytes (''604260005260206000F3'')"

fun word_to_bytes :: "'a::len word \<Rightarrow> 8 word list" where
  "word_to_bytes w = (
    let n = LENGTH('a) div 8 in
    map (\<lambda>i. ucast (w >> (8 * (n - 1 - i)))) [0..<n]
  )"

end