(* Copyright 2016 Sami Mäkelä
 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at
   http://www.apache.org/licenses/LICENSE-2.0
 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
*)
(* Generated from https://github.com/mrsmkl/ethereum-lem
   and then cleaned up
*)
theory Keccak

imports
  Main
  Word_Lib.More_Word_Operations

begin



definition rotl64 :: "64 word \<Rightarrow> nat \<Rightarrow> 64 word" where
  "rotl64 x n = (word_rotl n x :: 64 word)"

definition keccak_bit63 :: "64 word" where
  "keccak_bit63 = ((word_of_int 1 :: 64 word) << 63)"

definition keccak_bit31 :: "64 word" where
  "keccak_bit31 = ((word_of_int 1 :: 64 word) << 31)"

definition keccak_bit15 :: "64 word" where
  "keccak_bit15 = ((word_of_int 1 :: 64 word) << 15)"

definition keccak_round_constants :: "(64 word) list" where
  "keccak_round_constants = [
    (word_of_int 1 :: 64 word),
    or (word_of_int 130 :: 64 word) keccak_bit15,
    or (or (word_of_int 138 :: 64 word) keccak_bit63) keccak_bit15,
    or (or (or (word_of_int 0 :: 64 word) keccak_bit63) keccak_bit31) keccak_bit15,
    or (word_of_int 139 :: 64 word) keccak_bit15,
    or (word_of_int 1 :: 64 word) keccak_bit31,
    or (or (or (word_of_int 129 :: 64 word) keccak_bit63) keccak_bit31) keccak_bit15,
    or (or (word_of_int 9 :: 64 word) keccak_bit63) keccak_bit15,
    (word_of_int 138 :: 64 word),
    (word_of_int 136 :: 64 word),
    or (or (word_of_int 9 :: 64 word) keccak_bit31) keccak_bit15,
    or (word_of_int 10 :: 64 word) keccak_bit31,
    or (or (word_of_int 139 :: 64 word) keccak_bit31) keccak_bit15,
    or (word_of_int 139 :: 64 word) keccak_bit63,
    or (or (word_of_int 137 :: 64 word) keccak_bit63) keccak_bit15,
    or (or (word_of_int 3 :: 64 word) keccak_bit63) keccak_bit15,
    or (or (word_of_int 2 :: 64 word) keccak_bit63) keccak_bit15,
    or (word_of_int 128 :: 64 word) keccak_bit63,
    or (word_of_int 10 :: 64 word) keccak_bit15,
    or (or (word_of_int 10 :: 64 word) keccak_bit63) keccak_bit31,
    or (or (or (word_of_int 129 :: 64 word) keccak_bit63) keccak_bit31) keccak_bit15,
    or (or (word_of_int 128 :: 64 word) keccak_bit63) keccak_bit15,
    or (word_of_int 1 :: 64 word) keccak_bit31,
    or (or (or (word_of_int 8 :: 64 word) keccak_bit63) keccak_bit31) keccak_bit15
  ]"

definition keccak_rotation_offsets :: "nat list" where
  "keccak_rotation_offsets = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
  ]"

definition keccak_lane_indices :: "nat list" where
  "keccak_lane_indices = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
  ]"


fun list_index :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
  "list_index [] _ = None"
| "list_index (h # t) 0 = Some h"
| "list_index (h # t) (Suc n) = list_index t n"

definition lane_get :: "(64 word) list \<Rightarrow> nat \<Rightarrow> 64 word" where
  "lane_get xs n = (case list_index xs n of
      Some x \<Rightarrow> x
    | None   \<Rightarrow> (word_of_int 0 :: 64 word))"

definition nat_get :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "nat_get xs n = (case list_index xs n of
      Some x \<Rightarrow> x
    | None   \<Rightarrow> 0)"

fun gen_list :: "(nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a list" where
  "gen_list f 0 = []"
| "gen_list f (Suc n) = gen_list f n @ [f n]"

definition lane_set :: "(64 word) list \<Rightarrow> nat \<Rightarrow> 64 word \<Rightarrow> (64 word) list" where
  "lane_set xs n w =
    (if length xs < n
     then (xs @ gen_list (\<lambda>_. word_of_int 0 :: 64 word) (length xs - n - 1)) @ [w]
     else (take n xs @ [w]) @ drop (n + 1) xs)"


definition theta_col :: "nat \<Rightarrow> (64 word) list \<Rightarrow> 64 word" where
  "theta_col i st =
    xor (xor (xor (xor
      (lane_get st i)
      (lane_get st (i + 5)))
      (lane_get st (i + 10)))
      (lane_get st (i + 15)))
      (lane_get st (i + 20))"

definition theta_mix :: "nat \<Rightarrow> (64 word) list \<Rightarrow> 64 word" where
  "theta_mix i bc =
    xor (lane_get bc ((i + 4) mod 5))
        (rotl64 (lane_get bc ((i + 1) mod 5)) 1)"

definition theta :: "(64 word) list \<Rightarrow> (64 word) list" where
  "theta st =
    (let bc = gen_list (\<lambda>i. theta_col i st) 5 in
     let t  = gen_list (\<lambda>i. theta_mix i bc) 5 in
     gen_list (\<lambda>ji. xor (lane_get st ji) (lane_get t (ji mod 5))) 25)"


definition rho_pi_step :: "64 word \<times> (64 word) list \<Rightarrow> nat \<Rightarrow> 64 word \<times> (64 word) list" where
  "rho_pi_step acc i =
    (let j   = nat_get keccak_lane_indices i in
     let tmp = lane_get (snd acc) j in
     (tmp, lane_set (snd acc) j (rotl64 (fst acc) (nat_get keccak_rotation_offsets i))))"

definition rho_pi_fold :: "nat \<Rightarrow> 64 word \<times> (64 word) list \<Rightarrow> 64 word \<times> (64 word) list" where
  "rho_pi_fold n acc = foldl rho_pi_step acc (gen_list (\<lambda>x. x) n)"

definition rho_pi :: "(64 word) list \<Rightarrow> (64 word) list" where
  "rho_pi st = snd (rho_pi_fold 24 (lane_get st 1, st))"


definition chi_row :: "(64 word) list \<Rightarrow> (64 word) list" where
  "chi_row row =
    gen_list (\<lambda>i.
      xor (lane_get row i)
          (and (not (lane_get row ((i + 1) mod 5)))
               (lane_get row ((i + 2) mod 5)))) 5"

definition filter_indexed :: "'a list \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> 'a list" where
  "filter_indexed xs P =
    map fst (filter (\<lambda>p. P (snd p)) (zip xs (gen_list (\<lambda>i. i) (length xs))))"

definition chi :: "(64 word) list \<Rightarrow> (64 word) list" where
  "chi st =
    concat (gen_list (\<lambda>j.
      chi_row (filter_indexed st (\<lambda>i. j * 5 \<le> i \<and> i \<le> j * 5 + 5))) 5)"


definition iota :: "nat \<Rightarrow> (64 word) list \<Rightarrow> (64 word) list" where
  "iota r st = lane_set st 0 (xor (lane_get st 0) (lane_get keccak_round_constants r))"

definition keccak_round :: "(64 word) list \<Rightarrow> nat \<Rightarrow> (64 word) list" where
  "keccak_round st r = iota r (chi (rho_pi (theta st)))"

definition keccak_num_rounds :: "nat" where
  "keccak_num_rounds = 24"


fun word8_split_aux :: "bool list \<Rightarrow> nat \<Rightarrow> (8 word) list" where
  "word8_split_aux _   0       = []"
| "word8_split_aux xs (Suc n)  = of_bl (take 8 xs) # word8_split_aux (drop 8 xs) n"

definition word64_from_bytes :: "(8 word) list \<Rightarrow> 64 word" where
  "word64_from_bytes bs = of_bl (concat (map to_bl bs))"

definition invert_endian :: "64 word \<Rightarrow> 64 word" where
  "invert_endian w = word64_from_bytes (rev (word_rsplit w))"

definition keccakf :: "(64 word) list \<Rightarrow> (64 word) list" where
  "keccakf st = foldl keccak_round st (gen_list (\<lambda>i. i) keccak_num_rounds)"


definition keccak_digest_bytes :: "nat" where
  "keccak_digest_bytes = 256 div 8"

definition keccak_rate :: "nat" where
  "keccak_rate = 200 - keccak_digest_bytes * 2"

definition word8_to_word64 :: "8 word \<Rightarrow> 64 word" where
  "word8_to_word64 w = word_of_int (uint w)"

definition absorb_byte :: "8 word \<Rightarrow> nat \<Rightarrow> (64 word) list \<Rightarrow> (64 word) list" where
  "absorb_byte b p st =
    lane_set st (p div 8)
      (xor (lane_get st (p div 8))
           ((word8_to_word64 b) << (8 * (p mod 8))))"

fun keccak_absorb :: "(8 word) list \<Rightarrow> nat \<Rightarrow> (64 word) list \<Rightarrow> nat \<times> (64 word) list" where
  "keccak_absorb []       pos st = (pos, st)"
| "keccak_absorb (b # bs) pos st =
    (if pos \<le> keccak_rate
     then keccak_absorb bs (pos + 1) (absorb_byte b pos st)
     else keccak_absorb bs 0 (keccakf (absorb_byte b pos st)))"

definition keccak_squeeze :: "nat \<Rightarrow> (64 word) list \<Rightarrow> (8 word) list" where
  "keccak_squeeze p st =
    (let st0 = absorb_byte (word_of_int 1 :: 8 word) p st in
     let st1 = absorb_byte (word_of_int 128 :: 8 word) (keccak_rate - 1) st0 in
     let st2 = take 4 (keccakf st1) in
     concat (map (\<lambda>w. rev (word_rsplit w)) st2))"

definition keccak_initial_state :: "(64 word) list" where
  "keccak_initial_state = gen_list (\<lambda>_. word_of_int 0 :: 64 word) 25"

definition keccak_initial_pos :: "nat" where
  "keccak_initial_pos = 0"

definition keccak_bytes :: "(8 word) list \<Rightarrow> (8 word) list" where
  "keccak_bytes input =
    (let mid = keccak_absorb input keccak_initial_pos keccak_initial_state in
     keccak_squeeze (fst mid) (snd mid))"

definition keccak :: "(8 word) list \<Rightarrow> 256 word" where
  "keccak input = Word.word_rcat (keccak_bytes input)"


end
