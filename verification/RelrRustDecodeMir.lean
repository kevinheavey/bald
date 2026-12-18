-- Standalone contract for the Lean 4.12 history proofs. See scripts/check-relr-aeneas.sh.
import RelrCodec

namespace Relr.RustDecode

abbrev Bitmap := Nat × Nat

-- Library contract for u64::trailing_zeros, including its result on zero.
def ctz : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % 2 = 1 then 0 else 1 + ctz n (x / 2)

-- Outer none means an assertion failed or a loop ran out of fuel.
-- Inner none is the Rust None. Discard local state at early returns.
def takeMir (cursor entry : Nat) : Option (Option (Nat × Bitmap)) :=
  if (63 * 8) < 2^64 then
    if (cursor + (63 * 8)) < 2^64 then
      if (1 < 64) then
        some (some ((cursor + (63 * 8)), (cursor, (entry >>> 1))))
      else
        none
    else
      some none
  else
    none

def nextMir (base bits : Nat) : Option (Option (Nat × Bitmap)) :=
  if (bits = 0) then
    some none
  else
    if 1 ≤ bits then
      if (8 * (ctz 64 bits)) < 2^64 then
        if (base + (8 * (ctz 64 bits))) < 2^64 then
          some (some ((base + (8 * (ctz 64 bits))), base, (bits &&& (bits - 1))))
        else
          none
      else
        none
    else
      none

def readMir (cursor : Option Nat) (word : Nat) : Option (Option (Nat × Bitmap)) :=
  if ((word &&& 1) ≠ 0) then
    if cursor.isSome then
      takeMir (cursor.getD 0) word
    else
      some none
  else
    if (word + 8) < 2^64 then
      some (some ((word + 8), (word, 1)))
    else
      some none

-- The inner loop exits with the accumulated vector when next returns
-- None. Each push appends one value. One final call tests for exhaustion.
def pushLoop : Nat → Bitmap → List Nat → Option (List Nat)
  | 0, _, _ => none
  | n+1, (base, bits), acc =>
    match nextMir base bits with
    | none => none
    | some none => some acc
    | some (some (value, rest)) => pushLoop n rest (acc ++ [value])

def wordsLoop : List Nat → Option Nat → List Nat → Option (Option (List Nat))
  | [], _, acc => some (some acc)
  | word :: ws, cursor, acc =>
    match readMir cursor word with
    | none => none
    | some none => some none
    | some (some (endPos, mask)) =>
      match pushLoop 64 mask acc with
      | none => none
      | some next => wordsLoop ws (some endPos) next

def decodeMir (bs : List Nat) : Option (Option (List Nat)) :=
  let n := bs.length / 8
  if bs.length % 8 = 0 then
    match readWords 8 false n bs with
    | [] => some (some [])
    | first :: tail =>
      match readMir none first with
      | none => none
      | some none => some none
      | some (some (endPos, bitmap)) =>
        if n * 8 < 2^64 then wordsLoop tail (some endPos) [bitmap.1]
        else none
  else some none

end Relr.RustDecode
