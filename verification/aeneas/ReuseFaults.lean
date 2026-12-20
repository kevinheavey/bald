import Claims
import Patch

/-! Run both extracted programs without relying on a correctness theorem.
Keep a Rust refusal distinct from an Aeneas error or divergence. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Reuse

def sequence (qs : List (Std.U64 × Std.U64)) : Option (List Bool × List (Nat × Nat)) :=
  let run := do
    let m ← claims.empty
    qs.foldlM (fun (answers,m) (a,n) => do
      let (answer,m) ← claims.Claimed.claim m a n
      ok (answers ++ [answer.isSome],m)) (([] : List Bool),m)
  match run.match with
  | .ok (answers,m) => some (answers,m.entries.map fun (a,b) => (a.val,b.val))
  | _ => none

def WAS4 := sequence [(18446744073709551615#u64,0#u64)]

def WAS4.bound := sequence [(10#u64,2#u64),(7#u64,3#u64)]

def WAS4.insert := sequence [(10#u64,2#u64),(11#u64,0#u64)]

def probe (count kind offset : Std.U8) (size : Nat) (limit : size ≤ 21 := by decide) : Option Bool :=
  let bytes := [10#u8] ++ List.replicate 17 0#u8 ++ [count] ++ List.replicate 7 0#u8 ++
    ([kind,offset] ++ List.replicate 19 0#u8).take size
  let input : Slice Std.U8 := .from bytes (by simp [bytes]; scalar_tac)
  match (patch.decode input).match with
  | .ok value => some value.isSome
  | _ => none

def WAS7 := probe 1#u8 2#u8 6#u8 21

def WAS7.count := probe 0#u8 0#u8 0#u8 21

def WAS7.tail := probe 0#u8 0#u8 0#u8 20

def WAS7.width := probe 1#u8 27#u8 3#u8 21

def WAS7.index : Option Nat :=
  let body : Slice Std.U8 := .from (List.replicate 10 0#u8) (by simp; scalar_tac)
  let rows : Slice patch.Reloc :=
    .from [⟨2#u8,4#usize,123#u32,(-1)#i64⟩] (by simp; scalar_tac)
  match (patch.encode body rows).match with
  | .ok bytes => bytes.val[35]?.map UScalar.val
  | _ => none

end Wasm.Reuse
open Wasm.Reuse
