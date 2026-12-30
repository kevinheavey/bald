import WasmArchiveReplay
import WasmWinnerCases

/-! The numbers of some names that a command asks for. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_replay bald_wasm_archive_rounds.bald_wasm_names
namespace WasmAskedCases

instance : bald_wasm_archive_replay.Foreign Unit where
instance : bald_wasm_archive_replay.Calls Unit where

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h
def none_ : names.Names := ⟨.Single [],.new _⟩

/-- Files mention `main`, `f` and the destructors, in this order. The command asks for `f`, `g`, `main` and the destructors. -/
def small : Result (names.Names × alloc.vec.Vec Std.Usize) := do
  let (_,n) ← names.Names.intern_input none_ (toStr "main")
  let (_,n) ← names.Names.intern_input n (toStr "f")
  let (_,n) ← names.Names.intern_input n (toStr "__wasm_call_dtors")
  let ids ← asked n (slice ["f"]) (slice [toStr "g",toStr "main"]) none true
  ok (n,ids)

def numbers : Option (List Nat) := match small.match with | .ok (_,ids) => some (ids.val.map (·.val)) | _ => none
/-- Each number is noted, -/
def AskedNote := numbers
/-- and the destructors only if the link asks for them. -/
def AskedDtors := numbers
end WasmAskedCases
