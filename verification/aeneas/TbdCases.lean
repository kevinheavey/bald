import MachoTbdLines

/-! Read short text stubs. -/
open Aeneas Aeneas.Std Result
open bald_macho_tbd_lines
namespace TbdCases

/-- All versions are 1.0. -/
instance : Foreign Unit where
  function0 _ := ok (.Ok 65536#u32)

/-- Every name is wanted. -/
def all : Keep Unit := { keep := fun _ _ => ok true, runtime := fun _ => ok true }

def text (v : List Std.U8) : String := String.ofList (v.map fun b => Char.ofNat b.val)

def stub (t : String) (h : t.toByteArray.size ≤ 4294967295 := by decide +kernel) : Option (List String × List String × Nat) :=
  match (bald_macho_tbd_lines.read all (toStr t (h.trans (by rw [U32.max_eq]))) { cpu := toStr "arm64", platform := toStr "macos", implicit := false } ()).match with
  | .ok (.Ok s) => some (s.lists.exports.val.map fun n => text n.val,s.lists.weak_exports.val.map fun n => text n.val,s.libraries.val.length)
  | _ => none

def four := "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /a\nexports:\n  - targets: [ x86_64-macos ]\n    symbols: [ _x ]\n  - targets: [ arm64-macos ]\n    symbols: [ _a , _b ]\n    weak-symbols: [ _w ]\n...\n"

/-- One of the names has a space after it. -/
def TbdTrim := stub four
end TbdCases
