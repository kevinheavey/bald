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

/-- Two libraries. The first passes the second on, and only Catalyst can use what the second has for it. -/
def two := "--- !tapi-tbd-v3\narchs: [ arm64 ]\nplatform: zippered\ninstall-name: /a\nexports:\n  - archs: [ arm64 ]\n    re-exports: [ /b ]\n    symbols: [ _a ]\n--- !tapi-tbd-v3\narchs: [ arm64 ]\nplatform: iosmac\ninstall-name: /b\nexports:\n  - archs: [ arm64 ]\n    symbols: [ _b ]\n...\n"
/-- The second library isn't for macOS. -/
def TbdPlatform := stub two

/-- The entry without targets is for all of them, the empty list for none. -/
def empty := "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /a\nexports:\n  - symbols: [ _a ]\n  - targets: [ ]\n    symbols: [ _b ]\n...\n"
def TbdTargets := stub empty

/-- The targets come after what they are for. -/
def late := "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /a\nexports:\n  - symbols: [ _a ]\n    targets: [ x86_64-macos ]\n...\n"
def TbdLate := stub late
/-- Two libraries of which each has a name. -/
def both := "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /a\nexports:\n  - symbols: [ _a ]\n--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: /b\nexports:\n  - symbols: [ _b ]\n...\n"
/-- Where their names start. -/
def TbdStarts : Option (List Nat) :=
  match (bald_macho_tbd_lines.read all (toStr both (by decide +kernel)) { cpu := toStr "arm64", platform := toStr "macos", implicit := false } ()).match with
  | .ok (.Ok s) => some (s.libraries.val.map (·.exports.val))
  | _ => none
end TbdCases
