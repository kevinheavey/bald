import ArgsBuildId

/-! Digits and styles that GNU ld and LLD read differently. -/
open Aeneas Aeneas.Std Result bald_args_build_id
namespace BuildIdCases

/-- A system without random bytes. -/
instance : Foreign Unit := ⟨Unit,fun s => ok (.Err (),s)⟩

/-- The bytes, or the length of a hash, a flag and a tag for the rest. -/
def choice (style : Str) (lld : Bool) : Option (Nat × List Nat) :=
  let run : Result (Selection (σ := Unit)) := Selection.apply .IgnoredStyle (.Style style) lld
  match run.match with
  | .ok .Disabled => some (0,[])
  | .ok .IgnoredStyle => some (1,[])
  | .ok (.Selected (.Hash .Fast)) => some (8,[])
  | .ok (.Selected (.Hash .Md5)) => some (16,[])
  | .ok (.Selected (.Hash .Sha1)) => some (20,[])
  | .ok (.Selected (.Hash .Sha256)) => some (32,[])
  | .ok (.Selected (.Hex b)) => some (2,b.val.map (·.val))
  | .ok .Random => some (3,[])
  | .ok (.Invalid (.Unknown s)) => some (4,s.val.map (·.val))
  | .ok (.Invalid (.InvalidHex s)) => some (5,s.val.map (·.val))
  | _ => none

def BuildIdOdd := (choice (toStr "0xabc") true,choice (toStr "0xabc") false)
def BuildIdSeparated := (choice (toStr "0xab:cd") false,choice (toStr "0xab:cd") true)
def BuildIdSplit := choice (toStr "0xa-b") false
def BuildIdNoBytes := (choice (toStr "0x") false,choice (toStr "0x") true)
def BuildIdUnknown := (choice (toStr "bad") false,choice (toStr "bad") true)
def BuildIdXx := choice (toStr "xx") false
def BuildIdRandom := choice (toStr "uuid") true
def BuildIdEntropy :=
  let run : Result (core.result.Result (Option bald_args_elf.BuildId) (StyleError (σ := Unit))) := Selection.resolve .Random
  match run.match with
  | .ok (.Err (.Entropy _)) => true
  | _ => false

end BuildIdCases
