import WasmArchive

/-! An archive member with a linking section. Others see the functions `f` and `g` and the variable `d`. The variable `v` is local, and one function is undefined. -/
open Aeneas Aeneas.Std Result bald_wasm_archive
namespace WasmScanCases

instance : Foreign Unit := ⟨⟩
instance : Calls Unit := by constructor <;> intros <;> first | exact ok (.Ok ()) | exact fail .panic

def bytes : Slice Std.U8 := .from [0#u8,97#u8,115#u8,109#u8,1#u8,0#u8,0#u8,0#u8,0#u8,167#u8,128#u8,128#u8,128#u8,0#u8,7#u8,108#u8,105#u8,110#u8,107#u8,105#u8,110#u8,103#u8,2#u8,8#u8,28#u8,5#u8,0#u8,0#u8,0#u8,1#u8,102#u8,1#u8,2#u8,1#u8,118#u8,0#u8,0#u8,4#u8,1#u8,0#u8,1#u8,100#u8,0#u8,0#u8,4#u8,0#u8,16#u8,0#u8,0#u8,0#u8,1#u8,1#u8,103#u8] (by simp; scalar_tac)

/-- The bytes of each name. -/
def names : Option (List (List Nat)) :=
  match (do let r ← archive.Lazy.read ("" : Str) bytes none; match r with | .Ok l => (do ok (some (← archive.Lazy.native_definitions l))) | .Err _ => ok none).match with
  | .ok (some l) => some (l.val.map fun s => s.val.map (·.val))
  | _ => none

def ScanLocal := names
def ScanUndefined := names
def ScanPart := names
def ScanHeader := names

end WasmScanCases
