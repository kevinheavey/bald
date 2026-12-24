import RelocScanX8664Imports

/-! What a relocation notes about data and a function of a shared library. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64_imports
namespace ImportNeedCases
set_option linter.unusedVariables false

instance : Foreign Unit := by constructor <;> exact Unit

instance : Calls Unit where
  function0 := fun _ _ => ok false
  function1 := fun _ _ => ok (.Err ())
  function2 := fun _ _ => ok ()

/-- An empty value of a field that no case reads. -/
macro "nothing" : tactic => `(tactic| first
  | exact false
  | exact Slice.new _
  | exact alloc.vec.Vec.new _
  | exact none
  | exact 0#u32
  | exact 0#usize
  | exact 0#u64
  | exact 0#u8
  | exact ()
  | exact ⟨[]⟩
  | exact default)

deriving instance Inhabited for bald_reloc_scan_x86_64_imports.bald_resolve_types.ProvideActivation
deriving instance Inhabited for bald_reloc_scan_x86_64_imports.bald_resolve_types.LostCopy

/-- A definition of data (type 1) in a library -/
def data : bald_resolve_types.Global := by
  constructor
  case «def» => exact .Dynamic 1#u32 1#u8 0#u64 false
  all_goals nothing

def resolution : bald_resolve_types.Resolution := by
  constructor
  case globals => exact alloc.vec.Vec.from [data] (by simp; scalar_tac)
  case shards => exact ⟨alloc.vec.Vec.new _,none⟩
  all_goals nothing

def common : bald_reloc_scan.ScanCommonInputs := by
  constructor
  case resolution => exact resolution
  case preemptible => exact .Dense (Slice.new _)
  all_goals nothing

def file : bald_reloc_scan_loop.FileCx := by
  constructor
  case common => exact common
  case obj => constructor <;> nothing
  all_goals nothing

def demands : bald_reloc_scan_loop.demands.Demands := by constructor <;> nothing
def options : bald_reloc_scan.X86ScanOptions := by constructor <;> nothing

/-- The kinds that one relocation of this type notes, as Rust numbers them: 1 a fixed address, 5 a word that the loader fills. -/
def kinds (r : Result (core.result.Result Std.Usize anyhow.Error × bald_reloc_scan_loop.demands.Demands)) : Option (List Int) := match r.match with
  | .ok (.Ok _,d) => some (d.imports.val.map fun x => (Discriminant.read_discriminant x.2 : Std.Isize).val)
  | _ => none

def site (t : Std.U32) : Full := ⟨file,⟨0#u64,0#u64,0#i64⟩,t,0#usize,some 0#u32,9#u8⟩
def text (writes : Bool) : X86Section := ⟨Slice.new _,true,writes⟩

/-- A 64-bit address in read-only and in writable data, on both paths -/
def ImportWord := [false,true].map fun writes => kinds (import_need options 96#u8 (site 1#u32) 0#u32 (text writes) demands ⟨0#u32,0#u32⟩)
def ImportFull := [false,true].map fun writes => kinds (full_need (site 1#u32) 0#u32 (text writes) demands ⟨0#u32,0#u32⟩)
/-- A repeat, and another symbol -/
def ImportRepeat := match (do
    let d ← bald_reloc_scan_loop.demands.Demands.import {demands with filter := some (Array.repeat 128#usize 18446744073709551615#u64)} 0#u32 .Got
    let d ← bald_reloc_scan_loop.demands.Demands.import d 0#u32 .Got
    bald_reloc_scan_loop.demands.Demands.import d 1#u32 .Got).match with
  | .ok d => some d.imports.val.length
  | _ => none

/-- The same symbol, which a file needs, in a shared library -/
def library : Full := { site 13#u32 with cx := { file with
  shared := true
  common := { common with shared := true, pic := true, resolution := { resolution with globals := alloc.vec.Vec.from [{ data with strong := 1#u32 }] (by simp; scalar_tac) } } } }
/-- A 64-bit address in a shared library, and a 16-bit distance, which is refused (`none`) -/
def ImportPointer := kinds (import_need options 32#u8 { library with rtype := 1#u32 } 0#u32 (text true) demands ⟨0#u32,0#u32⟩)
def ImportRefuse := kinds (import_need options 16#u8 library 0#u32 (text true) demands ⟨0#u32,0#u32⟩)

end ImportNeedCases
