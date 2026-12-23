import RelocScanX8664

/-! The scan of a single TLS access in a small file. Every name is
`__tls_get_addr`, and errors are `none`. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace ScanCases
set_option linter.unusedVariables false

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 := Unit
  type18 := Unit
instance : Calls Unit where
  function0 := fun _ _ e => ok (.Err e)
  function1 := fun _ => ok "type"
  function2 := fun s _ => ok s
  function3 := fun _ _ => ok false
  function4 := fun _ _ => fail .panic
  function5 := fun _ _ => ok ()
  function6 := fun _ _ _ _ => fail .panic
  function7 := fun _ _ _ => fail .panic
  function8 := fun d _ => ok d
  function9 := fun _ _ => ok ()
  function10 := fun _ _ _ _ _ => fail .panic
  function11 := fun _ => fail .panic
  function12 := fun _ _ _ _ _ _ => fail .panic

/-- An empty value of a field that no case reads. -/
macro "nothing" : tactic => `(tactic| first
  | exact false
  | exact Slice.new _
  | exact alloc.vec.Vec.new _
  | exact none
  | exact 0#u32
  | exact 0#usize
  | exact 0#u64
  | exact ()
  | exact ⟨[]⟩
  | exact default)

deriving instance Inhabited for bald_resolve_types.ProvideActivation

def bytes (l : List Std.U8) (h : l.length ≤ Usize.max := by scalar_tac) : Slice Std.U8 := Slice.from l h

def object : bald_input_types.ObjectFile := by
  constructor
  case symbols => exact Slice.from [⟨0#u32,6#u8,0#u8,0#u16,0#u64,0#u64⟩] (by scalar_tac)
  case strtab => exact bytes [95#u8,95#u8,116#u8,108#u8,115#u8,95#u8,103#u8,101#u8,116#u8,95#u8,97#u8,100#u8,100#u8,114#u8]
  all_goals nothing

def names : bald_resolve_types.Resolution := by
  constructor
  case shards => exact ⟨alloc.vec.Vec.new _,none⟩
  all_goals nothing

def common : bald_reloc_scan.ScanCommonInputs := by
  constructor
  case resolution => exact names
  case preemptible => exact .Dense (Slice.new _)
  all_goals nothing

def file : bald_reloc_scan_loop.FileCx := by
  constructor
  case common => exact common
  case obj => exact object
  all_goals nothing

def demands : bald_reloc_scan_loop.demands.Demands := by constructor <;> nothing
def options : bald_reloc_scan.X86ScanOptions := by constructor <;> nothing
def linker : X86 := ⟨(),options,Array.repeat 256#usize 0#u8⟩

/-- The rows consumed and slots asked for by the first relocation, which has a full class. -/
def scan (code : List Std.U8) (rows : List bald_elf_abi.Rela) (h : code.length ≤ Usize.max := by scalar_tac)
    (k : rows.length ≤ Usize.max := by scalar_tac) : Option (Nat × Nat) :=
  match rows.head? with
  | none => none
  | some r => match (X86.site linker 9#u8 ⟨file,1#usize,.Full (Slice.from rows k),0#usize,r,true⟩ ⟨Slice.from code h,true,false⟩ demands).match with
    | .ok (.Ok n,d) => some (n.val,d.got.val.length)
    | _ => none

def row (offset : Std.U64) (code : Nat) (addend : Std.I64) : bald_elf_abi.Rela := ⟨offset,⟨BitVec.ofNat 64 code⟩,addend⟩

/-- `lea x@tlsld(%rip),%rdi; call __tls_get_addr` -/
def ScanCall := scan [0x48#u8,0x8d#u8,0x3d#u8,0#u8,0#u8,0#u8,0#u8,0xe8#u8,0#u8,0#u8,0#u8,0#u8] [row 3#u64 20 (-4)#i64,row 8#u64 4 (-4)#i64]
/-- `lea x@tlsdesc(%rip),%rax` -/
def ScanDescriptor := scan [0x48#u8,0x8d#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8] [row 3#u64 34 (-4)#i64]

def found (r : Result Bool) : Option Bool := match r.match with | .ok b => some b | _ => none

/-- `lea x@tlsdesc(%rip),%r16`, and a jump that ends in the same bytes. -/
def ScanJump := [0x48#u8,0x88#u8].map fun prefix_ =>
  found (bald_reloc_scan.tlsdesc_relaxable (bytes [0xd5#u8,prefix_,0x8d#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8]) 4#u64 true false)
/-- `mov x@gottpoff(%rip),%rax` and the same with the register as a base -/
def ScanLoad := [0x05#u8,0x00#u8].map fun mode =>
  found (do let r ← bald_reloc_scan.gottpoff_relaxable 22#u32 (bytes [0x48#u8,0x8b#u8,mode,0#u8,0#u8,0#u8,0#u8]) 3#u64; ok r.isSome)
/-- `add x@gottpoff(%rip),%rax,%rcx`, and without the bit for the new destination -/
def ScanAdd := [0x10#u8,0x00#u8].map fun third =>
  found (do
    let r ← bald_x86_got_relax.evex_gottpoff_add
      (bytes [0x62#u8,0xf4#u8,0xf4#u8,third,0x03#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8]) 6#u64 (-4)#i64
    ok r.isSome)
/-- The general-dynamic sequence with and without its first byte -/
def ScanPrefix := [0x66#u8,0x90#u8].map fun first =>
  found (do
    let r ← bald_reloc_scan.tlsgd_form (bytes [first,0x48#u8,0x8d#u8,0x3d#u8,0#u8,0#u8,0#u8,0#u8,0x66#u8,0x66#u8,0x48#u8,0xe8#u8,
      0#u8,0#u8,0#u8,0#u8]) 4#u64 false
    ok r.isSome)
/-- A local-dynamic call whose last byte is missing -/
def ScanCut := found (do
  let r ← bald_reloc_scan.tlsld_form (bytes [0x48#u8,0x8d#u8,0x3d#u8,0#u8,0#u8,0#u8,0#u8,0xe8#u8,0#u8,0#u8,0#u8]) 3#u64
  ok r.isSome)

end ScanCases
