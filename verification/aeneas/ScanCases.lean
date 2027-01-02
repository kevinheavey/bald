import RelocScanX8664
import ForeignFields

/-! The scan of a single TLS access in a small file. Every name is
`__tls_get_addr`, and errors are `none`. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace ScanCases
set_option linter.unusedVariables false

instance : Foreign Unit := { SharedTypes.units Unit with
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  -- A file has one section, and this is its place.
  type6 := Std.U32 }
/-- A 64-bit word with an absolute address -/
def word : bald_elf_abi.Rela := ⟨0#u64,1#u64,0#i64⟩

/-- A load through the GOT -/
def load : bald_elf_abi.Rela := ⟨0#u64,9#u64,0#i64⟩

instance : Calls Unit := by
  constructor
  foreign_fn anyhow.Error.Insts.AnyhowContextExtStdError.ext_context => fun _ e _ => ok e
  foreign_fn core.result.Result.Insts.AnyhowContext.with_context => fun _ _ _ r _ => ok (match r with | .Ok x => .Ok x | .Err _ => .Err ())
  foreign_fn bald_elf_error_policy.report => fun _ _ e => ok (.Err e)
  foreign_fn bald_elf_x86_64.rtype_name => fun _ => ok "type"
  foreign_fn bald_error.implementation.message => fun _ => ok ()
  foreign_fn bald_error.implementation.anyhow_context_message => fun e _ => ok e
  foreign_fn bald_layout_placement.ScanTargets.indices => fun _ => ok ⟨0#usize,1#usize⟩
  foreign_fn bald_layout_placement.ScanTargets.get => fun place _ => ok (some place)
  foreign_fn bald_layout_types.GlobalSet.contains => fun _ _ => ok false
  foreign_fn bald_reloc_scan.pic_error => fun _ _ _ _ _ => ok ()
  foreign_fn bald_reloc_scan.absolute_pc_error => fun _ _ _ _ => ok ()
  foreign_fn bald_reloc_scan.x86_errors.unsupported_relocation => fun _ _ => ok ()
  foreign_fn bald_reloc_scan_x86_64_imports.direct_binding_error => fun _ _ => ok ()
  foreign_fn bald_reloc_scan_x86_64_imports.refuse_direct => fun _ _ => ok (.Err ())
  foreign_fn bald_reloc_scan_x86_64_imports.unsupported_imported_tls => fun _ _ => ok ()
  foreign_fn fixed_target => fun _ => ok (.Ok ())
  all_goals intros; exact fail .panic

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

deriving instance Inhabited for bald_resolve_types.ProvideActivation
deriving instance Inhabited for bald_resolve_types.LostCopy
deriving instance Inhabited for bald_input_origin.Origin
instance : Inhabited bald_input_relocations.RelaTables := ⟨Slice.new _,Slice.new _,false,Slice.new _⟩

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

/-- The same file with one loaded section -/
def loaded : bald_reloc_scan_loop.FileCx := { file with obj := { object with sections := Slice.from [⟨0#u32,1#u32,6#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac) } }

def demands : bald_reloc_scan_loop.demands.Demands := by constructor <;> nothing
def options : bald_reloc_scan.X86ScanOptions := by constructor <;> nothing
/-- The classes of absolute words, of loads through the GOT and of the local-dynamic access -/
def linker : X86 := ⟨0#u32,options,Array.make 256#usize ((List.range 256).map fun i => if i = 1 then 99#u8 else if i = 9 ∨ i = 20 then 9#u8 else 0#u8) (by simp)⟩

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

/-- The absolute words that the loop finds behind an access and its call -/
def ScanAfter := match (bald_reloc_scan_loop.scan_relocations false X86.Insts.Bald_reloc_scan_loopRelocScanU8 linker loaded 0#usize
    (.Full (Slice.from [row 3#u64 20 (-4)#i64,row 8#u64 4 (-4)#i64,word] (by simp; scalar_tac))) true
    ⟨bytes [0x48#u8,0x8d#u8,0x3d#u8,0#u8,0#u8,0#u8,0#u8,0xe8#u8,0#u8,0#u8,0#u8,0#u8],true,false⟩ demands).match with
  | .ok (.Ok _,_,_,d) => some (d.absolute.val.map fun s : bald_input_types.SectionRelocationId => UScalar.val (ty := .U32) s.relocation)
  | _ => none

/-- Whether the slot of the load is noted, and how many absolute words, for a file with one section. The parser of `.eh_frame` notes no words at fixed addresses. -/
def visited (place : bald_layout_placement.ScanTargets) (output input : Std.U64) : Option (Bool × Nat) :=
  let cx := { file with
    common := { common with section_flags := Slice.from [output] (by simp; scalar_tac) }
    obj := { object with
      sections := Slice.from [⟨0#u32,1#u32,input,0#u64,0#u64,8#u64,0#u32,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac)
      data := Array.to_slice (Array.repeat 8#usize 0#u8)
      relas := ⟨Slice.from [1#u32] (by simp; scalar_tac),Slice.from [.Full (Slice.from [word,load] (by simp; scalar_tac))] (by simp; scalar_tac),false,.new _⟩ } }
  match (bald_reloc_scan_loop.scan_sections X86.Insts.Bald_reloc_scan_loopRelocScanU8 { linker with placements := place } cx place ⟨0#usize,1#usize⟩ demands).match with
  | .ok (.Ok _,_,d) => some (!d.got.val.isEmpty,d.absolute.val.length)
  | _ => none

/-- A dropped section, `.eh_frame`, a merged one, and one in the first output section -/
def ScanPlaces := [0#u32,1#u32,2#u32,4294967295#u32].map fun place => visited place 2#u64 2#u64
/-- An unloaded section in a loaded output section -/
def ScanUnloaded := visited 4294967295#u32 2#u64 0#u64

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

/-- The slot of a general-dynamic access in a shared library: 1 holds an offset from the thread pointer, 2 a module and an offset. -/
def ScanSlot := match (X86.site linker 9#u8 ⟨{ file with shared := true },1#usize,.Full (Slice.from [row 3#u64 19 (-4)#i64] (by simp; scalar_tac)),0#usize,
    row 3#u64 19 (-4)#i64,true⟩ ⟨Slice.new _,true,false⟩ demands).match with
  | .ok (.Ok _,d) => some (d.got.val.map fun e : bald_got_key.GotEntry => match e with | .TpOff _ => 1 | .TlsIndex _ => 2 | _ => 0)
  | _ => none
/-- The same access in an executable, to a symbol that the loader binds, before its call -/
def ScanLibrary := match (scan_tls_call { file with globals := Slice.from [0#u32] (by simp; scalar_tac), global_flags := Slice.from [1#u8] (by simp; scalar_tac) }
    (row 4#u64 19 (-4)#i64) ⟨bytes [0x66#u8,0x48#u8,0x8d#u8,0x3d#u8,0#u8,0#u8,0#u8,0#u8,0x66#u8,0x66#u8,0x48#u8,0xe8#u8,0#u8,0#u8,0#u8,0#u8],true,false⟩
    (some (row 12#u64 4 (-4)#i64)) demands ⟨0#u32,0#u32⟩).match with
  | .ok (.Ok _,d) => some (d.got.val.map fun e : bald_got_key.GotEntry => match e with | .TpOff _ => 1 | .TlsIndex _ => 2 | _ => 0)
  | _ => none
/-- Whether code may do without the slot of a symbol that the loader binds -/
def ScanKept := found (bald_reloc_scan.gotpcrel_relaxable (some 0#u8) ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩ false false)

/-! What a relocation notes about data and a function of a shared library -/

/-- A definition of data (type 1) in a library -/
def data : bald_resolve_types.Global := by
  constructor
  case «def» => exact .Dynamic 1#u32 1#u8 0#u64 false
  all_goals nothing

def defined : bald_resolve_types.Resolution := by
  constructor
  case globals => exact alloc.vec.Vec.from [data] (by simp; scalar_tac)
  case shards => exact ⟨alloc.vec.Vec.new _,none⟩
  all_goals nothing

def imported : bald_reloc_scan_loop.FileCx := { file with common := { common with resolution := defined } }

/-- The kinds that one relocation of this type notes, as Rust numbers them: 1 a fixed address, 5 a word that the loader fills. -/
def kinds (r : Result (core.result.Result Std.Usize anyhow.Error × bald_reloc_scan_loop.demands.Demands)) : Option (List Int) := match r.match with
  | .ok (.Ok _,d) => some (d.imports.val.map fun x => (Discriminant.read_discriminant x.2 : Std.Isize).val)
  | _ => none

def reference (t : Std.U32) : Full := ⟨imported,⟨0#u64,0#u64,0#i64⟩,t,0#usize,some 0#u32,9#u8⟩
def text (writes : Bool) : X86Section := ⟨Slice.new _,true,writes⟩

/-- A 64-bit address in read-only and in writable data, on both paths -/
def ImportWord := [false,true].map fun writes => kinds (import_need options 96#u8 (reference 1#u32) 0#u32 (text writes) demands ⟨0#u32,0#u32⟩)
def ImportFull := [false,true].map fun writes => kinds (full_need (reference 1#u32) 0#u32 (text writes) demands ⟨0#u32,0#u32⟩)
/-- A repeat, and another symbol -/
def ImportRepeat := match (do
    let d ← bald_reloc_scan_loop.demands.Demands.import {demands with filter := some (Array.repeat 128#usize 18446744073709551615#u64)} 0#u32 .Got
    let d ← bald_reloc_scan_loop.demands.Demands.import d 0#u32 .Got
    bald_reloc_scan_loop.demands.Demands.import d 1#u32 .Got).match with
  | .ok d => some d.imports.val.length
  | _ => none

/-- The same symbol, which a file needs, in a shared library -/
def library : Full := { reference 13#u32 with cx := { imported with
  shared := true
  common := { imported.common with shared := true, pic := true, resolution := { defined with globals := alloc.vec.Vec.from [{ data with strong := 1#u32 }] (by simp; scalar_tac) } } } }
/-- A 64-bit address in a shared library, and a 16-bit distance, which is refused (`none`) -/
def ImportPointer := kinds (import_need options 32#u8 { library with rtype := 1#u32 } 0#u32 (text true) demands ⟨0#u32,0#u32⟩)
def ImportRefuse := kinds (import_need options 16#u8 library 0#u32 (text true) demands ⟨0#u32,0#u32⟩)
/-- The use that a load from the GOT notes, and its slots -/
def ImportSlot := match (X86.site linker 9#u8 ⟨{ file with globals := Slice.from [0#u32] (by simp; scalar_tac), global_flags := Slice.from [1#u8] (by simp; scalar_tac) },1#usize,
    .Full (Slice.new _),0#usize,row 3#u64 9 (-4)#i64,true⟩ (text false) demands).match with
  | .ok (r,d) => (kinds (ok (r,d))).map fun uses => (uses,d.got.val.length)
  | _ => none
/-- What the loop notes for a 32-bit distance to the same data -/
def ImportLoop := match (bald_reloc_scan_loop.scan_relocations false X86.Insts.Bald_reloc_scan_loopRelocScanU8
    { linker with classes := Array.make 256#usize ((List.range 256).map fun i => if i = 2 then 145#u8 else 0#u8) (by simp) }
    { imported with obj := loaded.obj, globals := Slice.from [0#u32] (by simp; scalar_tac), global_flags := Slice.from [9#u8] (by simp; scalar_tac) } 0#usize
    (.Full (Slice.from [row 0#u64 2 0#i64] (by simp; scalar_tac))) true (text false) demands).match with
  | .ok (.Ok _,_,_,d) => kinds (ok (.Ok 0#usize,d))
  | _ => none
/-- The slots of `add x@GOTPCREL(%rip),%rax` and of the same `mov` in a shared library that defines `x` -/
def ScanOwn := [0x03#u8,0x8b#u8].map fun op => match (X86.site linker 9#u8
    ⟨{ file with shared := true, globals := Slice.from [0#u32] (by simp; scalar_tac), global_flags := Slice.from [6#u8] (by simp; scalar_tac) },1#usize,.Full (Slice.new _),0#usize,row 3#u64 42 (-4)#i64,true⟩
    ⟨bytes [0x48#u8,op,0x05#u8,0#u8,0#u8,0#u8,0#u8],true,false⟩ demands).match with
  | .ok (.Ok _,d) => some d.got.val.length
  | _ => none
/-- Whether a position-independent executable refuses a distance to a symbol of a section, and to an absolute one -/
def ScanLeaves := [6#u8,2#u8].map fun flags => found (X86.leaves_image { linker with options := { options with pie := true } }
  { reference 2#u32 with flags := flags })
/-- What code notes at fixed addresses about a weak name without a definition -/
def ImportZero := kinds (import_need options 16#u8 { reference 2#u32 with flags := 33#u8 } 0#u32 (text false) demands ⟨0#u32,0#u32⟩)
/-- What a word in read-only data notes about a library's data under `-z nocopyreloc` -/
def ImportBarred := kinds (import_need options 96#u8 { reference 1#u32 with cx := { imported with common := { imported.common with no_copy_reloc := true } } }
  0#u32 (text false) demands ⟨0#u32,0#u32⟩)
/-- What a 32-bit distance to a library's data notes: a copy in the data of an executable, and an error in the code of a shared library -/
def ImportFar := [kinds (import_need options 16#u8 { reference 2#u32 with cx := imported } 0#u32 (text true) demands ⟨0#u32,0#u32⟩),
  kinds (import_need options 16#u8 { library with rela := ⟨0#u64,2#u64,0#i64⟩, rtype := 2#u32 } 0#u32 (text false) demands ⟨0#u32,0#u32⟩)]
/-- A file whose only symbol is an IFUNC of its own -/
def resolver : bald_reloc_scan_loop.FileCx := { loaded with
  obj := { loaded.obj with e_machine := 62#u16, first_global := 1#usize, symbols := Slice.from [⟨0#u32,10#u8,0#u8,1#u16,0#u64,0#u64⟩] (by scalar_tac) } }
/-- The IFUNCs that a reference of this type notes, and those that need a PLT entry with their address -/
def indirect (pic : Bool) (t : Nat) := match (bald_reloc_scan_loop.scan_ifunc X86.Insts.Bald_reloc_scan_loopRelocScanU8 linker (if t = 1 then 99#u8 else 0#u8)
    ⟨{ resolver with common := { resolver.common with pic := pic } },0#usize,.Full (Slice.new _),0#usize,row 0#u64 t 0#i64,true⟩ demands).match with
  | .ok (.Ok _,d) => some (d.ifunc_targets.val.length,(d.canonical_ifuncs.map fun v : alloc.vec.Vec bald_got_key.GotTarget => v.val.length).getD 0)
  | _ => none
/-- A distance, a call and a word at fixed addresses, and a word of a position-independent image -/
def ScanIfunc := [indirect false 2,indirect false 4,indirect false 1]
def ScanInPlace := indirect true 1
/-- Whether the linker can change `mov x@GOTPCREL(%rip),%rax`, and the store with the same operand -/
def ScanChange := [0x8b#u8,0x89#u8].map fun op =>
  match (bald_x86_got_relax.classify_gotpcrel_for 9#u32 (bytes [0x48#u8,op,0x05#u8,0#u8,0#u8,0#u8,0#u8]) 3#u64 (-4)#i64 true false).match with
  | .ok .Slot => false
  | _ => true

/-- Whether the scan of `.eh_frame` looks at a batch whose only relocation names the last local symbol, and the first global one -/
def ScanBatch := [1#usize,0#usize].map fun first => found (bald_reloc_scan_eh_x86_64.batch_asks
  { file with obj := { object with first_global := first } } (.Full (Slice.from [row 0#u64 2 0#i64] (by simp; scalar_tac))) 0#usize 1#usize)
/-- A name that the loader binds: a library's, and a weak one without a definition -/
def bound (flags : Std.U8) : bald_reloc_scan_loop.FileCx := { file with
  obj := { object with e_machine := 62#u16 }
  globals := Slice.from [0#u32] (by simp; scalar_tac)
  global_flags := Slice.from [flags] (by simp; scalar_tac)
  common := { common with pic := true, resolution := { defined with file_globals := alloc.vec.Vec.from [Slice.from [0#u32] (by simp; scalar_tac)] (by simp; scalar_tac) } } }
/-- The extra IFUNC flag prevents an otherwise image-relative target
from bypassing the class scan. -/
def ScanImage := [4#u8,20#u8].map fun flags =>
  found (bald_reloc_scan_loop.FileCx.bound_to_image true (bound flags) 0#usize)

/-- Ordinary PC-relative fields may skip the class. A word still
needs the full scan even for the same target. -/
def ScanPC := [2,4,1].map fun code =>
  let x := { linker with classes := Array.make 256#usize (List.replicate 256 1#u8) (by rw [List.length_replicate]; rfl) }
  match (X86.Insts.Bald_reloc_scan_loopRelocScanU8.classify false x (bound 4#u8)
      (row 0#u64 code 0#i64) true).match with
  | .ok (.Ok c) => some c.isNone
  | _ => none


/-- The words that the loader writes for the address of such a name in `.eh_frame` -/
def ScanFrame := [9#u8,33#u8].map fun flags => match (bald_reloc_scan_eh.EhSection.relocation ⟨0#usize,⟨0#usize,none⟩⟩ (bound flags)
    (.Full (Slice.from [word] (by simp; scalar_tac))) 0#usize .Absolute bald_elf_x86_64.rtype_name demands).match with
  | .ok (.Ok _,_,d) => some (d.absolute.val.length,d.imports.val.length)
  | _ => none

/-- Whether an address in a field that the writer changes becomes a distance, for a symbol without a definition -/
def ScanDistance := match (bald_eh_frame_policy.ConvertedFields.contains ⟨0#usize,some (alloc.vec.Vec.from [0#u64] (by simp; scalar_tac))⟩
    { object with e_machine := 62#u16, first_global := 1#usize } word names (Slice.new _)).match with
  | .ok (.Ok b,_) => some b
  | _ => none

/-- What the size of a library's data notes in an executable in LLD mode, in read-only and in writable data -/
def ScanSize := [false,true].map fun writes => kinds (import_need options 112#u8
  { reference 32#u32 with cx := { imported with common := { imported.common with lld := true } } } 0#u32 (text writes) demands ⟨0#u32,0#u32⟩)

/-- What a 32-bit distance in the data of a shared library notes about an IFUNC that the library binds itself, and one that it does not -/
def ScanBound := [[0#u32],[]].map fun ids => kinds (import_need { options with symbolic_ifuncs := some ⟨ids⟩ } 16#u8
  { library with rela := ⟨0#u64,2#u64,0#i64⟩, rtype := 2#u32, flags := 17#u8 } 0#u32 (text true) demands ⟨0#u32,0#u32⟩)

end ScanCases
