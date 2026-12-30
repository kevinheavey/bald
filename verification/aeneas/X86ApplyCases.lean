import OutputApplyX8664Section
import ForeignFields

/-! x86-64 instructions that the applier rewrites, with the bytes around them. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace X86ApplyCases

/-- Up to 24 bytes, whose field is at offset 4. -/
def section_ (l : List Nat) : Slice Std.U8 := .from ((l.take 24).map fun n => ⟨BitVec.ofNat 8 n⟩) (by simp; scalar_tac)
def shown (s : Slice Std.U8) : List Nat := s.val.map (·.val)

def relaxed (kind : bald_x86_got_relax.GotUse) (after : Bool) (l : List Nat) (target : Std.I64) : Option (Bool × List Nat) :=
  match (got.relax (section_ l) 4#usize (9#u32, kind) (false, false) (103#u8, after) (target, (-4)#i64, 0#i64)).match with
  | .ok (done, s) => some (done, shown s)
  | _ => none

def threaded (form : bald_reloc_scan.GdForm) (slot : Bool) : Option (List Nat) :=
  match (tls.write_general_dynamic (section_ (List.replicate 24 0xcc)) 4#usize false (form, slot)).match with
  | .ok s => some (shown s)
  | _ => none

/-- `call *f@GOTPCREL(%rip)` with the padding behind it. -/
def ApplyCall : Option (Bool × List Nat) := relaxed .RelaxCallToDirect true [0x90, 0x90, 0xff, 0x15, 0, 0, 0, 0] 0x104#i64

/-- Out of reach, it stays a load. -/
def ApplyFar : Option (Bool × List Nat) := relaxed .RelaxMovToLea false [0x90, 0x48, 0x8b, 0x05, 0, 0, 0, 0] 0x100000000#i64

/-- Bald would load the address as a number, but it is too large for that. The distance fits. -/
def GotDistance : Option (Bool × List Nat) :=
  match (got.relax (section_ [0x90, 0x48, 0x8b, 0x05, 0, 0, 0, 0]) 4#usize (42#u32, .RelaxMovToLea) (false, true) (103#u8, false) (0x100000104#i64, (-4)#i64, 0x100000004#i64)).match with
  | .ok (done, s) => some (done, shown s)
  | _ => none

/-- In GNU mode, a distance from the thread pointer is not moved by the addend. -/
def ThreadBias : Option Int := match (tls.tls_bias false (-3)#i64).match with
  | .ok v => some v.val
  | _ => none

/-- The call of a descriptor has two bytes, which can be the last of a section. -/
def SectionCall : Option Nat := match (bald_output_apply_util.reloc_width 35#u32).match with
  | .ok v => some v.val
  | _ => none

/-- An imported variable's offset is added from its slot. -/
def ApplySlot : Option (List Nat) := (threaded .Small true).map (·.take 12)

/-- The NOP after a large-model access leaves its field alone. -/
def ApplyLarge : Option (List Nat) := (threaded .Large false).map (·.drop 13)

/-- Four bytes from offset 2 fit in six bytes, and from offset 3 they do not. -/
def ApplyFits : Option (List Bool) :=
  match (row.fits (section_ (List.replicate 6 0)) 2#usize 4#usize).match, (row.fits (section_ (List.replicate 6 0)) 3#usize 4#usize).match with
  | .ok a, .ok b => some [a, b]
  | _, _ => none

/-- `je` becomes `jne`. -/
def ApplyFlip : Option (List Nat) :=
  match (row.invert (section_ [0x0f, 0x84, 0, 0, 0, 0]) 2#u64).match with
  | .ok (.Ok _, s) => some (shown s)
  | _ => none

/-- A target 4 GiB away is refused. -/
def ApplyReach : Option Bool :=
  match (scalar.write (section_ (List.replicate 8 0)) 4#usize 0x100000000#i64 0#i64 0#i64).match with
  | .ok (.Err _, _) => some true
  | .ok (.Ok _, _) => some false
  | _ => none

/-- A symbol with the flag for a name that TLS relaxation should have removed has no value. -/
def ApplyDeferred : List (Option (Option Nat)) := [8#u8, 0#u8].map fun flags =>
  match (bald_input_types.SymbolValue.get 5#u64 flags).match with
  | .ok v => some (v.map (·.val))
  | _ => none

/-! A section with a loader, where each symbol has the entry 0x1030 in the PLT. -/

inductive Model
instance : Foreign Model := by constructor <;> exact Unit
instance : ForeignCalls Model := by
  constructor
  foreign_fn bald_output_apply_routing.weak_call_plt => fun _ _ _ _ _ _ => ok (some 0x1030#i64)
  foreign_fn bald_got_types.GotTable.get => fun _ _ => ok none
  foreign_fn bald_output_apply_x86_64_errors.located_reloc_err => fun _ _ _ _ _ _ => ok ()
  all_goals intros; exact fail .panic

set_option linter.unusedTactic false in
def calling : Section (σ := Model) := {(by repeat' (first | exact () | exact none | exact false | exact [] | exact 0#usize | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#i64 | exact 0#i32 | exact Slice.from [] (by simp) | exact alloc.vec.Vec.new _ | exact "" | constructor!) : Section (σ := Model)) with weak_calls := true, tls_offsets := false}

/-- The call of a function without an address goes to that entry, with the addend of the relocation. -/
def SectionCallee : Option (Int × Int) := match (row.Section.operands calling 4#u32 1#u32 0#u64 (-4)#i64).match with
  | .ok ⟨v, a⟩ => some (v.val, a.val)
  | _ => none

/-! What the applier does in a shared library, whose GOT has no offsets from the thread pointer. -/

set_option linter.unusedTactic false in
def symbol : bald_elf_abi.Sym := by repeat' (first | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | constructor!)

/-- The only symbol is a local one. -/
def library (t : Std.U32) : ApplyInput (σ := Model) :=
  { job := calling.job, obj := {calling.obj with symbols := .from [symbol] (by simp; scalar_tac), first_global := 1#usize, elf32 := false}, resolution := calling.resolution, layout := {calling.layout with shared := true, pie := true, lld := false}
    shared_dyn := none, branch_routes := none, src := section_ [0xff, 0x10], rela := ⟨0#u64, UScalar.cast .U64 t, 0#i64⟩, off := 0#usize, rtype := t, sym_idx := 0#usize, symbol := 0#i64, addend := 0#i64, place := 0#i64
    thread_pointer := 8#i64, dynamic_thread_pointer := 1#i64 }

/-- The call of a descriptor stays. -/
def LibraryCall : Option (List Nat) := match (tls.apply_descriptor_call (section_ [0xff, 0x10]) (library 35#u32)).match with
  | .ok s => some (shown s)
  | _ => none

/-- The loader fills no distance of a call. The table of the library's dynamic symbols isn't read for that. -/
def LibraryBranch : Option Bool := match (basic.loader_fills (library 4#u32)).match with
  | .ok b => some b
  | _ => none

/-- Offsets of thread-local variables count from the start of the block, also in code. -/
def LibraryBlock : Option Int := match (tls.dtp_base (library 21#u32)).match with
  | .ok b => some b.val
  | _ => none

set_option linter.unusedTactic false in
/-- What a shared library has for the loader. -/
def shared : bald_output_apply_types.DynamicLayout (σ := Model) := {(by repeat' (first | exact () | exact none | exact false | exact [] | exact 0#usize | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#i64 | exact 0#i32 | exact Slice.from [] (by simp) | exact alloc.vec.Vec.new _ | exact "" | constructor!) : bald_output_apply_types.DynamicLayout (σ := Model)) with shared := true}

/-- `Section::new` keeps the layout for the loader of a shared library. -/
def LibraryLoader : Option Bool := match (find_dynamic {calling.layout with dynamic := some shared}).match with
  | .ok d => some d.isSome
  | _ => none

/-- A local symbol is no global one. -/
def LibraryGlobal : Option Bool := match (library 4#u32).global.match with
  | .ok g => some g.isNone
  | _ => none

/-- A distance of 4 GiB doesn't fit, and the link stops. -/
def OffsetRange : Option Bool := match (tls.put_i32 false (section_ [0, 0, 0, 0]) (library 19#u32) 0x100000000#i64 (toStr "")).match with
  | .ok (.Ok _, _) => some true
  | .ok (.Err _, _) => some false
  | _ => none

/-- The address of a merged string already has the addend. -/
def MergedAddend : Option (List Nat) :=
  match (row.Section.merged false false calling (section_ [0, 0, 0, 0]) ⟨0#u64, 11#u64, 5#i64⟩ 0#usize 0#u32 0x1234#u64).match with
  | .ok (.Ok _, s) => some (shown s)
  | _ => none

end X86ApplyCases
