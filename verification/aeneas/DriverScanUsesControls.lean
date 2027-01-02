import DriverScanUses
import FlagWitness
import ScanHeardWitness

/-! The caller names the second global. Keep its undefined NOTYPE
symbol fixed while switching the other file's provider from FUNC to
GNU_IFUNC. Both are global, strong, section-defined and unswept. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverScanUses.Controls
open DriverProductionFlags DriverScanSeeds DriverScanDirect
open GlobalFlags.Example (World rest wanted)
open ScanHeardWitness (Toy some_ resolved)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

section Producer
open bald_reloc

private def empty : bald_input_types.ObjectFile (σ := World) := by
  constructor
  all_goals nothing

private def obj (info : Std.U8) : bald_input_types.ObjectFile (σ := World) :=
  {empty with first_global := 1#usize
              symbols := some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,
                ⟨1#u32,info,0#u8,1#u16,0#u64,0#u64⟩] (by simp)}

private def files (info : Std.U8) :=
  some_ [{obj 0#u8 with
    symbols := some_
      [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,
       ⟨8#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]},obj info] (by simp)

private def first := {wanted with «name» := some_ [97#u8], «def» := .Section ⟨0#u32,1#u32⟩, rank := 3#u8}
private def second := {wanted with «def» := .Section ⟨1#u32,1#u32⟩, rank := 3#u8}
private def source : bald_resolve_types.Resolution (σ := World) :=
  {rest with globals := alloc.vec.Vec.from [first,second] (by simp; scalar_tac)}

private theorem number (n : Nat) (h : n < 2) :
    ∃ lt : n < 2^UScalarTy.Usize.numBits,
      bald_input_types.GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n lt) =
        ok (Std.U32.ofNatCore n (by scalar_tac)) := by
  have lt : n < 2^UScalarTy.Usize.numBits := by scalar_tac
  have fits : Std.Usize.ofNatCore n lt ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    rw [UScalar.le_equiv,Std.Usize.ofNatCore,UScalar.ofNatCore_val_eq]
    simp [U32.rMax]
    omega
  have cast : UScalar.cast .U32 (Std.Usize.ofNatCore n lt) = Std.U32.ofNatCore n (by scalar_tac) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,Std.Usize.ofNatCore,Std.U32.ofNatCore,UScalar.ofNatCore_val_eq,
      UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  refine ⟨lt,?_⟩
  have check := Straight.holds _ fits
  clear fits
  simp only [bald_input_types.GlobalId.from_usize_unchecked,lift,bind_ok, *]

private theorem live (i : Std.Usize) : swept source i = ok false := by
  obtain ⟨q,div,_⟩ := UScalar.div_spec i (y := 64#usize) (by decide)
  simp only [swept,div,bind_ok]
  have miss : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64)
      (alloc.vec.Vec.deref source.gc_dead_globals) q = ok none := by
    change ok ([] : List Std.U64)[q.val]? = _
    simp
  simp only [miss,bind_ok]

private theorem built (info flag : Std.U8) (publish : Bool)
    (kind : info = 18#u8 ∧ flag = 6#u8 ∨ info = 26#u8 ∧ flag = 22#u8) :
    collect (policy (files info) source publish) 0 [first,second] = ok [6#u8,flag] := by
  obtain ⟨l0,i0⟩ := number 0 (by decide)
  obtain ⟨l1,i1⟩ := number 1 (by decide)
  simp only [collect,Nat.reduceAdd,l0,l1,_root_.dite_true,i0,i1,lookup,bind_ok]
  rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [global_flags_of,definition_flags,section_flags,policy,first,second,
      bald_input_types.GlobalId.index,live,bald_input_types.FileId.index,bald_input_types.SymbolId.index,
      Slice.index_usize,files,some_,obj,GlobalFlags.base,GlobalFlags.relaxable,GlobalFlags.ifunc,
      bald_elf_abi.Sym.is_abs,bald_elf_abi.Sym.sym_type,bald_elf_types.STT_GNU_IFUNC,
      bald_elf_abi.SHN_ABS,show 26#u8 &&& 15#u8 = 10#u8 by decide,lift] <;> decide
end Producer

open bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
open Scan.Static Scan.Loop bald_reloc_records

private def rela : bald_elf_abi.Rela := ⟨3#u64,8589934594#u64,(-4)#i64⟩
private def table : Relocations := .Full (some_ [rela])
private def caller : bald_input_types.ObjectFile (σ := Toy) :=
  {ScanHeardWitness.object with
    first_global := 1#usize
    symbols := some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,
      ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩,⟨8#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩]
    relas := ⟨some_ [0#u32,1#u32],some_ [table],false,some_ []⟩}

private def provider (info : Std.U8) : bald_input_types.ObjectFile (σ := Toy) :=
  {ScanHeardWitness.object with
    first_global := 1#usize
    symbols := some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,
      ⟨1#u32,info,0#u8,1#u16,0#u64,0#u64⟩] (by simp)}

private def parsed (info : Std.U8) : List (BaldStage.Parsed Toy) :=
  [⟨caller,fun _ => [rela]⟩,⟨provider info,fun _ => []⟩]

private def shared (d : bald_reloc.bald_resolve_types.Definition) :=
  {resolved (definition d) with rank := 3#u8}

private def binding : BaldStage.Binding Toy :=
  ⟨[shared first.def,shared second.def],
    [[0#u32,1#u32],[1#u32]],fun _ _ => false⟩

private def input (info flag : Std.U8) : Inputs Toy where
  common := {ScanHeardWitness.common with
    resolution := {ScanHeardWitness.names with
      globals := alloc.vec.Vec.from binding.globals (by simp [binding]; scalar_tac)
      file_globals := alloc.vec.Vec.from [some_ [0#u32,1#u32],some_ [1#u32]] (by simp; scalar_tac)}
    global_flags := some_ [6#u8,flag] (by simp)}
  options := {ScanHeardWitness.options with files := some_ [caller,provider info] (by simp)}
  places := 0#u32
  obj := caller
  file := 0#u32
  globals := some_ [0#u32,1#u32]
  hasIfunc := fun _ => info == 26#u8
  emitSymtab := true
  pie := false

theorem pc : Relocations.get table 0#usize = ok (some rela) ∧ (row rela).code = 2 := by
  obtain ⟨r,h,_⟩ := Scan.Static.read table 0#usize (by decide +kernel)
  have at_ : some rela = some r := by
    simpa [some_] using ScanHeardWitness.got (l := some_ [rela] (by decide)) h
  rw [at_]
  exact ⟨h,rfl⟩

theorem contrast (info flag : Std.U8)
    (kind : info = 18#u8 ∧ flag = 6#u8 ∨ info = 26#u8 ∧ flag = 22#u8) :
    Tables (files info) source (parsed info) binding (input info flag) ∧
    (Use (context (input info flag)) rela ↔ info.val % 16 ≠ 10) := by
  have h : Tables (files info) source (parsed info) binding (input info flag) :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl,built info flag _ kind⟩,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨h,?_⟩
  obtain ⟨id,atId,iff⟩ := h.exact (r := rela) (f := 1) (j := 1)
    (u := ⟨caller,fun _ => [rela]⟩) (v := ⟨provider info,fun _ => []⟩)
    (x := shared second.def) (o := ⟨1#u32,1#u32⟩)
    (y := ⟨8#u32,16#u8,0#u8,0#u16,0#u64,0#u64⟩)
    (z := ⟨1#u32,info,0#u8,1#u16,0#u64,0#u64⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have eq : id = 1#u32 := Option.some.inj (atId.symm.trans rfl)
  subst id
  rw [iff]
  exact not_congr (and_iff_right (by simp only [bald_reloc.bald_input_types.GlobalId.index,bind_ok,live]))

theorem positive : Use (context (input 18#u8 6#u8)) rela :=
  (contrast _ _ (.inl ⟨rfl,rfl⟩)).2.mpr (by decide +kernel)

theorem negative : ¬ Use (context (input 26#u8 22#u8)) rela :=
  fun h => (contrast _ _ (.inr ⟨rfl,rfl⟩)).2.mp h rfl

/-- A stale byte in a borrowed flag slice cannot satisfy Reached,
even when the other slot is correct and both bit-1 tests pass. -/
theorem stale : ¬ Tables (files 26#u8) source (parsed 26#u8) binding (input 26#u8 6#u8) := by
  intro h
  have bad := h.reached.built
  have right := built 26#u8 22#u8 (input 26#u8 6#u8).options.publish_weak (.inr ⟨rfl,rfl⟩)
  have eq : ok [6#u8,22#u8] = ok [6#u8,6#u8] := right.symm.trans bad
  rw [ok.injEq] at eq
  exact (by decide : [6#u8,22#u8] ≠ [6#u8,6#u8]) eq

#print axioms stale
#print axioms pc
#print axioms contrast
#print axioms positive
#print axioms negative
end LinkReference.Equivalence.DriverScanUses.Controls
