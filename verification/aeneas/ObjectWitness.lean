import ObjectModel
import ObjectSample

/-! Every condition of `object_accepts` holds for a real object, so the theorem is not empty. The same goes for LLD mode. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.Sample

/-- A flag that nobody has set. -/
def unset : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8) := (false,id)

/-- The settings of a plain link in GNU mode: every flag is unset, and there is no classifier and no table. -/
def storage : bald_input_storage.LinkStorage (σ := World) where
  owner := ⟨0#usize,none,⟨(⟨()⟩,id),(),false,(⟨()⟩,id)⟩⟩
  parse := {
    gc_names := unset, defer_debug := unset, overlap_debug := unset, dependent_libraries := unset, gcc_offload := unset, ifunc_definitions := unset
    lld := unset, relocatable_lto := unset, relocatable_output := unset, native_names := ⟨none⟩, name_classes := ⟨none⟩, stale_name_classes := unset
    section_hints := ⟨none⟩, name_keys := ⟨0#usize,⟨[]⟩⟩, name_tables := () }

theorem gnu : storage.lld_input_validation = ok false := by
  simp only [bald_input_storage.LinkStorage.lld_input_validation,alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,
    core.sync.atomic.AtomicBoolAlign1U8.load,bind_ok]
  rfl

/-- Bald accepts the object in the world of `ObjectModel`. -/
theorem sample_accepted (wide : System.Platform.numBits = 64) (par) :
    ∃ (d : Slice Std.U8) (o : _), d.val = sample ∧ object_file (σ := World) par storage (toStr "t.o") d
      { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none } = ok (.Ok o) := by
  have := quiet
  have := quiet_tables
  have := quiet_classes
  have := quiet_contents
  have size : sample.length = 744 := by decide +kernel
  have max : 2^32 ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]
  have val : (Slice.from sample (by omega)).val = sample := Slice.from_val _ _
  obtain ⟨o,run⟩ := object_accepts (σ := World) layouts relas ids (par := par) (storage := storage) (nm := toStr "t.o") (d := .from sample (by omega)) (f := sampleInfo)
    (options := { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none }) rfl gnu
    (by rw [val,size]; omega) (fun asked there => keyless_rows rfl asked there) (blames wide) (by rw [val]; exact sample_info) (by rw [val]; exact sample_sound)
  exact ⟨_,o,val,run⟩

/-- The settings of the same link in LLD mode. -/
def storageLld : bald_input_storage.LinkStorage (σ := World) :=
  { storage with parse := { storage.parse with lld := (true,id) } }

theorem lld : storageLld.lld_input_validation = ok true := by
  simp only [bald_input_storage.LinkStorage.lld_input_validation,alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,
    core.sync.atomic.AtomicBoolAlign1U8.load,bind_ok]
  rfl

/-- Bald accepts the object in LLD mode too. The search for `@` in that world finds nothing, which is right for this object. -/
theorem sample_accepted_lld (wide : System.Platform.numBits = 64) (par) :
    ∃ (d : Slice Std.U8) (o : _), d.val = sample ∧ object_file (σ := World) par storageLld (toStr "t.o") d
      { lld := true, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none } = ok (.Ok o) := by
  have := quiet
  have := quiet_tables
  have := quiet_classes
  have := quiet_contents
  have size : sample.length = 744 := by decide +kernel
  have max : 2^32 ≤ Std.Usize.max := by simp [Std.Usize.max,Std.Usize.numBits,wide]
  have val : (Slice.from sample (by omega)).val = sample := Slice.from_val _ _
  obtain ⟨o,run⟩ := object_accepts_any (σ := World) layouts relas ids (par := par) (storage := storageLld) (nm := toStr "t.o") (d := .from sample (by omega)) (f := sampleInfo)
    (options := { lld := true, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none }) rfl lld (fun _ _ _ => rfl)
    (by rw [val,size]; omega) (fun asked there => keyless_rows rfl asked there) (blames wide) (by rw [val]; exact sample_info) (by rw [val]; exact sample_strict)
  exact ⟨_,o,val,run⟩

/-- A named global function in section one, right at the binding boundary. -/
theorem ordinary_function :
    let r : bald_input_parse_tables.SymbolRules :=
      { first_global := 1#usize, strtab := (Array.make 3#usize [0#u8,120#u8,0#u8]).to_slice, shndx_ext := (Std.Array.empty Std.U32).to_slice,
        sections := 2#usize, machine := 62#u16, merge_sections := (Std.Array.empty Std.U64).to_slice }
    let x : bald_elf_abi.Sym := ⟨1#u32,0x12#u8,0#u8,1#u16,0#u64,0#u64⟩
    ¬Faulty r.strtab r.shndx_ext r.first_global.val r.sections.val (1#usize).val x ∧ ¬Strict r.first_global.val (1#usize).val x := by
  intro r x
  apply ordinary_valid (r := r) (i := 1#usize) (x := x)
  have s : (UScalar.cast .Usize 1#u16 : Std.Usize) = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
    rfl
  have n : (UScalar.cast .Usize 1#u32 : Std.Usize) = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
    rfl
  have b : x.binding = ok 1#u8 := by simp only [x,bald_elf_abi.Sym.binding]; rfl
  simp only [r,bald_input_parse_tables.SymbolRules.ordinary,b,bald_elf_types.STB_LOCAL,
    bald_elf_types.STT_FILE,bald_elf_types.SHN_LORESERVE,address_limit,Aeneas.Std.bind_ok]
  simp only [x,bald_elf_abi.Sym.sym_type,lift,s,n,Aeneas.Std.bind_ok]
  rfl

#print axioms ordinary_function
#print axioms sample_accepted
#print axioms sample_accepted_lld
end bald_input_parse.Sample
