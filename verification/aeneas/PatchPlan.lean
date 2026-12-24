import PatchCounts
import PatchFrames

/-! What a plan for a patch blob says of its input. -/
open Aeneas Aeneas.Std Result
namespace PatchPlan
open CacheImage CacheFields CacheWrites CacheEncode PatchHead PatchRows PatchTables PatchWrite PatchSections PatchSnapshots PatchLayout PatchCounts PatchJobs
open bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Input (σ : Type) [Foreign σ] := PatchBlobInputs (σ := σ)
abbrev secs (i : Input σ) : List Section := i.fingerprint.secs.val

theorem narrow_exact (c : Std.Usize) : bald_input_cache_fingerprint.narrow c = ok (if c.val ≤ Std.U32.max then some c else none) := by
  unfold bald_input_cache_fingerprint.narrow
  by_cases h : c.val ≤ Std.U32.max
  · simp [thin h,h,core.result.Result.is_ok]
  · simp [fat h,h,core.result.Result.is_ok]

/-- The symbols' sizes and the frames that a blob keeps: none unless the link was incremental. -/
def sizesKept (i : Input σ) : List Std.U32 := if i.incremental then i.fingerprint.sym_sizes.val else []
def framesKept (i : Input σ) : List PatchFrames.Frame := if i.incremental then (i.fingerprint.eh.map (·.fdes.val)).getD [] else []
def framesHash (i : Input σ) : Std.U64 := if i.incremental then (i.fingerprint.eh.map (·.struct_hash)).getD 0#u64 else 0#u64
def framesSection (i : Input σ) : Option bald_input_types.SectionId := if i.incremental then i.fingerprint.eh.map (·.shndx) else none

/-- A header says what the input is. -/
structure Heads (i : Input σ) (h : PatchBlobHeader) : Prop where
  sections : h.section_count.val = (secs i).length
  jobs : h.job_count.val = i.jobs.val.length
  shdr : h.shdr_hash = i.fingerprint.shdr_hash
  strtab : h.strtab_hash = i.fingerprint.strtab_hash
  incremental : h.incremental = i.incremental
  proofs : h.has_window_proofs = decide (i.fingerprint.window_proofs.val ≠ [])
  exports : h.has_dynsym = i.has_dynsym
  arch : PatchArch.arch h.arch = ok i.fingerprint.arch
  symtab : PatchSymtab.section h.symtab_idx = ok i.fingerprint.symtab_idx
  sizes : h.symbol_size_count.val = (sizesKept i).length
  slots : h.symtab_slot_count.val = i.symtab_slots.val.length
  symtabAt : h.out_symtab_off = i.symtab_off
  dynamic : h.dynsym_slot_count.val = i.dynsym_slots.val.length
  masked : h.masked_symtab_hash = i.fingerprint.masked_symtab_hash
  frameHash : h.eh_struct_hash = framesHash i
  frameSection : h.eh_shndx = framesSection i
  frames : h.fde_count.val = (framesKept i).length
  dynsymAt : h.out_dynsym_off = i.dynsym_off
  aggregate : h.aggregate_hash = i.fingerprint.aggregate_hash
  branches : h.branch_hash = i.fingerprint.branch_hash
  tls : h.tls_shape = i.fingerprint.tls_shape
  notes : h.notes = i.fingerprint.notes
  small : h.section_count.val ≤ Std.U32.max ∧ h.job_count.val ≤ Std.U32.max ∧ h.symbol_size_count.val ≤ Std.U32.max ∧ h.symtab_slot_count.val ≤ Std.U32.max ∧
    h.dynsym_slot_count.val ≤ Std.U32.max ∧ h.fde_count.val ≤ Std.U32.max

private theorem arch_back {a : bald_elf_types.Arch} {p : PatchArch} (h : PatchArch.for_arch a = ok (some p)) : PatchArch.arch p = ok a := by
  cases a <;> simp [PatchArch.for_arch] at h <;> subst h <;> rfl
private theorem symtab_back {s : Option bald_input_types.SectionId} {p : PatchSymtab} (h : PatchSymtab.for_section s = ok (some p)) : PatchSymtab.section p = ok s := by
  have absent : PatchSymtab.ABSENT.val = 65535 := by simp only [global_simps]; rfl
  have ne : ∀ a b : PatchSymtab, core.cmp.PartialEq.ne.trait_default PatchSymtab.Insts.CoreCmpPartialEqPatchSymtab a b = ok (decide (a ≠ b)) := fun a b => by
    simp [core.cmp.PartialEq.ne.trait_default,PatchSymtab.Insts.CoreCmpPartialEqPatchSymtab.eq,core.cmp.PartialEq.ne.default]
    exact ⟨congrArg _,UScalar.eq_of_val_eq⟩
  cases s with
  | none =>
    obtain rfl : PatchSymtab.ABSENT = p := Option.some.inj (ok_injective h)
    unfold PatchSymtab.section
    simp [ne,bald_input_types.SectionId.from_u32,lift]
  | some v =>
    have h : (if (v : Std.U32) < core.convert.num.FromU32U16.from core.num.U16.MAX then some (UScalar.cast .U16 v : Std.U16) else none) = some p := by
      simpa [PatchSymtab.for_section,bald_input_types.SectionId.get,lift] using h
    split at h
    · rename_i lt
      have lt : (v : Std.U32).val < 65535 := lt
      obtain rfl := Option.some.inj h
      have pv : (UScalar.cast .U16 (v : Std.U32) : Std.U16).val = (v : Std.U32).val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have apart : (UScalar.cast .U16 (v : Std.U32) : Std.U16) ≠ PatchSymtab.ABSENT := fun e => by rw [e] at pv; omega
      have back : core.convert.num.FromU32U16.from (UScalar.cast .U16 (v : Std.U32)) = v := UScalar.eq_of_val_eq ((UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)).trans pv)
      unfold PatchSymtab.section
      simp only [ne,lift,back,bald_input_types.SectionId.from_u32,core.bool.Bool.then_some,bind_ok,bind_tc_ok,ne_eq,apart,not_false_eq_true,decide_true,↓reduceIte]
    · simp at h

theorem fat64 {v : Std.U64} (h : ¬ v.val ≤ Std.U32.max) : core.convert.num.TryFromU32U64.try_from v = ok (.Err ()) := by
  simp only [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar]
  rw [ite_eq_right (show ¬ v.val ≤ UScalar.max .U32 by scalar_tac)]
theorem kept_some {c v : Std.Usize} (h : (if c.val ≤ Std.U32.max then some c else none) = some v) : v = c ∧ c.val ≤ Std.U32.max := by
  split at h
  · exact ⟨(Option.some.inj h).symm,by assumption⟩
  · simp at h
theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all
theorem was {α β : Type} {x : Result (Option α)} {K : core.ops.control_flow.ControlFlow (Option Never) α → Result (Option β)} {y : β}
    (run : (x >>= fun o => core.option.Try.branch o >>= K) = ok (some y)) (stop : K (.Break none) = ok none) : ∃ v, x = ok (some v) ∧ K (.Continue v) = ok (some y) := by
  obtain ⟨o,here,run⟩ := bound run
  obtain ⟨v,rfl,there⟩ := went (o := o) run stop
  exact ⟨v,here,there⟩
theorem none_proofs (v : alloc.vec.Vec Std.U8) : alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by
  simp [alloc.vec.Vec.is_empty,List.isEmpty_iff]

omit [Calls σ] in
theorem headed {i : Input σ} {h : PatchBlobHeader} (run : PatchBlobInputs.header i = ok (some h)) : Heads i h := by
  unfold PatchBlobInputs.header at run
  cases inc : i.incremental <;> cases eh : i.fingerprint.eh
  all_goals
    simp only [inc,eh,core.option.Option.as_ref,Bool.false_eq_true,↓reduceIte,narrow_exact,none_proofs,uncurry,bind_ok,bind_tc_ok] at run
    obtain ⟨a1,e1,run⟩ := went run (by simp only [none_out])
    obtain ⟨a2,e2,run⟩ := went run (by simp only [none_out])
    simp only [none_proofs,bind_ok,bind_tc_ok] at run
    obtain ⟨a3,e3,run⟩ := was run (by simp only [none_out])
    obtain ⟨a4,e4,run⟩ := was run (by simp only [none_out])
    obtain ⟨a5,e5,run⟩ := went run (by simp only [none_out])
    obtain ⟨a6,e6,run⟩ := went run (by simp only [none_out])
    obtain ⟨a7,e7,run⟩ := went run (by simp only [none_out])
    obtain ⟨a8,e8,run⟩ := went run (by simp only [none_out])
    obtain ⟨rfl,s1⟩ := kept_some e1
    obtain ⟨rfl,s2⟩ := kept_some e2
    obtain ⟨rfl,s5⟩ := kept_some e5
    obtain ⟨rfl,s6⟩ := kept_some e6
    obtain ⟨rfl,s7⟩ := kept_some e7
    obtain ⟨rfl,s8⟩ := kept_some e8
    obtain rfl := Option.some.inj (ok_injective run)
    have back := arch_back e3
    have table := symtab_back e4
    constructor
    all_goals first
      | exact back
      | exact table
      | exact ⟨s1,s2,s5,s6,s7,s8⟩
      | rfl
      | simp [sizesKept,framesKept,framesHash,framesSection,inc,eh]

/-- What there is once a plan is made. -/
structure Planned (i : Input σ) (p : PatchBlobPlan (σ := σ)) (s : Sparse) : Prop where
  input : p.input = i
  heads : Heads i p.header
  sizes : ∀ j ∈ i.jobs.val, j.size.val ≤ Std.U32.max
  counted : Counted i.data i.incremental (secs i) 0 0 0 0 s
  placed : p.header.arch ≠ .Riscv64 → Placed p.header s (alloc.vec.Vec.len i.fingerprint.window_proofs) p.layout
  proofs : whole_proofs (alloc.vec.Vec.deref i.fingerprint.window_proofs) (alloc.vec.Vec.len i.fingerprint.secs) = ok true

theorem planned {i : Input σ} {p : PatchBlobPlan (σ := σ)} (run : PatchBlobPlan.new i = ok (some p)) : ∃ s, Planned i p s := by
  unfold PatchBlobPlan.new at run
  obtain ⟨whole,proofs,run⟩ := bound run
  cases whole
  · simp at run
  simp only [↓reduceIte] at run
  obtain ⟨h,head,run⟩ := was run (by simp only [none_out])
  obtain ⟨dels,_,run⟩ := bound run
  obtain ⟨r,_,run⟩ := bound run
  obtain ⟨bad,_,run⟩ := bound run
  cases bad
  swap
  · simp at run
  simp only [Bool.false_eq_true,↓reduceIte,core.slice.Slice.iter,bind_ok,bind_tc_ok] at run
  have eq := core.slice.iter.IteratorSliceIter.any_eq PatchBlobPlan.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0SectionCopyRecordBool ()
    (fun j => decide (¬ j.size.val ≤ Std.U32.max)) (fun j => by
      by_cases h : j.size.val ≤ Std.U32.max
      · simp [PatchBlobPlan.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0SectionCopyRecordBool.call_mut,thin64 h,h,core.result.Result.is_err]
      · simp [PatchBlobPlan.new.closure.Insts.CoreOpsFunctionFnMutTupleShared0SectionCopyRecordBool.call_mut,fat64 h,h,core.result.Result.is_err]) i.jobs 0
  rw [eq] at run
  simp only [uncurry,bind_ok,bind_tc_ok,List.drop_zero] at run
  split at run
  · simp at run
  rename_i good
  obtain ⟨s,count,run⟩ := was run (by simp only [none_out])
  obtain ⟨l,lay,run⟩ := was run (by simp only [none_out])
  obtain rfl := Option.some.inj (ok_injective run)
  have items : (core.iter.traits.iterator.IteratorSliceIter Section).Yields ⟨alloc.vec.Vec.deref i.fingerprint.secs,0⟩ (secs i) := by
    simpa [alloc.vec.Vec.deref] using core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref i.fingerprint.secs) 0
  have cap : (secs i).length ≤ Std.Usize.max := i.fingerprint.secs.property
  obtain ⟨o,run,are⟩ := counted i.data i.incremental items 0#usize 0#usize 0#usize 0#usize (by simp) (by simp) (by simp)
  have count : Sparse.of_loop ⟨alloc.vec.Vec.deref i.fingerprint.secs,0⟩ i.data i.incremental 0#usize 0#usize 0#usize 0#usize = ok (some s) := by simpa [Sparse.of,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using count
  exact ⟨s,rfl,headed head,fun j mem => Decidable.byContradiction fun h => good (List.any_eq_true.mpr ⟨j,mem,by simpa using h⟩),are s (ok_injective (run.symm.trans count)),fun native => layout_placed native lay,proofs⟩

#print axioms planned
