import ElfRelink
import ParseRun
import StubBytes

/-! The options, names and refusals with which Bald goes on to patch an ELF output: `options`,
`names` and a part of `inputs` in `RelinkAllowed.Allowed`. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_elf_relink
variable {σ : Type} [Foreign σ] [Calls σ]
open core.iter.traits.iterator core.slice.iter

private theorem ne_of {T : Type} [DecidableEq T] {eq : core.cmp.PartialEq T T} {a b : T}
    (same : eq.eq a b = ok (decide (a = b))) : core.cmp.PartialEq.ne.trait_default eq a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,same]

deriving instance DecidableEq for bald_args_elf.OutputKind, bald_args_elf.Bsymbolic, bald_args_elf.CetReport,
  bald_args_elf.DebugCompress, bald_args_common.IcfArg, bald_args_common.Temporaries

private theorem kind_eq (a b) :
    bald_args_elf.OutputKind.Insts.CoreCmpPartialEqOutputKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [bald_args_elf.OutputKind.Insts.CoreCmpPartialEqOutputKind.eq,Discriminant.read_discriminant,bald_args_elf.OutputKind.read_discriminant]
private theorem symbolic_eq (a b) :
    bald_args_elf.Bsymbolic.Insts.CoreCmpPartialEqBsymbolic.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [bald_args_elf.Bsymbolic.Insts.CoreCmpPartialEqBsymbolic.eq,Discriminant.read_discriminant,bald_args_elf.Bsymbolic.read_discriminant]
private theorem report_eq (a b) :
    bald_args_elf.CetReport.Insts.CoreCmpPartialEqCetReport.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [bald_args_elf.CetReport.Insts.CoreCmpPartialEqCetReport.eq,Discriminant.read_discriminant,bald_args_elf.CetReport.read_discriminant]
private theorem compress_eq (a b) :
    bald_args_elf.DebugCompress.Insts.CoreCmpPartialEqDebugCompress.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [bald_args_elf.DebugCompress.Insts.CoreCmpPartialEqDebugCompress.eq,Discriminant.read_discriminant,bald_args_elf.DebugCompress.read_discriminant]
private theorem icf_eq (a b) :
    bald_args_common.IcfArg.Insts.CoreCmpPartialEqIcfArg.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [bald_args_common.IcfArg.Insts.CoreCmpPartialEqIcfArg.eq,Discriminant.read_discriminant,bald_args_common.IcfArg.read_discriminant]

private theorem temporaries_eq (a b) :
    bald_args_common.Temporaries.Insts.CoreCmpPartialEqTemporaries.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [bald_args_common.Temporaries.Insts.CoreCmpPartialEqTemporaries.eq,Discriminant.read_discriminant,bald_args_common.Temporaries.read_discriminant]

private theorem empty {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by
  simp [alloc.vec.Vec.is_empty]

/-- A check whose first branch refuses. The rule keeps `simp` from looking inside the message. -/
theorem refuses_first {β} {c : Prop} [Decidable c] {m : β} {rest : Result (Option β)} :
    ((if c then ok (some m) else rest) = ok none) = (¬c ∧ rest = ok none) := by
  by_cases h : c <;> simp [h]

/-- A check whose last branch refuses. -/
theorem refuses_last {β} {c : Prop} [Decidable c] {m : β} {rest : Result (Option β)} :
    ((if c then rest else ok (some m)) = ok none) = (c ∧ rest = ok none) := by
  by_cases h : c <;> simp [h]

omit [Calls σ] in
/-- No image is laid out again whose link had an option that this kind of patch cannot follow. -/
theorem refusal_known {args} (run : bald_elf_replace_admit.refusal args = ok none) :
    args.elf.output_kind ≠ .Relocatable ∧ args.elf.script.script_sections = none ∧
    args.elf.dynamic.wrap.val = [] ∧ args.elf.optimization.emit_relocs = false ∧
    args.elf.layout.content.zero_to_bss = false ∧ args.common.map_file = none ∧
    args.elf.optimization.fix_cortex_a53_835769 = false ∧ args.elf.linking.retain_symbols = none ∧
    (args.elf.output_kind = .Shared → args.elf.dynamic.bsymbolic = .Off ∧ args.elf.dynamic.dynamic_list = none) := by
  unfold bald_elf_replace_admit.refusal at run
  simp only [kind_eq,temporaries_eq,empty,
    ne_of (eq := bald_args_elf.Bsymbolic.Insts.CoreCmpPartialEqBsymbolic) (symbolic_eq _ _),
    ne_of (eq := bald_args_elf.CetReport.Insts.CoreCmpPartialEqCetReport) (report_eq _ _)] at run
  -- The structure of all options is large. Only these values matter.
  generalize args.elf.output_kind = kind, args.elf.script.script_sections = script,
    args.elf.dynamic.wrap = wrap, args.elf.optimization.emit_relocs = emitted,
    args.elf.layout.content.zero_to_bss = zeroed, args.common.map_file = map,
    args.elf.optimization.fix_cortex_a53_835769 = fixed, args.elf.linking.retain_symbols = kept,
    args.elf.dynamic.bsymbolic = symbolic, args.elf.dynamic.dynamic_list = listed,
    args.elf.linking.z_flags.unique_locals = unique,
    args.elf.linking.z_flags.cet.execute_only_report = report, args.common.temporaries = labels,
    args.common.strip_all = stripped at run ⊢
  clear args
  cases kind <;> simp [refuses_first,refuses_last] at run ⊢
  all_goals simp [run]

/-- A search that finds nothing has asked about every element. -/
private theorem none_found {T P : Type} {pred : core.ops.function.FnMut P T Bool} {p : P}
    (kept : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p) {s : Slice T} :
    ∀ (xs : List T) (i : Nat) {j}, s.val.drop i = xs →
      Iterator.find.default (IteratorSliceIter T) pred ⟨s,i⟩ p = ok (none,j) →
      ∀ x ∈ xs, pred.call_mut p x = ok (false,p) := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro i j rest run
    have lt : i < s.val.length := by
      by_contra h
      simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)] at rest
    have split : s.val[i] :: s.val.drop (i+1) = x :: xs := by rw [← rest]; exact (List.drop_eq_getElem_cons lt).symm
    obtain ⟨get,tail⟩ := List.cons.inj split
    rw [Iterator.find.default,loop.eq_def] at run
    simp only [IteratorSliceIter.next] at run
    simp [lt] at run
    obtain ⟨⟨hit,q⟩,call,run⟩ := ParseRun.bind_ok.mp run
    replace call : pred.call_mut p x = ok (hit,q) := (congrArg (pred.call_mut p) get).symm.trans call
    cases kept _ _ _ call
    cases hit with
    | true => simp at run
    | false =>
      intro y mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact call
      · exact ih (i+1) tail (by simpa [Iterator.find.default,IteratorSliceIter.next] using run) y mem

private theorem any_false {T P : Type} {pred : core.ops.function.FnMut P T Bool} {p : P}
    (kept : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p) {s : Slice T} {j}
    (run : IteratorSliceIter.any pred ⟨s,0⟩ p = ok (false,j)) : ∀ x ∈ s.val, pred.call_mut p x = ok (false,p) := by
  unfold IteratorSliceIter.any Iterator.any.default at run
  obtain ⟨⟨found,rest⟩,find,run⟩ := ParseRun.bind_ok.mp run
  cases found with
  | none => exact none_found kept s.val 0 rfl find
  | some x => simp at run

private theorem all_true {T P : Type} {pred : core.ops.function.FnMut P T Bool} {p : P}
    (kept : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p) {s : Slice T} {j}
    (run : IteratorSliceIter.all pred ⟨s,0⟩ p = ok (true,j)) : ∀ x ∈ s.val, pred.call_mut p x = ok (true,p) := by
  unfold IteratorSliceIter.all Iterator.all.default at run
  obtain ⟨⟨found,rest⟩,find,run⟩ := ParseRun.bind_ok.mp run
  have call {x b q} (h : pred.negate.call_mut p x = ok (b,q)) : pred.call_mut p x = ok (!b,q) := by
    obtain ⟨⟨c,r⟩,h,same⟩ := ParseRun.bind_ok.mp h
    cases ParseRun.same same
    rw [h,Bool.not_not]
  cases found with
  | none => exact fun x mem => call (none_found (fun x b q h => kept x _ q (call h)) s.val 0 rfl find x mem)
  | some x => simp at run

private theorem partial_eq (k) : bald_args_elf.OutputKind.is_relocatable k = ok (decide (k = .Relocatable)) := by
  cases k <;> rfl

/-- What an edit in place cannot follow, and what must not have changed with these options. -/
theorem declined_known {args plan} (run : declined args plan = ok none) :
    args.elf.layout.android_packed_relocs = false ∧ args.elf.diagnostics.debug_names = false ∧
    bald_balanced_order_types.BalancedOrder.enabled args.elf.optimization.balanced_order = ok false ∧
    args.elf.layout.content.zero_to_bss = false ∧ args.elf.layout.content.apply_dynamic_relocs ≠ some false ∧
    (args.elf.output_kind = .Relocatable ∨ args.elf.optimization.emit_relocs = true →
      bald_input_cache_patch.PatchPlan.resizes plan.output = ok false) ∧
    (args.elf.optimization.branch_to_branch = true → ∀ file ∈ plan.output.files.val, file.branches_changed = false) ∧
    (args.common.icf ≠ .None → icf.unchanged plan = ok true) ∧
    (args.elf.layout.compress_debug ≠ .None → args.elf.output_kind ≠ .Relocatable ∧
      bald_input_cache_patch.PatchPlan.changes_debug_sections plan.output = ok false) ∧
    (args.elf.diagnostics.gdb_index = true → gdb.changed plan args = ok false) := by
  unfold declined at run
  peel run with b tables
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  peel run with b order
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  peel run with b threads
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  peel run with b folds
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  peel run with b compressed
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  peel run with b index
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  peel run with b fields
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  have applied : args.elf.layout.content.zero_to_bss = false ∧ args.elf.layout.content.apply_dynamic_relocs ≠ some false ∧
      (args.elf.optimization.emit_relocs = true → bald_input_cache_patch.PatchPlan.resizes plan.output = ok false) := by
    unfold stale_fields at fields
    cases h : args.elf.layout.content.apply_dynamic_relocs with
    | none =>
      simp [h,core.option.PartialEqOption.eq] at fields ⊢
      repeat' (split at fields)
      all_goals simp_all
    | some b =>
      cases b <;> simp [h,core.option.PartialEqOption.eq,core.cmp.impls.PartialEqBool.eq] at fields ⊢
      repeat' (split at fields)
      all_goals simp_all
  have packed : args.elf.layout.android_packed_relocs = false ∧ args.elf.diagnostics.debug_names = false ∧
      (args.elf.output_kind = .Relocatable → bald_input_cache_patch.PatchPlan.resizes plan.output = ok false) := by
    unfold unpatched_tables at tables
    simp [partial_eq] at tables
    repeat' (split at tables) <;> simp_all
  refine ⟨packed.1,packed.2.1,order,applied.1,applied.2.1,fun h => h.elim packed.2.2 applied.2.2,?_,?_,?_,?_⟩
  · intro on file mem
    unfold rethreads at threads
    simp only [on,ite_true] at threads
    peel threads with i start
    cases ParseRun.same start
    obtain ⟨⟨b,rest⟩,any,threads⟩ := ParseRun.bind_ok.mp threads
    cases ParseRun.same threads
    have all := any_false (fun _ _ _ _ => rfl) any file (by simpa [alloc.vec.Vec.deref] using mem)
    simpa [rethreads.closure.Insts.CoreOpsFunctionFnMutTupleShared2PatchFileBool,
      rethreads.closure.Insts.CoreOpsFunctionFnMutTupleShared2PatchFileBool.call_mut] using all
  · intro on
    unfold refolds at folds
    simp only [ne_of (eq := bald_args_common.IcfArg.Insts.CoreCmpPartialEqIcfArg) (icf_eq _ _)] at folds
    simp [on] at folds
    obtain ⟨b,same,folds⟩ := ParseRun.bind_ok.mp folds
    simp_all
  · intro on
    unfold recompresses at compressed
    simp only [empty,partial_eq,
      ne_of (eq := bald_args_elf.DebugCompress.Insts.CoreCmpPartialEqDebugCompress) (compress_eq _ _)] at compressed
    have last (h : (if args.elf.output_kind = .Relocatable then ok true
        else bald_input_cache_patch.PatchPlan.changes_debug_sections plan.output) = ok false) :
        args.elf.output_kind ≠ .Relocatable ∧
        bald_input_cache_patch.PatchPlan.changes_debug_sections plan.output = ok false := by
      split at h <;> simp_all
    simp [on] at compressed
    split at compressed
    · exact last compressed
    · peel compressed with i start
      obtain ⟨⟨b,rest⟩,_,compressed⟩ := ParseRun.bind_ok.mp compressed
      obtain ⟨_,compressed⟩ | ⟨_,compressed⟩ := tested compressed
      · simp at compressed
      · exact last compressed
  · intro on
    unfold reindexes at index
    simpa [on] using index

/-- A codegen unit is an object by its name. -/
def IsUnit (path : Str) : Prop :=
  core.str.Str.ends_with core.str.pattern.PatternStr path (toStr ".rcgu.o") = ok true

private theorem byte {head : Array Std.U8 18#usize} {n : Std.Usize} {b}
    (run : Array.index_usize head n = ok b) : head.val[n.val]? = some b := by
  simp only [Array.index_usize] at run
  split at run <;> simp_all

omit [Calls σ] [Foreign σ] in
/-- The first bytes are those of an ordinary archive, or of an ELF file. A little-endian one has the
type of an object. -/
theorem object_known {head} (run : bald_fast_relink_probe.object_or_archive head = ok true) :
    [0x21,0x3c,0x61,0x72,0x63,0x68,0x3e,0x0a] <+: head.val.map UScalar.val ∨
    [0x7f,0x45,0x4c,0x46] <+: head.val.map UScalar.val ∧
      (head.val[5]? = some 1#u8 → ∃ low high, head.val[16]? = some low ∧ head.val[17]? = some high ∧
        low.val + 256 * high.val = 1) := by
  unfold bald_fast_relink_probe.object_or_archive at run
  peel run with order fifth
  peel run with kind number
  simp only [lift,core.slice.Slice.starts_with_u8] at run
  peel run with s made
  cases ParseRun.same made
  peel run with t made
  cases ParseRun.same made
  peel run with b first
  cases ParseRun.same first
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  · exact .inl (by simpa [List.isPrefixOf_iff_prefix,Array.make,Array.to_slice] using yes)
  peel run with s made
  cases ParseRun.same made
  peel run with t made
  cases ParseRun.same made
  peel run with b first
  cases ParseRun.same first
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  case' inr => simp at run
  refine .inr ⟨by simpa [List.isPrefixOf_iff_prefix,Array.make,Array.to_slice] using yes,fun little => ?_⟩
  obtain rfl : order = 1#u8 := Option.some.inj ((byte fifth).symm.trans little)
  split at number
  case' h_2 other => exact absurd rfl other
  peel number with low one
  peel number with high two
  refine ⟨low,high,byte one,byte two,?_⟩
  cases ParseRun.same number
  have same : (core.num.U16.from_le_bytes (Array.make 2#usize [low,high])).val = 1 := by
    simpa [UScalar.eq_equiv] using run
  rw [Stub.word16] at same
  simpa [Stub.unsigned,Array.make] using same

/-- An input that moved, in a link whose output is patched. -/
structure Nameless (root : Option std.path.Path) (old new : Str) : Prop where
  before : bald_layout_bin_names.is_crt_list_file old = ok false
  after : bald_layout_bin_names.is_crt_list_file new = ok false
  kind : ∃ head, bald_fast_relink_probe.first_bytes new root = ok (some head) ∧
    bald_fast_relink_probe.object_or_archive head = ok true

theorem name_known {old new root} (run : bald_fast_relink_probe.rename_is_name_free old new root = ok true) :
    Nameless root old new := by
  unfold bald_fast_relink_probe.rename_is_name_free at run
  peel run with first before
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  peel run with second after
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  simp only [Bool.not_eq_true] at no
  subst no
  peel run with head read
  cases head with
  | none => simp [core.option.Option.is_some_and] at run
  | some head => exact ⟨before,after,head,read,run⟩

/-- The paths of a rename as Rust borrows them. -/
def Moved (pair : String × String) (old new : Str) : Prop :=
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref pair.1 = ok old ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref pair.2 = ok new

/-- Before an edit in place, or a link that keeps its output, each renamed input was looked at. -/
theorem names_known {rename root} (run : bald_fast_relink_probe.all_name_free rename root = ok true) :
    ∀ pair ∈ rename.renamed.val, ∃ old new, Moved pair old new ∧ Nameless root old new := by
  intro pair mem
  unfold bald_fast_relink_probe.all_name_free at run
  peel run with i start
  cases ParseRun.same start
  obtain ⟨⟨b,rest⟩,all,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same run
  have one := all_true (fun x b q h => by
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
    exact (Prod.mk.inj (ParseRun.same h)).2.symm) all pair (by simpa [alloc.vec.Vec.deref] using mem)
  obtain ⟨old,first,one⟩ := ParseRun.bind_ok.mp one
  obtain ⟨new,second,one⟩ := ParseRun.bind_ok.mp one
  obtain ⟨b,free,one⟩ := ParseRun.bind_ok.mp one
  simp only [ok.injEq,Prod.mk.injEq] at one
  exact ⟨old,new,⟨first,second⟩,name_known (one.1 ▸ free)⟩

/-- Before an object is laid out again, too, except for codegen units. -/
theorem changes_known {changes root} (run : bald_fast_relink_probe.changes_are_name_free changes root = ok true)
    {rename} (some : changes.cache.rename = some rename) :
    ∀ pair ∈ rename.renamed.val, ∃ old new, Moved pair old new ∧ (Nameless root old new ∨ IsUnit old ∧ IsUnit new) := by
  intro pair mem
  unfold bald_fast_relink_probe.changes_are_name_free at run
  peel run with o view
  simp only [some,core.option.Option.as_ref,ok.injEq] at view
  subst view
  simp only [core.option.Option.is_none_or] at run
  peel run with i start
  cases ParseRun.same start
  obtain ⟨⟨b,rest⟩,all,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same run
  have one := all_true (fun x b q h => by
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
      obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · exact (Prod.mk.inj (ParseRun.same h)).2.symm
      · obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
        exact (Prod.mk.inj (ParseRun.same h)).2.symm
    · obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
      obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
      exact (Prod.mk.inj (ParseRun.same h)).2.symm) all pair (by simpa [alloc.vec.Vec.deref] using mem)
  obtain ⟨old,first,one⟩ := ParseRun.bind_ok.mp one
  obtain ⟨a,unit,one⟩ := ParseRun.bind_ok.mp one
  obtain ⟨yes,one⟩ | ⟨_,one⟩ := tested one
  · obtain ⟨new,second,one⟩ := ParseRun.bind_ok.mp one
    obtain ⟨b,other,one⟩ := ParseRun.bind_ok.mp one
    obtain ⟨both,one⟩ | ⟨_,one⟩ := tested one
    · exact ⟨old,new,⟨first,second⟩,.inr ⟨by subst yes; exact unit,by subst both; exact other⟩⟩
    · obtain ⟨c,free,one⟩ := ParseRun.bind_ok.mp one
      have same := (Prod.mk.inj (ParseRun.same one)).1
      exact ⟨old,new,⟨first,second⟩,.inl (name_known (same ▸ free))⟩
  · obtain ⟨new,second,one⟩ := ParseRun.bind_ok.mp one
    obtain ⟨c,free,one⟩ := ParseRun.bind_ok.mp one
    have same := (Prod.mk.inj (ParseRun.same one)).1
    exact ⟨old,new,⟨first,second⟩,.inl (name_known (same ▸ free))⟩

/-- No object is laid out again if the output or an unchanged input could not be proved, if the
cache was no use, or if the earlier link ran a plugin. -/
theorem misses_known {miss kind} (run : bald_elf_replace_admit.Inspection.for_miss miss = ok (some kind)) :
    miss ∉ [bald_fast_relink_plan.FastRelinkMiss.CacheDisabled,.CacheUnavailable,.ManifestMissing,.NullVetoed,.NullOnly,
      .OutputChanged,.OutputTimesChanged,.InputProofFailed] := by
  cases miss <;> simp [bald_elf_replace_admit.Inspection.for_miss] at run ⊢

#print axioms refusal_known
#print axioms declined_known
#print axioms names_known
#print axioms changes_known
#print axioms misses_known
#print axioms object_known
end bald_elf_relink
