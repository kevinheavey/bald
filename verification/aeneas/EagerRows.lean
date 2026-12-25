import GroupTells

/-! The events that Bald notes for the symbols of one input, before the scan of the archives starts. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_group_growing (EagerName)
open bald_resolve_extract_pipeline.bald_input_types (ObjectFile)
open bald_resolve_extract_pipeline.bald_elf_abi (Sym)
open bald_resolve_extract_pipeline.bald_resolve_extract_types (ExtractionInput)
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit ScanOrder)
namespace EagerRows
open GroupNotes (Eager Kind Named)
open PartialLoop (bound Gives)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Names (R : Type) := core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8))

/-- What a symbol does: section 0 is for undefined names, 0xfff2 for COMMON, and binding 2 for weak ones. -/
def kindOf (s : Sym) : Kind :=
  if s.st_shndx.val = 0 then if s.st_info.val / 16 = 2 then .WeakReference else .StrongReference
  else if s.st_shndx.val = 0xfff2 then .Common
  else if s.st_info.val / 16 = 2 then .WeakDefinition else .StrongDefinition

def refers : Kind → Bool
  | .StrongReference | .WeakReference => true
  | _ => false

/-- The event of one symbol. A reference has its new name, if it gets one. -/
def Said {R : Type} (names : Names R) (rename : R) (obj : ObjectFile (σ := σ)) (v : Visit) (s : Sym) (e : Eager) : Prop :=
  e.1 = v ∧ e.2.2 = kindOf s ∧ ∃ n, ObjectFile.sym_name (σ := σ) obj s = ok n ∧ if refers (kindOf s) then Named names rename n e.2.1.bytes else e.2.1.bytes = n

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem kind_exact (s : Sym) : bald_resolve_group_growing.eager.object_event s = ok (kindOf s) := by
  have binding : ∃ b : Std.U8, Sym.binding s = ok b ∧ (b = bald_elf_types.STB_WEAK ↔ s.st_info.val / 16 = 2) := by
    have run : Sym.binding s = ok ⟨s.st_info.bv >>> (4 : Nat)⟩ := by
      unfold Sym.binding
      first
        | exact (Straight.shr _ _ (by decide)).trans rfl
        | exact congrArg ok (UScalar.eq_of_val_eq rfl)
    refine ⟨_, run, ?_⟩
    have value : ((⟨s.st_info.bv >>> (4 : Nat)⟩ : Std.U8)).val = s.st_info.val / 16 := by
      show (s.st_info.bv >>> (4 : Nat)).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have two : bald_elf_types.STB_WEAK.val = 2 := by unfold bald_elf_types.STB_WEAK; rfl
    rw [UScalar.eq_equiv, value, two]
  obtain ⟨b, run, weak⟩ := binding
  have undef : Sym.is_undef s = ok (decide (s.st_shndx.val = 0)) := by
    have zero : bald_elf_abi.SHN_UNDEF.val = 0 := by unfold bald_elf_abi.SHN_UNDEF; rfl
    unfold Sym.is_undef
    exact (congrArg ok (decide_eq_decide.mpr (by rw [UScalar.eq_equiv, zero])))
  have common : Sym.is_common s = ok (decide (s.st_shndx.val = 0xfff2)) := by
    have own : bald_elf_abi.SHN_COMMON.val = 0xfff2 := by unfold bald_elf_abi.SHN_COMMON; rfl
    unfold Sym.is_common
    exact (congrArg ok (decide_eq_decide.mpr (by rw [UScalar.eq_equiv, own])))
  unfold bald_resolve_group_growing.eager.object_event kindOf
  refine (Straight.pass run _).trans ((Straight.pass undef _).trans ?_)
  by_cases u : s.st_shndx.val = 0
  · by_cases w : s.st_info.val / 16 = 2 <;> simp [u, w, weak]
  · simp only [u, decide_false, Bool.false_eq_true, ite_false]
    refine (Straight.pass common _).trans ?_
    by_cases c : s.st_shndx.val = 0xfff2
    · simp [c]
    · by_cases w : s.st_info.val / 16 = 2 <;> simp [c, w, weak]

variable {R K : Type} {names : Names R} {keeps : core.ops.function.Fn K EagerName Bool} {rename : R} {keep : K}

theorem add_exact (all : ∀ n, keeps.call keep n = ok true) {n : Slice Std.U8} {k : Kind} {c : Option Std.U64} {v : Visit} {E E' : alloc.vec.Vec Eager}
    (run : bald_resolve_group_growing.eager.add_event names keeps n k c v (none, rename, keep) E = ok E') :
    ∃ e : Eager, E'.val = E.val ++ [e] ∧ e.1 = v ∧ e.2.2 = k ∧ if refers k then Named names rename n e.2.1.bytes else e.2.1.bytes = n := by
  unfold bald_resolve_group_growing.eager.add_event at run
  obtain ⟨o, renamed, run⟩ := bound run
  obtain ⟨m, made, run⟩ := bound run
  have run := (Straight.pass (all m) _).symm.trans run
  have pushed := PartialLoop.pushed _ run
  refine ⟨(v, m, k), pushed, rfl, rfl, ?_⟩
  unfold EagerName.new at made
  obtain ⟨b, h, made⟩ := bound made
  have h := GroupNotes.opened h
  obtain ⟨f, _, made⟩ := bound made
  cases ok_inj made
  subst h
  cases k with
  | StrongReference | WeakReference => exact ⟨o, renamed, rfl⟩
  | _ => cases ok_inj renamed; rfl

abbrev Walk := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Sym)

/-- The next item of a slice with its number. -/
theorem numbered_next {T : Type} {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)} {o it'}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it = ok (o, it')) :
    (LoopWalk.items it.iter = [] ∧ o = none) ∨ ∃ x, LoopWalk.items it.iter = x :: LoopWalk.items it'.iter ∧ o = some (it.count, x) ∧ it'.count.val = it.count.val + 1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  rcases LoopWalk.next_item it.iter with ⟨e, nx⟩ | ⟨x, i', e, nx⟩
  · have run := (Straight.pass nx _).symm.trans run
    cases ok_inj run
    exact .inl ⟨e, rfl⟩
  · have run := (Straight.pass nx _).symm.trans run
    obtain ⟨c, add, run⟩ := bound run
    cases ok_inj run
    exact .inr ⟨x, e, rfl, ParseRun.plus add⟩

/-- **An object's events are those of its global symbols**, in order. -/
theorem object_exact (all : ∀ n, keeps.call keep n = ok true) {obj : ObjectFile (σ := σ)} {v : Visit} {E E' : alloc.vec.Vec Eager}
    (run : bald_resolve_group_growing.eager.object_events (σ := σ) names keeps obj v (none, rename, keep) E = ok E') :
    ∃ l, E'.val = E.val ++ l ∧ List.Forall₂ (Said (σ := σ) names rename obj v) (obj.symbols.val.drop obj.first_global.val) l := by
  unfold bald_resolve_group_growing.eager.object_events at run
  obtain ⟨o, get, run⟩ := bound run
  have cut : (o = none ∧ obj.symbols.val.length < obj.first_global.val) ∨ ∃ g, o = some g ∧ g.val = obj.symbols.val.drop obj.first_global.val := by
    have get' : core.slice.index.SliceIndexRangeFromUsizeSlice.get { start := obj.first_global } obj.symbols = ok o := get
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get at get'
    by_cases le : obj.first_global.val ≤ obj.symbols.val.length
    · cases ok_inj ((ite_eq_left le).symm.trans get')
      exact .inr ⟨_, rfl, by simp only [Slice.drop, Slice.from_val]⟩
    · cases ok_inj ((ite_eq_right le).symm.trans get')
      exact .inl ⟨rfl, Nat.lt_of_not_le le⟩
  rcases cut with ⟨rfl, over⟩ | ⟨g, rfl, eg⟩
  · cases ok_inj run
    exact ⟨[], by simp, by rw [List.drop_eq_nil_of_le (by omega)]; exact .nil⟩
  rw [← eg]
  have run := (Straight.pass (x := (⟨g, 0⟩ : core.slice.iter.Iter Sym)) rfl _).symm.trans run
  have run := (Straight.pass (x := (⟨⟨g, 0⟩, 0#usize⟩ : Walk)) rfl _).symm.trans run
  unfold bald_resolve_group_growing.eager.object_events_loop at run
  refine PartialLoop.returns (inv := fun x : Walk × alloc.vec.Vec Eager => ∃ s l, g.val = s ++ LoopWalk.items x.1.iter ∧ x.2.val = E.val ++ l ∧ List.Forall₂ (Said (σ := σ) names rename obj v) s l)
    (post := fun E' => ∃ l, E'.val = E.val ++ l ∧ List.Forall₂ (Said (σ := σ) names rename obj v) g.val l) ?_ ⟨[], [], by simp [LoopWalk.items], by simp, .nil⟩ run
  clear run
  rintro ⟨it, F⟩ r ⟨s, l, split_, sofar, each⟩ body
  dsimp only at split_ sofar body
  unfold bald_resolve_group_growing.eager.object_events_loop.body at body
  obtain ⟨⟨o, it'⟩, nx, body⟩ := bound body
  rcases numbered_next nx with ⟨e, rfl⟩ | ⟨x, e, rfl, _⟩
  · cases ok_inj body
    rw [e, List.append_nil] at split_
    exact ⟨l, sofar, split_ ▸ each⟩
  · obtain ⟨⟨n, c⟩, named, body⟩ := bound body
    obtain ⟨n', called, named⟩ := bound named
    cases ok_inj named
    have body := (Straight.pass (kind_exact x) _).symm.trans body
    obtain ⟨F', add, body⟩ := bound body
    cases ok_inj body
    obtain ⟨y, more, h1, h2, h3⟩ := add_exact all add
    refine ⟨s ++ [x], l ++ [y], by rw [split_, e]; simp, by rw [more, sofar]; simp, ?_⟩
    exact List.rel_append each (.cons ⟨h1, h2, n, called, h3⟩ .nil)
#print axioms object_exact
end EagerRows
