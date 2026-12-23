import LayoutBinMergeDedup
import PartialLoop

/-! The hash table for giant links. It never reads the bytes of an entry, so
all it can promise is that an old place belongs to a fragment with the same
hashes and length. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table
variable {σ : Type} [Foreign σ]

abbrev Slots := alloc.vec.Vec (Option Slot)

/-- Every written slot satisfies this. -/
def Among (entries : Slot → Prop) (slots : Slots) : Prop :=
  ∀ (i : Nat) s, slots.val[i]? = some (some s) → entries s

theorem Among.write {entries : Slot → Prop} {slots after : Slots} {s : Slot} (old : Among entries slots) (new : entries s)
    {i : Nat} (eq : after.val = slots.val.set i (some s)) : Among entries after := by
  intro j x at_
  rw [eq,List.getElem?_set] at at_
  split at at_
  · split at at_
    · cases at_; exact new
    · cases at_
  · exact old j x at_

theorem Among.imp {p q : Slot → Prop} {slots : Slots} (h : Among p slots) (weaker : ∀ s, p s → q s) : Among q slots :=
  fun i s at_ => weaker s (h i s at_)

theorem empty_slots_among (n : Std.Usize) (entries : Slot → Prop) : Gives (empty_slots n) (Among entries) := by
  intro v ran i s at_
  have each : alloc.vec.Vec.generate (P.Insts.CoreOpsFunctionFnMutTupleMaybeUninit Slot) (n.val - 0)
      (core.mem.maybe_uninit.MaybeUninit.uninit Slot) = ok (List.replicate (n.val - 0) none) :=
    alloc.vec.Vec.generate.constant _ _ _ _ rfl
  have made := alloc.vec.Vec.resize_with.eq _ (alloc.vec.Vec.with_capacity (Option Slot) n) n _ each (List.length_replicate ..)
  have made : empty_slots n = _ := made
  rw [made] at ran
  have eq := congrArg alloc.vec.Vec.val (show _ = v by simpa using ran)
  have none_ : (alloc.vec.Vec.with_capacity (Option Slot) n).val = [] := by simp [alloc.vec.Vec.with_capacity]
  rw [← eq] at at_
  simp only [alloc.vec.Vec.from_val,none_] at at_
  simp [List.getElem?_replicate] at at_

theorem next_slot {T : Type} {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)} :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it) fun r =>
      r.2.iter.slice = it.iter.slice ∧ ∀ p, r.1 = some p → ∃ i : Nat, it.iter.slice.val[i]? = some p.2 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine Gives.step fun x ran => ?_
  obtain ⟨same,_,found⟩ := next_element x ran
  obtain ⟨o,rest⟩ := x
  cases o with
  | none => exact Gives.ret ⟨same,fun p eq => by cases eq⟩
  | some y =>
    refine Gives.step fun c _ => Gives.ret ⟨same,fun p eq => ?_⟩
    cases eq
    exact ⟨_,(found y rfl).1⟩

theorem grow_among (t : Table) (entries : Slot → Prop) (h : Among entries t.slots) :
    Gives (Table.grow t) fun r => Among entries r.slots := by
  unfold Table.grow
  simp only [lift,bind_ok]
  refine Gives.step fun n _ => Gives.step fun slots made => Gives.step fun m _ => Gives.step fun occupied _ => ?_
  refine Gives.step fun it start => Gives.step fun all first => Gives.step fun r ran => Gives.ret ?_
  have source : all.iter.slice.val = t.slots.val := by
    have one : it = ⟨alloc.vec.Vec.deref t.slots,0⟩ := by
      have : ok ⟨alloc.vec.Vec.deref t.slots,0⟩ = ok it := start
      simpa using this.symm
    have two : all.iter = it := by
      have := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec
        (core.iter.traits.iterator.IteratorSliceIter (Option Slot)) it)
      obtain ⟨e,run,eq,_⟩ := this
      rw [show _ = ok all from first] at run
      have : all = e := by simpa using run
      rw [this,eq]
    rw [two,one]
    simp [alloc.vec.Vec.deref]
  have base := empty_slots_among _ entries slots made
  refine Gives.loops (post := fun r => Among entries r.1) (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Option Slot)) × Slots ×
    alloc.vec.Vec Std.U64 => x.1.iter.slice.val = t.slots.val ∧ Among entries x.2.1) ?_ ⟨source,base⟩ r ran
  rintro ⟨iter,now,bits⟩ ⟨same,among⟩
  unfold Table.grow_loop0.body
  simp only [lift,bind_ok]
  refine Gives.step fun x next => ?_
  obtain ⟨kept,found⟩ := next_slot x next
  obtain ⟨o,rest⟩ := x
  cases o with
  | none => exact Gives.ret among
  | some p =>
    obtain ⟨old,slot⟩ := p
    obtain ⟨i,at_⟩ := found _ rfl
    refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => ?_
    maybe_shl
    split
    · exact Gives.ret ⟨by rw [kept]; exact same,among⟩
    · refine Gives.step fun s here => ?_
      have : slot = some s := by
        cases slot with
        | none => simp [core.mem.maybe_uninit.MaybeUninit.assume_init_ref] at here
        | some y => simpa [core.mem.maybe_uninit.MaybeUninit.assume_init_ref] using here
      have mine : entries s := h i s (by rw [← same,at_,this])
      maybe_sub
      refine Gives.step fun _ _ => Gives.step fun cell cell_ => ?_
      obtain ⟨_,set⟩ := got_mut cell cell_
      refine Gives.step fun w write => ?_
      have : w = (s,some) := by simpa [core.mem.maybe_uninit.MaybeUninit.write] using write.symm
      subst this
      refine Gives.step fun _ _ => ?_
      maybe_shl
      refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret ?_
      exact ⟨by rw [kept]; exact same,among.write mine (set _)⟩

/-- An entry that may supply a fragment with these hashes and this length. -/
structure Serves (check : Bool) (hash hash2 : Std.U64) (len : Nat) (align : Std.U64) (s : Slot) : Prop where
  hash : s.hash = hash
  hash2 : s.hash2 = hash2
  len : s.len.val = len
  aligned : check = true → s.out.val &&& (align.val - 1) = 0

/-- The place that the table makes for a new fragment. -/
def fresh (hash hash2 : Std.U64) (fragment : Slice Std.U8) (out : Std.U64) : Slot :=
  ⟨hash,hash2,UScalar.cast .U32 (Slice.len fragment),UScalar.cast .U32 out⟩

/-- Either an old entry serves the fragment, or it gets a new place at the end. -/
theorem get_or_insert_sound (check : Bool) (t : Table) (hash hash2 : Std.U64) (fragment : Slice Std.U8)
    (align end_ : Std.U64) (some_ : 0 < align.val) (entries : Slot → Prop) (h : Among entries t.slots) :
    Gives (Table.get_or_insert check t (hash,hash2) fragment align end_) fun r =>
      (r.1.2 = false ∧ r.2.2 = end_ ∧ Among entries r.2.1.slots ∧
        ∃ s, entries s ∧ Serves check hash hash2 fragment.val.length align s ∧ s.out.val = r.1.1.val) ∨
      (r.1.2 = true ∧ bald_arithmetic.align_up_pow2 end_ align = ok r.1.1 ∧
        Sum r.1.1 (UScalar.cast .U64 (Slice.len fragment)) r.2.2 ∧
        Among (fun s => entries s ∨ s = fresh hash hash2 fragment r.1.1) r.2.1.slots) := by
  unfold Table.get_or_insert
  simp only [lift,bind_ok]
  maybe_sub
  refine Gives.step fun r ran => Gives.ret ?_
  refine Gives.loops (post := fun r => (r.2.1 = false ∧ r.2.2.2.2.2 = end_ ∧ Among entries r.2.2.1 ∧
        ∃ s, entries s ∧ Serves check hash hash2 fragment.val.length align s ∧ s.out.val = r.1.val) ∨
      (r.2.1 = true ∧ bald_arithmetic.align_up_pow2 end_ align = ok r.1 ∧
        Sum r.1 (UScalar.cast .U64 (Slice.len fragment)) r.2.2.2.2.2 ∧
        Among (fun s => entries s ∨ s = fresh hash hash2 fragment r.1) r.2.2.1))
    (fun x : Slots × alloc.vec.Vec Std.U64 × Std.Usize × Std.Usize => Among entries x.1) ?_ h r ran
  rintro ⟨now,bits,used,index⟩ among
  dsimp only [uncurry]
  unfold Table.get_or_insert_loop.body
  simp only [lift,bind_ok]
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => ?_
  maybe_shl
  split
  · maybe_mul
    refine Gives.step fun _ _ => ?_
    split
    · refine Gives.step fun t' grown => ?_
      maybe_sub
      exact Gives.ret (grow_among _ entries among t' grown)
    · refine Gives.step fun out place => ?_
      have finish (l : Std.U64) (sum : Sum out (UScalar.cast .U64 (Slice.len fragment)) l)
          (v3 : Slots) (set : v3.val = now.val.set index.val (some (fresh hash hash2 fragment out))) :
          Sum out (UScalar.cast .U64 (Slice.len fragment)) l ∧
            Among (fun s => entries s ∨ s = fresh hash hash2 fragment out) v3 :=
        ⟨sum,(among.imp fun _ h => Or.inl h).write (Or.inr rfl) set⟩
      first
        | refine Gives.step fun l sum => ?_
          replace sum : Sum out (UScalar.cast .U64 (Slice.len fragment)) l := Or.inl sum
          refine Gives.step fun cell cell_ => ?_
          obtain ⟨_,set⟩ := got_mut cell cell_
          refine Gives.step fun w write => ?_
          have : w = (fresh hash hash2 fragment out,some) := by
            simpa [core.mem.maybe_uninit.MaybeUninit.write,fresh] using write.symm
          subst this
          maybe_shl
          refine Gives.step fun _ _ => ?_
          maybe_add
          exact Gives.ret (Or.inr ⟨rfl,place,finish _ sum _ (set _)⟩)
        | refine Gives.step fun cell cell_ => ?_
          obtain ⟨_,set⟩ := got_mut cell cell_
          refine Gives.step fun w write => ?_
          have : w = (fresh hash hash2 fragment out,some) := by
            simpa [core.mem.maybe_uninit.MaybeUninit.write,fresh] using write.symm
          subst this
          maybe_shl
          refine Gives.step fun _ _ => ?_
          exact Gives.ret (Or.inr ⟨rfl,place,finish _ (Or.inr rfl) _ (set _)⟩)
  · refine Gives.step fun mu at_ => Gives.step fun s here => ?_
    have : mu = some s := by
      cases mu with
      | none => simp [core.mem.maybe_uninit.MaybeUninit.assume_init_ref] at here
      | some y => simpa [core.mem.maybe_uninit.MaybeUninit.assume_init_ref] using here
    have mine : entries s := among _ s (by rw [got mu at_,this])
    split
    swap
    · maybe_add
      maybe_sub
      exact Gives.ret among
    split
    swap
    · maybe_add
      maybe_sub
      exact Gives.ret among
    split
    swap
    · maybe_add
      maybe_sub
      exact Gives.ret among
    rename_i one two three
    have size : s.len.val = fragment.val.length := by
      have := congrArg UScalar.val three
      simpa using this
    have place : (UScalar.cast UScalarTy.U64 s.out).val = s.out.val := by simp
    split
    · rename_i check_
      have finish (m : Std.U64) (less : m.val = align.val - 1)
          (zero : UScalar.cast UScalarTy.U64 s.out &&& m = 0#u64) : s.out.val &&& (align.val - 1) = 0 := by
        have := congrArg UScalar.val zero
        simpa [less] using this
      obtain ⟨m,ran,wraps,less⟩ := Straight.minus64 align 1#u64 (by scalar_tac)
      have less : m.val = align.val - 1 := by simpa using less
      simp only [ran,wraps,bind_ok]
      split
      · rename_i zero
        exact Gives.ret (Or.inl ⟨rfl,rfl,among,s,mine,⟨one,two,size,fun _ => finish m less zero⟩,place.symm⟩)
      · maybe_add
        maybe_sub
        exact Gives.ret among
    · rename_i no
      exact Gives.ret (Or.inl ⟨rfl,rfl,among,s,mine,⟨one,two,size,fun yes => absurd yes no⟩,place.symm⟩)

#print axioms get_or_insert_sound
end bald_layout_bin_merge_dedup
