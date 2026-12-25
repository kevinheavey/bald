import NameHeads
import NameOrdinals

/-! The providers of a name that several archives have. The list has the first member of each archive that defines the
name, with the first of that archive whose definition is real. Members come in the order of the inputs, so a new one is
in the last archive of the list or after it. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_shard
open bald_resolve_lazy_shard.bald_resolve_lazy_providers bald_resolve_lazy_shard.bald_resolve_scan_order
open NameHeads (Row push rows heads strong Rowed)
namespace NameProviders
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The input number of a member. It is stored with one added. -/
def number (m : MemberIndex) : Nat := m.inner.val.val - 1

theorem number_inj {a b : MemberIndex} (h : number a = number b) : a = b := by
  obtain ⟨⟨x, hx⟩⟩ := a
  obtain ⟨⟨y, hy⟩⟩ := b
  have hx' : x.val ≠ 0 := fun e => hx (by scalar_tac)
  have hy' : y.val ≠ 0 := fun e => hy (by scalar_tac)
  simp only [number] at h
  have : x = y := (UScalar.eq_equiv _ _).mpr (by omega)
  subst this
  rfl

theorem index_exact (m : MemberIndex) : ∃ u, m.index = ok u ∧ u.val = number m := by
  obtain ⟨⟨x, hx⟩⟩ := m
  have pos : 1 ≤ x.val := by
    rcases Nat.eq_zero_or_pos x.val with h | h
    · exact (hx (by scalar_tac)).elim
    · exact h
  obtain ⟨y, sub, wrap, ey⟩ := Straight.minus32 x 1#u32 pos
  refine ⟨UScalar.cast .Usize y, ?_, ?_⟩
  · unfold MemberIndex.index
    simp only [core.num.nonzero.NonZero.get, bind_ok]
    first | exact Straight.pass sub _ | exact Straight.pass (congrArg ok wrap) _
  · rw [Std.U32.cast_Usize_val_eq]
    simp only [number]
    have : (1#u32).val = 1 := rfl
    omega

theorem number_eq (a b : MemberIndex) : a.inner.val.val = b.inner.val.val ↔ number a = number b := by
  have hx : a.inner.val.val ≠ 0 := fun e => a.inner.property (by scalar_tac)
  have hy : b.inner.val.val ≠ 0 := fun e => b.inner.property (by scalar_tac)
  simp only [number]
  omega

theorem other_exact (a b : MemberIndex) :
    core.cmp.PartialEq.ne.trait_default MemberIndex.Insts.CoreCmpPartialEqMemberIndex a b = ok (decide (number a ≠ number b)) := by
  have same : MemberIndex.Insts.CoreCmpPartialEqMemberIndex.eq a b = ok (decide (number a = number b)) := by
    show ok (decide (a.inner.val = b.inner.val)) = _
    exact congrArg ok (decide_eq_decide.mpr ((UScalar.eq_equiv _ _).trans (number_eq a b)))
  unfold core.cmp.PartialEq.ne.trait_default
  refine (Straight.pass same _).trans ?_
  by_cases h : number a = number b <;> simp [h]

/-- The first member of an input's archive. Inputs outside the link stand alone. -/
def start (o : ScanOrder) (i : Nat) : Nat := (o.start.val[i]?.map (·.val)).getD i

theorem start_exact (o : ScanOrder) (i : Std.Usize) (h : i.val < o.start.val.length) : ∃ u, o.archive_start i = ok u ∧ u.val = start o i.val := by
  refine ⟨UScalar.cast .Usize o.start.val[i.val], ?_, ?_⟩
  · unfold ScanOrder.archive_start
    refine Straight.pass (x := o.start.val[i.val]) ?_ _
    rw [alloc.vec.Vec.index_slice_index]
    obtain ⟨x, run, e⟩ := Straight.result (alloc.vec.Vec.index_usize_spec o.start i h)
    rw [run, e]
  · rw [Std.U32.cast_Usize_val_eq]
    simp [start, h]

def view (p : Provider) : Row := (number p.member, p.strong.map number)

/-- The start of the archive of a member. -/
theorem archive_exact (o : ScanOrder) (m : MemberIndex) (h : number m < o.start.val.length) :
    ∃ i s, m.index = ok i ∧ i.val = number m ∧ o.archive_start i = ok s ∧ s.val = start o (number m) := by
  obtain ⟨i, run, e⟩ := index_exact m
  obtain ⟨s, go, es⟩ := start_exact o i (e ▸ h)
  exact ⟨i, s, run, e, go, e ▸ es⟩

theorem tail_exact {T : Type} (v : alloc.vec.Vec T) : core.slice.Slice.last v.deref = ok v.val.getLast? := by
  simp [core.slice.Slice.last, alloc.vec.Vec.deref]

/-- The list after a new member, and whether the member is another one of an archive that has the name. -/
theorem insert_exact (o : ScanOrder) (list : alloc.vec.Vec Provider) (m : MemberIndex) (real : Bool)
    (inside : number m < o.start.val.length) (within : ∀ p ∈ list.val, number p.member < o.start.val.length)
    (last : ∀ p, list.val.getLast? = some p → number p.member ≤ number m ∧ ∀ s, p.strong = some s → number s ≤ number m)
    (room : list.val.length < Usize.max) :
    ∃ dup next, insert o list m real = ok (dup, next) ∧ next.val.map view = push (start o) (list.val.map view) (number m, real) ∧
      (dup = true ↔ ∃ h, (list.val.map view).getLast?.map (·.1) = some h ∧ start o h = start o (number m) ∧ h ≠ number m) := by
  obtain ⟨i, a, iRun, ei, aRun, ea⟩ := archive_exact o m inside
  have put (index : Std.Usize) (at_ : index.val = list.val.length) :
      ∃ next, alloc.vec.Vec.insert list index { member := m, strong := if real then some m else none } = ok next ∧
        next.val.map view = list.val.map view ++ [(number m, NameHeads.real (number m, real))] := by
    obtain ⟨next, run, e⟩ := Straight.result (alloc.vec.Vec.insert_spec list index { member := m, strong := if real then some m else none }
      (Nat.le_of_eq at_) room)
    refine ⟨next, run, ?_⟩
    rw [e, at_, List.insertIdx_length_self, List.map_append]
    cases real <;> rfl
  have then_ : core.bool.Bool.then_some real m = ok (if real then some m else none) := by cases real <;> rfl
  unfold bald_resolve_lazy_providers.insert
  rcases List.eq_nil_or_concat list.val with nil | ⟨front, p, e⟩
  · obtain ⟨next, run, en⟩ := put 0#usize (by rw [nil]; rfl)
    refine ⟨false, next, ?_, ?_, ?_⟩
    · refine (Straight.pass iRun _).trans ((Straight.pass aRun _).trans ?_)
      refine (Straight.pass (x := none) (by rw [tail_exact, nil]; rfl) _).trans ?_
      refine (Straight.pass (x := core.result.Result.Err 0#usize) rfl _).trans ?_
      refine (Straight.pass then_ _).trans ?_
      exact (Straight.pass run _).trans rfl
    · rw [en, nil]; rfl
    · simp [nil]
  · rw [List.concat_eq_append] at e
    have final : list.val.getLast? = some p := by rw [e]; simp
    obtain ⟨low, lowStrong⟩ := last p final
    obtain ⟨j, b, jRun, ej, bRun, eb⟩ := archive_exact o p.member (within p (by rw [e]; simp))
    have size : list.val.length = front.length + 1 := by rw [e]; simp
    by_cases same : b = a
    · have same' : start o (number p.member) = start o (number m) := by rw [← ea, ← eb, same]
      obtain ⟨z, sub, wrap, ez⟩ := Straight.minusSize (alloc.vec.Vec.len list) 1#usize (by
        show 1 ≤ list.val.length; omega)
      have ez : z.val = front.length := by
        have : z.val = list.val.length - 1 := ez
        omega
      obtain ⟨⟨q, back⟩, get, eq_, eback⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec list z (by show z.val < list.val.length; omega))
      have eq_ : q = p := by simp only [eq_, ez, e]; simp
      have eback : back = list.set z := eback
      subst eq_ eback
      have dup := other_exact q.member m
      have notLess : ¬ i < j := by
        show ¬ i.val < j.val
        rw [ei, ej]; omega
      have none_or : core.option.Option.is_none_or insert.closure_1.Insts.CoreOpsFunctionFnOnceTupleMemberIndexBool q.strong m =
          ok q.strong.isNone := by
        cases h : q.strong with
        | none => rfl
        | some s =>
          obtain ⟨x, xRun, ex⟩ := index_exact s
          have := lowStrong s h
          show insert.closure_1.Insts.CoreOpsFunctionFnOnceTupleMemberIndexBool.call_once m s = _
          unfold insert.closure_1.Insts.CoreOpsFunctionFnOnceTupleMemberIndexBool.call_once
          refine (Straight.pass iRun _).trans ((Straight.pass xRun _).trans ?_)
          have : ¬ i < x := by show ¬ i.val < x.val; rw [ei, ex]; omega
          simp [this]
      let after : Provider := { member := q.member, strong := if real then q.strong.or (some m) else q.strong }
      refine ⟨decide (number q.member ≠ number m), list.set z after, ?_, ?_, ?_⟩
      · refine (Straight.pass iRun _).trans ((Straight.pass aRun _).trans ?_)
        refine (Straight.pass (x := some q) (by rw [tail_exact, final]) _).trans ?_
        refine (Straight.pass (x := core.result.Result.Ok z) ?_ _).trans ?_
        · refine (Straight.pass jRun _).trans ((Straight.pass bRun _).trans ?_)
          rw [ite_eq_left same]
          first | exact Straight.pass sub _ | exact Straight.pass (congrArg ok wrap) _
        · refine (Straight.pass (x := (q, list.set z)) ?_ _).trans ?_
          · rw [alloc.vec.Vec.index_mut_slice_index]; exact get
          · refine (Straight.pass dup _).trans ((Straight.pass jRun _).trans ?_)
            rw [ite_eq_right notLess]
            refine (Straight.pass rfl _).trans ?_
            cases real with
            | false => rfl
            | true =>
              rw [ite_eq_left rfl]
              refine (Straight.pass none_or _).trans ?_
              cases h : q.strong <;> simp [after, h]
      · have : (list.set z after).val = front ++ [after] := by
          rw [alloc.vec.Vec.set_val_eq, e, ez]; simp
        rw [this, e]
        cases real <;> cases h : q.strong <;> simp [push, view, same', after, h, NameHeads.real]
      · rw [e]
        simp [view, same']
    · have differ : ¬ start o (number p.member) = start o (number m) := fun c => same ((UScalar.eq_equiv _ _).mpr (by rw [ea, eb, c]))
      have more : i > j := by
        show j.val < i.val
        rw [ei, ej]
        exact Nat.lt_of_le_of_ne low fun c => differ (by rw [c])
      obtain ⟨next, run, en⟩ := put (alloc.vec.Vec.len list) rfl
      refine ⟨false, next, ?_, ?_, ?_⟩
      · refine (Straight.pass iRun _).trans ((Straight.pass aRun _).trans ?_)
        refine (Straight.pass (x := some p) (by rw [tail_exact, final]) _).trans ?_
        refine (Straight.pass (x := core.result.Result.Err (alloc.vec.Vec.len list)) ?_ _).trans ?_
        · refine (Straight.pass jRun _).trans ((Straight.pass bRun _).trans ?_)
          rw [ite_eq_right same, ite_eq_left more]
        · refine (Straight.pass then_ _).trans ?_
          exact (Straight.pass run _).trans rfl
      · rw [en, e]
        simp [push, view, differ]
      · rw [e]
        simp [view, differ]

/-- The list of one provider that a name starts with. -/
theorem first_exact (o : ScanOrder) (md : Metadata) (inside : number md.any_member < o.start.val.length)
    (within : ∀ m, md.real_member = some m → number m < o.start.val.length) :
    ∃ p, first o md = ok p ∧ p.member = md.any_member ∧
      p.strong = md.real_member.filter fun m => decide (start o (number m) = start o (number md.any_member)) := by
  obtain ⟨i, a, iRun, ei, aRun, ea⟩ := archive_exact o _ inside
  refine ⟨⟨md.any_member, md.real_member.filter fun m => decide (start o (number m) = start o (number md.any_member))⟩, ?_, rfl, rfl⟩
  unfold first
  refine (Straight.pass (x := md.real_member.filter fun m => decide (start o (number m) = start o (number md.any_member))) ?_ _).trans rfl
  cases h : md.real_member with
  | none => rfl
  | some m =>
    obtain ⟨j, b, jRun, ej, bRun, eb⟩ := archive_exact o _ (within m h)
    have call : first.closure.Insts.CoreOpsFunctionFnOnceTupleShared3MemberIndexBool.call_once (o, md.any_member) m =
        ok (decide (start o (number m) = start o (number md.any_member))) := by
      unfold first.closure.Insts.CoreOpsFunctionFnOnceTupleShared3MemberIndexBool.call_once
      refine (Straight.pass jRun _).trans ((Straight.pass bRun _).trans ((Straight.pass iRun _).trans ((Straight.pass aRun _).trans ?_)))
      exact congrArg ok (decide_eq_decide.mpr ((UScalar.eq_equiv _ _).trans (by rw [ea, eb])))
    unfold core.option.Option.filter
    refine (Straight.pass call _).trans ?_
    by_cases k : start o (number m) = start o (number md.any_member) <;> simp [Option.filter, k]

#print axioms insert_exact
#print axioms first_exact
end NameProviders
