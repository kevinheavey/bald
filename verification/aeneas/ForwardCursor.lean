import BinaryRead
import Straight

/-! A lookup that keeps a cursor finds the first item with a key, whatever the order of the queries. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator
namespace bald_binary_read
set_option linter.unusedSimpArgs false

section
variable {F K I T : Type} (fresh : core.ops.function.Fn F Unit I) (it : Iterator I T) (copy : core.marker.Copy T)
  (key : core.ops.function.Fn K T Std.Usize)

/-- `fresh` starts the same traversal each time, and `key` always gives an item the same key. -/
structure Steady (f : F) (k : K) (xs : List T) (keyOf : T → Std.Usize) : Prop where
  fresh : ∃ i, fresh.call f () = ok i ∧ it.Yields i xs
  key : ∀ x ∈ xs, key.call k x = ok (keyOf x)

/-- The items left for the cursor. -/
def Left (cursor : Option I) (rest : List T) : Prop :=
  match cursor with
  | none => rest = []
  | some i => it.Yields i rest

/-- A lookup that is ready for its next query. Its last result is right. While it moves forward, the cursor has passed
only items with keys up to the last query. -/
structure Ready (l : lookup.ForwardLookup F K I T) (xs : List T) (keyOf : T → Std.Usize) : Prop where
  steady : Steady fresh it key l.fresh l.key xs keyOf
  found : ∀ p, l.previous = some p → l.found = xs.find? fun x => keyOf x = p
  passed : l.forward = true → ∃ gone rest, xs = gone ++ rest ∧ Left it l.cursor rest ∧
    match l.previous with
    | none => gone = []
    | some p => ∀ x ∈ gone, (keyOf x).val ≤ p.val

theorem new_is_ready (f : F) (k : K) (xs : List T) (keyOf : T → Std.Usize) (steady : Steady fresh it key f k xs keyOf) :
    ∃ l, lookup.ForwardLookup.new fresh it copy key f k = ok l ∧ Ready fresh it key l xs keyOf := by
  obtain ⟨i,run,yields⟩ := steady.fresh
  refine ⟨⟨f,k,some i,none,true,none⟩,?_,⟨steady,by simp,fun _ => ⟨[],xs,rfl,yields,rfl⟩⟩⟩
  simp only [lookup.ForwardLookup.new,run,bind_ok]

/-- The forward scan stops at the first match. If it is still in order, it passed only small keys. -/
private theorem scan (wanted : Std.Usize) (keyOf : T → Std.Usize) (rest : List T) (l : lookup.ForwardLookup F K I T)
    (left : Left it l.cursor rest) (keys : ∀ x ∈ rest, key.call l.key x = ok (keyOf x)) :
    ∃ cursor forward, lookup.ForwardLookup.advance_loop it key l wanted =
        ok (rest.find? (fun x => keyOf x = wanted),l.fresh,l.key,cursor,l.previous,forward,l.found) ∧
      (forward = true → l.forward = true ∧ ∃ gone after, rest = gone ++ after ∧ Left it cursor after ∧
        ∀ x ∈ gone, (keyOf x).val ≤ wanted.val) := by
  induction rest generalizing l with
  | nil =>
    refine ⟨none,l.forward,?_,fun h => ⟨h,[],[],rfl,rfl,by simp⟩⟩
    unfold lookup.ForwardLookup.advance_loop
    rw [loop.eq_def]
    cases c : l.cursor with
    | none =>
      simp [lookup.ForwardLookup.advance_loop.body,c,core.option.Option.as_mut,core.option.Try.branch_mut,
        core.option.FromResidual.from_residual]
    | some i =>
      rw [c] at left
      cases left with | nil stop =>
      simp [lookup.ForwardLookup.advance_loop.body,c,core.option.Option.as_mut,core.option.Try.branch_mut,stop]
  | cons x rest ih =>
    simp only [List.forall_mem_cons] at keys
    cases c : l.cursor with
    | none => rw [c] at left; simp [Left] at left
    | some i =>
      rw [c] at left
      cases left with | @cons _ j _ _ step more =>
      by_cases is : keyOf x = wanted
      · refine ⟨some j,l.forward && decide (keyOf x ≤ wanted),?_,fun h => ⟨by simp_all,[x],rest,rfl,more,by simp [is]⟩⟩
        unfold lookup.ForwardLookup.advance_loop
        rw [loop.eq_def]
        simp [lookup.ForwardLookup.advance_loop.body,c,core.option.Option.as_mut,core.option.Try.branch_mut,step,keys.1,is]
      · obtain ⟨cursor,forward,run,inv⟩ := ih {l with cursor := some j, forward := l.forward && decide (keyOf x ≤ wanted)} more keys.2
        refine ⟨cursor,forward,?_,fun h => ?_⟩
        · rw [List.find?_cons_of_neg (by simpa using is),← run]
          unfold lookup.ForwardLookup.advance_loop
          rw [loop.eq_def]
          simp [lookup.ForwardLookup.advance_loop.body,c,core.option.Option.as_mut,core.option.Try.branch_mut,step,keys.1,is]
        · obtain ⟨f,gone,after,split,left,low⟩ := inv h
          simp only [Bool.and_eq_true,decide_eq_true_eq] at f
          exact ⟨f.1,x :: gone,after,by rw [split]; rfl,left,List.forall_mem_cons.mpr ⟨f.2,low⟩⟩

/-- Every query gives the first item with its key, as a search from the start would, and leaves the lookup ready. -/
theorem find_is_first (l : lookup.ForwardLookup F K I T) (xs : List T) (keyOf : T → Std.Usize)
    (ready : Ready fresh it key l xs keyOf) (wanted : Std.Usize) :
    ∃ l', lookup.ForwardLookup.find fresh it copy key l wanted = ok (xs.find? fun x => keyOf x = wanted,l') ∧
      Ready fresh it key l' xs keyOf := by
  have repeated : core.option.PartialEqOption.eq core.cmp.PartialEqUsize l.previous (some wanted) =
      ok (decide (l.previous = some wanted)) := by
    cases l.previous <;> simp [core.option.PartialEqOption.eq]
  have rises : core.option.Option.is_none_or (lookup.ForwardLookup.find.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool
      fresh it copy key) l.previous wanted = ok (l.previous.all fun p => decide (p.val < wanted.val)) := by
    cases l.previous <;> simp [core.option.Option.is_none_or,
      lookup.ForwardLookup.find.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once]
  unfold lookup.ForwardLookup.find
  simp only [repeated,rises,bind_ok]
  by_cases same : l.previous = some wanted
  · exact ⟨l,by simp [same,ready.found _ same],ready⟩
  simp only [same,decide_false,Bool.false_eq_true,ite_false]
  by_cases go : (l.forward && l.previous.all fun p => decide (p.val < wanted.val)) = true
  · rw [ite_eq_left go]
    simp only [Bool.and_eq_true] at go
    obtain ⟨gone,rest,split,left,low⟩ := ready.passed go.1
    have missed : ∀ x ∈ gone, (keyOf x).val < wanted.val := by
      intro x h
      cases p : l.previous with
      | none => rw [p] at low; simp only at low; subst low; simp at h
      | some p' =>
        rw [p] at low go
        have := low x h
        simp at go
        omega
    have first : (xs.find? fun x => keyOf x = wanted) = rest.find? fun x => keyOf x = wanted := by
      rw [split,List.find?_append,List.find?_eq_none.mpr]
      · rfl
      · intro x h e
        have := missed x h
        simp only [decide_eq_true_eq] at e
        rw [e] at this
        omega
    obtain ⟨cursor,forward,run,inv⟩ := scan it key wanted keyOf rest
      {l with previous := some wanted, forward := l.forward && l.previous.all fun p => decide (p.val < wanted.val)} left
      (fun x h => ready.steady.key x (by rw [split]; simp [h]))
    refine ⟨⟨l.fresh,l.key,cursor,some wanted,forward,rest.find? fun x => keyOf x = wanted⟩,?_,⟨ready.steady,?_,fun h => ?_⟩⟩
    · simp only [lookup.ForwardLookup.advance,run,bind_ok,first,bind_tc_ok,uncurry_apply_pair]
    · rintro p ⟨⟩; exact first.symm
    · obtain ⟨-,g,after,split',left,low'⟩ := inv h
      refine ⟨gone ++ g,after,by rw [split,split',List.append_assoc],left,fun x h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact Nat.le_of_lt (missed x h)
      · exact low' x h
  · rw [ite_eq_right go]
    obtain ⟨i,run,yields⟩ := ready.steady.fresh
    obtain ⟨j,search,-⟩ := yields.find
      (lookup.ForwardLookup.find.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3Clause1_ItemBool fresh it copy key)
      (l.key,wanted) (fun x => keyOf x = wanted) (fun x h => by
        simp [lookup.ForwardLookup.find.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3Clause1_ItemBool.call_mut,ready.steady.key x h])
    refine ⟨⟨l.fresh,l.key,l.cursor,some wanted,l.forward && l.previous.all (fun p => decide (p.val < wanted.val)),
      xs.find? (fun x => keyOf x = wanted)⟩,?_,⟨ready.steady,?_,fun h => absurd h go⟩⟩
    · simp only [run,search,bind_ok,bind_tc_ok,uncurry_apply_pair]
    · rintro p ⟨⟩; rfl

end

/-- Three numbers that are their own keys, in no order. -/
def three : List Std.Usize := [5#usize,9#usize,5#usize]
def start : core.ops.function.Fn Unit Unit (core.array.iter.IntoIter Std.Usize 3#usize) := ⟨⟨⟨fun _ _ => ok ⟨three⟩⟩,fun f _ => ok (⟨three⟩,f)⟩,fun _ _ => ok ⟨three⟩⟩
def self : core.ops.function.Fn Unit Std.Usize Std.Usize := ⟨⟨⟨fun _ x => ok x⟩,fun f x => ok (x,f)⟩,fun _ x => ok x⟩

/-- A query for the second number finds it. -/
theorem second_found : ∃ l l', lookup.ForwardLookup.new start (IteratorIntoIterArray Std.Usize 3#usize) core.marker.CopyUsize self () () = ok l ∧
    lookup.ForwardLookup.find start (IteratorIntoIterArray Std.Usize 3#usize) core.marker.CopyUsize self l 9#usize = ok (some 9#usize,l') := by
  obtain ⟨l,made,ready⟩ := new_is_ready start (IteratorIntoIterArray Std.Usize 3#usize) core.marker.CopyUsize self () () three id
    ⟨⟨_,rfl,Iterator.Yields.ofArray _ _⟩,fun _ _ => rfl⟩
  obtain ⟨l',run,_⟩ := find_is_first start (IteratorIntoIterArray Std.Usize 3#usize) core.marker.CopyUsize self l three id ready 9#usize
  exact ⟨l,l',made,run.trans (by simp [three])⟩

#print axioms new_is_ready
#print axioms find_is_first
end bald_binary_read
