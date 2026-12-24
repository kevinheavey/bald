import EhFrameRuns
import Straight
import LoopRounds

/-! Each FDE of an input section keeps its own CIE. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_runs
namespace FrameCies

/-- **`owner` is the CIE offset that an FDE's pointer means**: the field at `pos+4` minus the pointer. -/
theorem owner_exact (pos pointer : Std.U32) : ∃ r, cies.owner pos pointer = ok r ∧
    ∀ at_ : Std.U64, r = some at_ ↔ at_.val+pointer.val = pos.val+4 := by
  have wide (x : Std.U32) : (UScalar.cast .U64 x : Std.U64).val = x.val := by simp
  obtain ⟨field,plus,wrap,is⟩ := Straight.plus64 (UScalar.cast .U64 pos) 4#u64 (by rw [wide]; scalar_tac)
  have is : field.val = pos.val+4 := by rw [is,wide]; rfl
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro plus wrap) @pure_
  by_cases back : pointer.val ≤ field.val
  · obtain ⟨at_,sub,wrap',left⟩ := Straight.minus64 field (UScalar.cast .U64 pointer) (by rw [wide]; exact back)
    have both' := And.intro sub wrap'
    have left : at_.val = field.val-pointer.val := by rw [left,wide]
    have yes : (UScalar.cast .U64 pointer : Std.U64) ≤ field := by rw [UScalar.le_equiv,wide]; exact back
    refine ⟨some at_,by simp only [cies.owner,both,bind_ok,yes,ite_true,both'],fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
    · cases h; omega
    · exact congrArg some (UScalar.eq_of_val_eq (by omega))
  · have no : ¬(UScalar.cast .U64 pointer : Std.U64) ≤ field := by rw [UScalar.le_equiv,wide]; exact back
    refine ⟨none,by simp only [cies.owner,both,bind_ok,no,ite_false],fun x => ⟨(fun h => by cases h),(fun h => by omega)⟩⟩

variable {C : Type}

/-- `near` has the first and the last of the CIEs that the walk has met. -/
def Knows (near : cies.Near C) (met : List (Std.U32 × C)) : Prop := near.first = met.head? ∧ near.last = met.getLast?

theorem add_knows (copy : core.marker.Copy C) {near : cies.Near C} {met : List (Std.U32 × C)} (knows : Knows near met) (at_ : Std.U32)
    (cie : C) : ∃ next, cies.Near.add copy near at_ cie = ok next ∧ Knows next (met ++ [(at_,cie)]) := by
  obtain ⟨first,last⟩ := near
  obtain ⟨rfl,rfl⟩ := knows
  cases met with
  | nil => exact ⟨⟨some (at_,cie),some (at_,cie)⟩,by simp [cies.Near.add],by simp [Knows]⟩
  | cons x xs => exact ⟨⟨some x,some (at_,cie)⟩,by simp [cies.Near.add],by simp,(by rw [List.getLast?_append]; rfl)⟩

/-- **An FDE gets the CIE at the offset that it names**, and none if there is none. -/
theorem find_exact {T : Type} (copy : core.marker.Copy C) (inst : cies.Table T C) (table : T) {near : cies.Near C}
    {met : List (Std.U32 × C)} (knows : Knows near met) (once : ∀ o c c', (o,c) ∈ met → (o,c') ∈ met → c = c') (at_ : Std.U32)
    (holds : ∃ r, inst.find table at_ = ok r ∧ ∀ c, r = some c ↔ (at_,c) ∈ met) :
    ∃ r, cies.Near.find copy inst near table at_ = ok r ∧ ∀ c, r = some c ↔ (at_,c) ∈ met := by
  obtain ⟨first,last⟩ := near
  obtain ⟨one,two⟩ := knows
  obtain ⟨r,run,is⟩ := holds
  simp only at one two
  have hit {c : C} (m : (at_,c) ∈ met) : ∀ c', some c = some c' ↔ (at_,c') ∈ met := fun c' =>
    ⟨fun h => by cases h; exact m,fun h => congrArg some (once _ _ _ m h)⟩
  cases first with
  | none =>
    cases last with
    | none => exact ⟨r,by simp [cies.Near.find,run],is⟩
    | some p =>
      obtain ⟨o,c⟩ := p
      by_cases same : o = at_
      · subst same
        exact ⟨some c,by simp [cies.Near.find],hit (List.mem_of_getLast? two.symm)⟩
      · exact ⟨r,by simp [cies.Near.find,same,run],is⟩
  | some p =>
    obtain ⟨o,c⟩ := p
    by_cases same : o = at_
    · subst same
      exact ⟨some c,by simp [cies.Near.find],hit (List.mem_of_head? one.symm)⟩
    · cases last with
      | none => exact ⟨r,by simp [cies.Near.find,same,run],is⟩
      | some q =>
        obtain ⟨o',c'⟩ := q
        by_cases same' : o' = at_
        · subst same'
          exact ⟨some c',by simp [cies.Near.find,same],hit (List.mem_of_getLast? two.symm)⟩
        · exact ⟨r,by simp [cies.Near.find,same,same',run],is⟩

/-! GNU ld drops CIEs that no FDE uses once it has dropped an FDE. -/

/-- The records answer from this list, which has the CIE of each FDE. -/
structure Lists {R : Type} (inst : cies.Owned R) (records : R) (owners : List (Option Std.U32)) : Prop where
  count : ∃ n, inst.count records = ok n ∧ n.val = owners.length
  cie : ∀ (i : Std.Usize) o, owners[i.val]? = some o → inst.cie records i = ok o

/-- Some FDE names this CIE. -/
def named (owners : List (Option Std.U32)) (c : Nat) : Bool := owners.any fun o => o.any fun o => o.val == c

/-- How many of the `n` numbers from `a` on are live. -/
def before (live : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if live a then 1 else 0) + before live (a+1) n

/-- What `Vec::retain` leaves of `xs`, whose first entry has the number `a`. -/
def survivors {α : Type} (live : Nat → Bool) (a : Nat) : List α → List α
  | [] => []
  | x :: xs => if live a then x :: survivors live (a+1) xs else survivors live (a+1) xs

theorem before_le (live : Nat → Bool) : ∀ n a, before live a n ≤ n
  | 0, _ => Nat.le_refl _
  | n+1, a => by have := before_le live n (a+1); unfold before; split <;> omega

theorem survives {α : Type} (live : Nat → Bool) : ∀ (n a : Nat) (xs : List α) x, xs[n]? = some x → live (a+n) = true →
    (survivors live a xs)[before live a n]? = some x
  | _, _, [], _, h, _ => by simp at h
  | 0, a, y :: ys, x, h, yes => by
    have yes : live a = true := yes
    simpa [survivors,before,yes] using h
  | n+1, a, y :: ys, x, h, yes => by
    have rest := survives live n (a+1) ys x (by simpa using h) (by rw [show a+1+n = a+(n+1) by omega]; exact yes)
    by_cases here : live a = true
    · simp only [survivors,before,here,ite_true,Nat.add_comm 1,List.getElem?_cons_succ]; exact rest
    · simp only [survivors,before,here,Bool.false_eq_true,ite_false,Nat.zero_add]; exact rest

private theorem store (s : Slice Std.U32) (i : Std.Usize) (v : Std.U32) (h : i.val < s.val.length) :
    ∃ t, Slice.update s i v = ok t ∧ t.val = s.val.set i.val v := by
  obtain ⟨t,run,rfl⟩ := Straight.result (Slice.update_spec s i v h)
  exact ⟨_,run,by simp⟩

variable {R : Type} {inst : cies.Owned R} {records : R} {owners : List (Option Std.U32)}

theorem mark_loop (lists : Lists inst records owners) (count : Std.Usize) (is : count.val = owners.length) :
    ∀ (rest : List (Option Std.U32)) (record : Std.Usize) (numbers : Slice Std.U32), owners.drop record.val = rest →
      (∀ o, some o ∈ rest → o.val < numbers.val.length) →
      ∃ out, cies.renumber_loop0 inst records numbers count record = ok out ∧ out.val.length = numbers.val.length ∧
        ∀ (c : Nat) x, numbers.val[c]? = some x → out.val[c]? = some (if named rest c then 0#u32 else x)
  | [], record, numbers, here, _ => by
    have past : ¬record < count := by have := List.drop_eq_nil_iff.mp here; scalar_tac
    refine ⟨numbers,LoopRounds.last ?_,rfl,fun c x h => by simpa [named] using h⟩
    simp only [cies.renumber_loop0.body,past,ite_false]
  | o :: rest, record, numbers, here, room => by
    have some_ : record.val < owners.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at here; simp at here
    rw [List.drop_eq_getElem_cons some_,List.cons.injEq] at here
    have more : record < count := by scalar_tac
    have reads := lists.cie record o (by rw [List.getElem?_eq_getElem some_,here.1])
    obtain ⟨next,plus,wrap,one⟩ := Straight.plusSize record 1#usize (by scalar_tac)
    have one : next.val = record.val+1 := by simpa using one
    have pure_ {α : Type} (x : α) : lift x = ok x := rfl
    have both := And.intro (And.intro plus wrap) @pure_
    cases o with
    | none =>
      obtain ⟨out,run,size,all⟩ := mark_loop lists count is rest next numbers (by rw [one]; exact here.2) fun o m => room o (by simp [m])
      refine ⟨out,?_,size,fun c x h => by simpa [named] using all c x h⟩
      unfold cies.renumber_loop0 at run ⊢
      refine (LoopRounds.more (y := (numbers,next)) ?_).trans run
      simp only [cies.renumber_loop0.body,more,ite_true,reads,bind_ok,both]
    | some o =>
      have wide : (UScalar.cast .Usize o : Std.Usize).val = o.val := by simp
      obtain ⟨t,put,t_is⟩ := store numbers (UScalar.cast .Usize o) 0#u32 (by rw [wide]; exact room o (by simp))
      rw [wide] at t_is
      obtain ⟨out,run,size,all⟩ := mark_loop lists count is rest next t (by rw [one]; exact here.2) fun o m => by
        rw [t_is,List.length_set]; exact room o (by simp [m])
      refine ⟨out,?_,by rw [size,t_is,List.length_set],fun c x h => ?_⟩
      · unfold cies.renumber_loop0 at run ⊢
        refine (LoopRounds.more (y := (t,next)) ?_).trans run
        simp only [cies.renumber_loop0.body,more,ite_true,reads,bind_ok,both,put]
      · have inside : c < numbers.val.length := (List.getElem?_eq_some_iff.mp h).1
        by_cases same : o.val = c
        · have := all c 0#u32 (by rw [t_is,same,List.getElem?_set_self inside])
          rw [this]; simp [named,same]
        · have := all c x (by rw [t_is,List.getElem?_set_ne same]; exact h)
          rw [this]; simp [named,same]

theorem number_loop (live : Nat → Bool) : ∀ (n : Nat) (cie : Std.Usize) (next : Std.U32) (numbers : Slice Std.U32),
    numbers.val.length-cie.val = n → next.val+n < 2^32 →
    (∀ (i : Nat) x, cie.val ≤ i → numbers.val[i]? = some x → x.val = if live i then 0 else 2^32-1) →
    ∃ out, cies.renumber_loop1 numbers next cie = ok out ∧ out.val.length = numbers.val.length ∧
      (∀ i, i < cie.val → out.val[i]? = numbers.val[i]?) ∧
      ∀ k, cie.val+k < numbers.val.length → ∃ x, out.val[cie.val+k]? = some x ∧
        x.val = if live (cie.val+k) then next.val+before live cie.val k else 2^32-1
  | 0, cie, next, numbers, left, _, _ => by
    have past : ¬cie < Slice.len numbers := by rw [UScalar.lt_equiv,Slice.len_val]; change ¬cie.val < numbers.val.length; omega
    refine ⟨numbers,LoopRounds.last ?_,rfl,fun _ _ => rfl,fun k h => by omega⟩
    simp only [cies.renumber_loop1.body,past,ite_false]
  | n+1, cie, next, numbers, left, small, marked => by
    have inside : cie.val < numbers.val.length := by omega
    have more : cie < Slice.len numbers := by rw [UScalar.lt_equiv,Slice.len_val]; exact inside
    have limit : numbers.val.length ≤ Std.Usize.max := numbers.property
    obtain ⟨y,reads,y_is⟩ := Straight.result (Slice.index_usize_spec numbers cie (by exact inside))
    have get : numbers.val[cie.val]? = some y := by rw [y_is]; exact List.getElem?_eq_getElem inside
    have here := marked cie.val _ (Nat.le_refl _) get
    obtain ⟨up,plus,wrap,one⟩ := Straight.plusSize cie 1#usize (by scalar_tac)
    have one : up.val = cie.val+1 := by simpa using one
    have pure_ {α : Type} (x : α) : lift x = ok x := rfl
    have both := And.intro (And.intro plus wrap) @pure_
    by_cases yes : live cie.val = true
    · rw [yes] at here; simp only [ite_true] at here
      have zero : y = 0#u32 := UScalar.eq_of_val_eq here
      obtain ⟨t,put,t_is⟩ := store numbers cie next inside
      obtain ⟨next',plus',wrap',one'⟩ := Straight.plus32 next 1#u32 (by scalar_tac)
      have one' : next'.val = next.val+1 := by simpa using one'
      have both' := And.intro plus' wrap'
      obtain ⟨out,run,size,low,high⟩ := number_loop live n up next' t (by rw [t_is,List.length_set]; omega) (by omega) fun i x a b =>
        marked i x (by omega) (by rw [t_is,List.getElem?_set_ne (by omega)] at b; exact b)
      rw [t_is,List.length_set] at size high
      refine ⟨out,?_,size,fun i a => ?_,fun k a => ?_⟩
      · unfold cies.renumber_loop1 at run ⊢
        refine (LoopRounds.more (y := (t,next',up)) ?_).trans run
        simp only [cies.renumber_loop1.body,more,ite_true,reads,bind_ok,zero,put,both',both]; rfl
      · rw [low i (by omega),t_is,List.getElem?_set_ne (by omega)]
      · cases k with
        | zero =>
          refine ⟨next,?_,by simp [before,yes]⟩
          rw [Nat.add_zero,low _ (by omega),t_is,List.getElem?_set_self inside]
        | succ k =>
          obtain ⟨x,at_,x_is⟩ := high k (by omega)
          rw [show up.val+k = cie.val+(k+1) by omega] at at_ x_is
          refine ⟨x,at_,x_is.trans ?_⟩
          rw [one,one']; simp only [before,yes,ite_true]; split <;> omega
    · have yes : live cie.val = false := by simpa using yes
      have other : ¬y = 0#u32 := by
        intro zero; rw [yes,zero] at here; simp at here
      obtain ⟨out,run,size,low,high⟩ := number_loop live n up next numbers (by omega) (by omega) fun i x a b => marked i x (by omega) b
      refine ⟨out,?_,size,fun i a => low i (by omega),fun k a => ?_⟩
      · unfold cies.renumber_loop1 at run ⊢
        refine (LoopRounds.more (y := (numbers,next,up)) ?_).trans run
        simp only [cies.renumber_loop1.body,more,ite_true,reads,bind_ok,other,ite_false,both]; rfl
      · cases k with
        | zero => exact ⟨y,by rw [Nat.add_zero,low _ (by omega)]; exact get,by rw [Nat.add_zero]; exact here.trans (by simp [yes])⟩
        | succ k =>
          obtain ⟨x,at_,x_is⟩ := high k (by omega)
          rw [show up.val+k = cie.val+(k+1) by omega] at at_ x_is
          refine ⟨x,at_,x_is.trans ?_⟩
          rw [one]; simp only [before,yes,Bool.false_eq_true,ite_false,Nat.zero_add]

/-- A CIE that some FDE names gets its place among those, and any other `DEAD`. -/
theorem renumber_exact (lists : Lists inst records owners) (numbers : Slice Std.U32) (small : numbers.val.length < 2^32)
    (blank : ∀ x ∈ numbers.val, x.val = 2^32-1) (known : ∀ o, some o ∈ owners → o.val < numbers.val.length) :
    ∃ out, cies.renumber inst records numbers = ok out ∧ out.val.length = numbers.val.length ∧
      ∀ c, c < numbers.val.length → ∃ x, out.val[c]? = some x ∧
        x.val = if named owners c then before (named owners) 0 c else 2^32-1 := by
  obtain ⟨n,count,is⟩ := lists.count
  obtain ⟨mid,run,size,all⟩ := mark_loop lists n is owners 0#usize numbers rfl known
  obtain ⟨out,run',size',_,high⟩ := number_loop (named owners) _ 0#usize 0#u32 mid rfl (by simp only [size]; simpa using small)
    fun i x _ h => by
      have inside : i < numbers.val.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp h).1
      have get := List.getElem?_eq_getElem inside
      have := all i _ get
      rw [h] at this
      cases this
      split
      · rfl
      · exact blank _ (List.getElem_mem inside)
  refine ⟨out,by simp only [cies.renumber,count,bind_ok,run,run'],size'.trans size,fun c h => ?_⟩
  obtain ⟨x,at_,x_is⟩ := high c (by simpa [size] using h)
  refine ⟨x,by simpa using at_,by simpa using x_is⟩

/-- **After GNU's pruning each FDE names the CIE that it named before.** `keys` are the CIEs, and the kept ones are those with a
number other than `DEAD`. -/
theorem keeps_owner {α : Type} (lists : Lists inst records owners) (numbers : Slice Std.U32) (small : numbers.val.length < 2^32)
    (blank : ∀ x ∈ numbers.val, x.val = 2^32-1) (known : ∀ o, some o ∈ owners → o.val < numbers.val.length)
    (keys : List α) (same : keys.length = numbers.val.length) :
    ∃ out, cies.renumber inst records numbers = ok out ∧
      (∀ (c : Nat) x, out.val[c]? = some x → (x.val ≠ 2^32-1 ↔ named owners c = true)) ∧
      ∀ o, some o ∈ owners → ∃ x k, out.val[o.val]? = some x ∧ keys[o.val]? = some k ∧
        (survivors (named owners) 0 keys)[x.val]? = some k := by
  obtain ⟨out,run,size,all⟩ := renumber_exact lists numbers small blank known
  refine ⟨out,run,fun c x h => ?_,fun o m => ?_⟩
  · have inside : c < numbers.val.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨y,at_,y_is⟩ := all c inside
    rw [h] at at_; cases at_
    have le := before_le (named owners) c 0
    by_cases yes : named owners c = true
    · rw [yes] at y_is; simp only [ite_true] at y_is
      exact ⟨fun _ => yes,fun _ => by omega⟩
    · rw [show named owners c = false by simpa using yes] at y_is; simp only [Bool.false_eq_true,ite_false] at y_is
      exact ⟨fun h => absurd y_is h,fun h => absurd h yes⟩
  · obtain ⟨x,at_,x_is⟩ := all _ (known o m)
    have yes : named owners o.val = true := by
      simp only [named,List.any_eq_true]; exact ⟨some o,m,by simp⟩
    rw [yes] at x_is; simp only [ite_true] at x_is
    have get := List.getElem?_eq_getElem (show o.val < keys.length by rw [same]; exact known o m)
    exact ⟨x,_,at_,get,by rw [x_is]; exact survives _ o.val 0 keys _ get (by simpa using yes)⟩

#print axioms owner_exact
#print axioms add_knows
#print axioms find_exact
#print axioms keeps_owner
end FrameCies
