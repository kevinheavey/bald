import ParseRun

/-! What a hash map has for a key, and the steps of loops that count. -/
open Aeneas Aeneas.Std Result ParseRun
open core.iter.traits.iterator
open std.collections.hash.map (HashMap)
namespace MapRun

/-- A comparison is the equality of Lean. -/
def Exact {K : Type} [DecidableEq K] (eq : core.cmp.Eq K) : Prop :=
  ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))

/-- What a name stands for. -/
def stands {K V : Type} [DecidableEq K] (names : HashMap K V) (key : K) : Option V :=
  (names.entries.find? fun entry => decide (key = entry.1)).map (·.2)

variable {K : Type} [DecidableEq K]

theorem get {V : Type} {eq : core.cmp.Eq K} (exact : Exact eq) (names : HashMap K V) (key : K) :
    names.get (core.borrow.Borrow.Blanket K) eq key = ok (stands names key) :=
  HashMap.get.spec _ eq names key id (fun _ _ => rfl) (exact key)

/-- The newest entry of a key counts. -/
theorem newest {V : Type} (names : HashMap K V) (key : K) (value : V) (other : K) :
    stands (⟨(key,value) :: names.entries⟩ : HashMap K V) other = if other = key then some value else stands names other := by
  by_cases same : other = key <;> simp [stands,same]

theorem index_got {T : Type} {s : Slice T} {i : Std.Usize} {x} (run : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  unfold Slice.index_usize at run
  split at run
  · simp at run
  · rename_i y eq
    have : y = x := by simpa using run
    simpa [this] using eq

theorem enumerated {T : Type} {iter next : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)} {o}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (IteratorSliceIter T) iter = ok (o,next)) :
    (o = none ∧ iter.iter.slice.val.length ≤ iter.iter.i) ∨ ∃ x, o = some (iter.count,x) ∧
      iter.iter.slice.val[iter.iter.i]? = some x ∧ next.iter = ⟨iter.iter.slice,iter.iter.i+1⟩ ∧
      next.count.val = iter.count.val + 1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨x,rest⟩,took,run⟩ := ParseRun.bind_ok.mp run
  replace took : core.slice.iter.IteratorSliceIter.next iter.iter = ok (x,rest) := took
  unfold core.slice.iter.IteratorSliceIter.next at took
  split at took
  · rename_i inside
    cases ParseRun.same took
    peel run with count more
    cases ParseRun.same run
    refine .inr ⟨_,rfl,?_,rfl,by simpa using ParseRun.plus more⟩
    simp at inside ⊢
    rw [List.getElem?_eq_getElem inside]
    rfl
  · rename_i outside
    cases ParseRun.same took
    cases ParseRun.same run
    exact .inl ⟨rfl,by simpa using outside⟩

/-- The step of a range is the number that it was at. -/
theorem range_at {iter next : core.ops.range.Range Std.Usize} {i}
    (run : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some i,next)) : i = iter.start := by
  by_cases lt : iter.start.val < iter.«end».val
  · have small : iter.start.val < UScalar.max .Usize := by
      have := UScalar.hmax iter.«end»
      rw [UScalar.max]
      omega
    simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
      core.iter.range.UScalarStep.forward_checked,lt,small] at run
    exact run.1.symm
  · simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,lt] at run

theorem range_next {iter next : core.ops.range.Range Std.Usize} {o}
    (run : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o,next)) :
    (o = none ∧ iter.«end».val ≤ iter.start.val) ∨
    ((∃ i, o = some i) ∧ iter.start.val < iter.«end».val ∧ next.«end» = iter.«end» ∧ next.start.val = iter.start.val + 1) := by
  by_cases lt : iter.start.val < iter.«end».val
  · have small : iter.start.val < UScalar.max .Usize := by
      have := UScalar.hmax iter.«end»
      rw [UScalar.max]
      omega
    simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
      core.iter.range.UScalarStep.forward_checked,lt,small] at run
    obtain ⟨rfl,rfl⟩ := run
    exact .inr ⟨⟨_,rfl⟩,lt,rfl,rfl⟩
  · simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,lt] at run
    exact .inl ⟨run.1.symm,by omega⟩

/-- A collected map has one answer for each item. -/
theorem collected {I T U F : Type} {it : Iterator I T} {fn : core.ops.function.FnMut F T U} {f : F}
    (still : ∀ {x o f'}, fn.call_mut f x = ok (o,f') → f' = f) {i xs} (all : it.Yields i xs) :
    ∀ {acc out}, alloc.vec.FromIteratorVec.iterToList (IteratorMap it fn) ⟨i,f⟩ acc = ok out →
      ∃ ys, List.Forall₂ (fun x y => fn.call_mut f x = ok (y,f)) xs ys ∧ out = acc.reverse ++ ys := by
  induction all with
  | nil stop =>
    intro acc out run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,stop] at run
    exact ⟨[],.nil,by simpa using run.symm⟩
  | @cons i j x xs step _ ih =>
    intro acc out run
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1] at run
    simp only [core.iter.adapters.map.Map.next,step] at run
    obtain ⟨⟨o,state⟩,next,run⟩ := ParseRun.bind_ok.mp run
    obtain ⟨_,first,next⟩ := ParseRun.bind_ok.mp next
    cases ParseRun.same first
    obtain ⟨⟨y,f'⟩,called,next⟩ := ParseRun.bind_ok.mp next
    cases ParseRun.same next
    cases still called
    obtain ⟨ys,made,whole⟩ := ih run
    exact ⟨y :: ys,.cons called made,by simpa using whole⟩

theorem joined {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {T : A → C → Prop} : ∀ {xs ys zs},
    List.Forall₂ R xs ys → List.Forall₂ S ys zs → (∀ x y z, R x y → S y z → T x z) → List.Forall₂ T xs zs
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons a one, .cons b two, both => .cons (both _ _ _ a b) (joined one two both)

section
open core.slice.iter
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

theorem any_false {T P : Type} {pred : core.ops.function.FnMut P T Bool} {p : P}
    (kept : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p) {s : Slice T} {j}
    (run : IteratorSliceIter.any pred ⟨s,0⟩ p = ok (false,j)) : ∀ x ∈ s.val, pred.call_mut p x = ok (false,p) := by
  unfold IteratorSliceIter.any Iterator.any.default at run
  obtain ⟨⟨found,rest⟩,find,run⟩ := ParseRun.bind_ok.mp run
  cases found with
  | none => exact none_found kept s.val 0 rfl find
  | some x => simp at run

theorem all_true {T P : Type} {pred : core.ops.function.FnMut P T Bool} {p : P}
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
end

end MapRun
