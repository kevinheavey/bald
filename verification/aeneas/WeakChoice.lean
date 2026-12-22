import WeakRecord

/-! The two ordered indexes elect the same weak definition as a fresh look at every row. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_incr_weak_frontier
open core.iter.traits.iterator
namespace WeakChoice

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Row := Std.U128 × source.Candidate

/-- The first row whose key is least, if there is one. -/
def Least (g : Row → Std.U128) (xs : List Row) : Option Row → Prop
  | none => xs = []
  | some m => m ∈ xs ∧ ∀ x ∈ xs, (g m).val ≤ (g x).val

theorem order128 (a b : Std.U128) : core.cmp.impls.OrdU128.cmp a b = compare a.val b.val := rfl

theorem least {I F : Type} (it : Iterator I Row) (fn : core.ops.function.FnMut F Row Std.U128) (g : Row → Std.U128)
    (i : I) (f : F) (xs : List Row) (h : it.Yields i xs) (call : ∀ x, fn.call_mut f x = ok (g x,f)) :
    ∃ r, Iterator.min_by_key.default it core.cmp.OrdU128 fn i f = ok r ∧ Least g xs r := by
  cases h with
  | nil stop => exact ⟨none,by simp [Iterator.min_by_key.default,stop],rfl⟩
  | @cons _ t m xs next rest =>
    let body := fun (p : I × (Std.U128 × Row) × F) => (do
      let (i,best,f) := p
      let (item,i) ← it.next i
      match item with
      | none => ok (.done (some best.2))
      | some x =>
        let (k,f) ← fn.call_mut f x
        let order ← core.cmp.OrdU128.cmp best.1 k
        match order with
        | Ordering.gt => ok (.cont (i,(k,x),f))
        | _ => ok (.cont (i,best,f)) : Result (ControlFlow (I × (Std.U128 × Row) × F) (Option Row)))
    have go : ∀ (xs : List Row) (j : I) (m : Row), it.Yields j xs →
        ∃ r, loop body (j,(g m,m),f) = ok (some r) ∧ (r = m ∨ r ∈ xs) ∧ (g r).val ≤ (g m).val ∧ ∀ x ∈ xs, (g r).val ≤ (g x).val := by
      intro xs
      induction xs with
      | nil =>
        intro j m h
        cases h with
        | nil stop =>
          refine ⟨m,?_,.inl rfl,Nat.le_refl _,by simp⟩
          rw [loop.eq_def]
          have : body (j,(g m,m),f) = ok (.done (some m)) := by simp only [body,uncurry,stop,bind_ok]
          simp only [this,bind_ok]
      | cons x xs ih =>
        intro j m h
        cases h with
        | @cons _ t _ _ next rest =>
          by_cases c : (g x).val < (g m).val
          · obtain ⟨r,run,mem,low,all⟩ := ih t x rest
            refine ⟨r,?_,?_,by omega,?_⟩
            · rw [loop.eq_def]
              have : body (j,(g m,m),f) = ok (.cont (t,(g x,x),f)) := by
                simp only [body,uncurry,next,bind_ok,call,order128,Nat.compare_eq_gt.mpr c]
              simp only [this,bind_ok]; exact run
            · rcases mem with rfl | mem <;> simp [*]
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact low
              · exact all y hy
          · obtain ⟨r,run,mem,low,all⟩ := ih t m rest
            refine ⟨r,?_,?_,low,?_⟩
            · rw [loop.eq_def]
              have : body (j,(g m,m),f) = ok (.cont (t,(g m,m),f)) := by
                simp only [body,uncurry,next,bind_ok,call,order128]
                rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c) with h | h
                · rw [Nat.compare_eq_lt.mpr h]
                · rw [Nat.compare_eq_eq.mpr h]
              simp only [this,bind_ok]; exact run
            · rcases mem with rfl | mem <;> simp [*]
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · omega
              · exact all y hy
    obtain ⟨r,run,mem,low,all⟩ := go xs t m rest
    refine ⟨some r,?_,?_,?_⟩
    · refine (Straight.pass next _).trans ((Straight.pass (call m) _).trans (Eq.trans ?_ run))
      change loop _ (t,(g m,m),f) = _
      congr 1
      funext ⟨j,b,e⟩
      change (it.next j >>= _) = (it.next j >>= _)
      congr 1
      funext ⟨o,j⟩
      cases o with
      | none => rfl
      | some x =>
        change (fn.call_mut e x >>= _) = (fn.call_mut e x >>= _)
        congr 1
    · rcases mem with rfl | mem <;> simp [*]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact low
      · exact all y hy

/-- Last-wins stores its keys reversed. -/
def key (p : Policy) (at_ : Std.U128) : Std.U128 := match p with | .Last => ~~~at_ | _ => at_

theorem key_run (p : Policy) (at_ : Std.U128) : Policy.key p at_ = ok (key p at_) := by
  cases p <;> simp [Policy.key,key,Policy.Insts.CoreCmpPartialEqPolicy.eq,Discriminant.read_discriminant,Policy.read_discriminant]

theorem key_twice (p : Policy) (at_ : Std.U128) : key p (key p at_) = at_ := by
  cases p <;> simp only [key]
  apply UScalar.eq_of_val_eq
  change (~~~(~~~at_.bv)).toNat = _
  rw [BitVec.not_not]; rfl

def zero (c : source.Candidate) : Bool := match c.source with | .Absolute v => v.val == 0 | _ => false

theorem zero_run (c : source.Candidate) : source.Source.zero c.source = ok (zero c) := by
  unfold source.Source.zero zero
  cases c.source with
  | Absolute v =>
    simp only
    split
    · rfl
    · rename_i h
      have : v.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
      simp [this]
  | _ => rfl

/-- Keep the rows which pass, in order. -/
theorem kept {I F : Type} (it : Iterator I Row) (fn : core.ops.function.FnMut F Row Bool) (g : Row → Bool)
    (i : I) (f : F) (xs : List Row) (h : it.Yields i xs) (call : ∀ x, fn.call_mut f x = ok (g x,f)) :
    (IteratorFilter it fn).Yields ⟨i,f⟩ (xs.filter g) := by
  let body := fun (s : core.iter.adapters.filter.Filter I F) => (do
      let (x, i) ← it.next s.inner
      match x with
      | none => ok (.done (none, ⟨i, s.pred⟩))
      | some a =>
        let (take, p) ← fn.call_mut s.pred a
        if take then ok (.done (some a, ⟨i, p⟩)) else ok (.cont ⟨i, p⟩) :
      Result (ControlFlow (core.iter.adapters.filter.Filter I F) (Option Row × core.iter.adapters.filter.Filter I F)))
  have open_ (s) : (IteratorFilter it fn).next s = loop body s := by
    change loop _ s = _
    congr 1
    funext s
    change (it.next s.inner >>= _) = (it.next s.inner >>= _)
    congr 1
    funext ⟨o,j⟩
    cases o <;> rfl
  induction h with
  | @nil s t stop =>
    refine .nil (t := ⟨t,f⟩) ?_
    have : body ⟨s,f⟩ = ok (.done (none,⟨t,f⟩)) := by simp only [body,uncurry,stop,bind_ok]
    rw [open_,loop.eq_def]; simp only [this,bind_ok]
  | @cons s t x xs next rest ih =>
    cases c : g x with
    | true =>
      rw [List.filter_cons_of_pos c]
      refine .cons (t := ⟨t,f⟩) ?_ ih
      have : body ⟨s,f⟩ = ok (.done (some x,⟨t,f⟩)) := by simp only [body,uncurry,next,bind_ok,call,c,ite_true]
      rw [open_,loop.eq_def]; simp only [this,bind_ok]
    | false =>
      rw [List.filter_cons_of_neg (by simp [c])]
      refine ih.same ?_
      have : body ⟨s,f⟩ = ok (.cont ⟨t,f⟩) := by simp only [body,uncurry,next,bind_ok,call,c,Bool.false_eq_true,ite_false]
      rw [open_,loop.eq_def]; simp only [this,bind_ok]; exact (open_ _).symm

theorem filtered {I F T : Type} (it : Iterator I T) (fn : core.ops.function.FnMut F T Bool) (i : I) (f : F) :
    Iterator.filter.default it fn i f = ok ⟨i,f⟩ := rfl

/-- What the persistent index holds: every row under its stored key. -/
def index (p : Policy) (rows : List Row) : List Row := rows.map fun r => (key p r.1,r.2)

/-- What the second index holds. -/
def nonzero (rows : List Row) : List Row := rows.filter fun r => !zero r.2

/-- Set or erase one key. -/
def put (k : Std.U128) (v : Option source.Candidate) (rows : List Row) : List Row :=
  let others := rows.filter fun r => decide (r.1 ≠ k)
  match v with
  | some c => (k,c) :: others
  | none => others

theorem key_eq (p : Policy) (a b : Std.U128) : key p a = key p b ↔ a = b :=
  ⟨fun h => by rw [← key_twice p a,h,key_twice],fun h => h ▸ rfl⟩

/-- One edit of either index leaves what a fresh index of the edited rows holds, for any number of rows. -/
theorem edited (p : Policy) (at_ : Std.U128) (v : Option source.Candidate) (rows : List Row) :
    ∃ keep, Policy.index_entry p at_ v = ok (key p at_,keep) ∧
      index p (put at_ v rows) = put (key p at_) v (index p rows) ∧
      nonzero (index p (put at_ v rows)) = put (key p at_) (if keep then v else none) (nonzero (index p rows)) := by
  have others : index p (rows.filter fun r => decide (r.1 ≠ at_)) =
      (index p rows).filter fun r => decide (r.1 ≠ key p at_) := by
    simp only [index,List.filter_map]
    congr 1
    refine List.filter_congr fun r _ => ?_
    simp only [Function.comp_apply,ne_eq,key_eq]
  have swap (l : List Row) (f g : Row → Bool) : (l.filter f).filter g = (l.filter g).filter f := by
    simp only [List.filter_filter,Bool.and_comm]
  have all : index p (put at_ v rows) = put (key p at_) v (index p rows) := by
    cases v with
    | none => exact others
    | some c => exact congrArg ((key p at_,c) :: ·) others
  refine ⟨v.any fun c => !zero c,?_,all,?_⟩
  · simp only [Policy.index_entry,key_run,bind_ok]
    cases v with
    | none => simp [core.option.Option.is_some_and]
    | some c =>
      simp [core.option.Option.is_some_and,Policy.index_entry.closure.Insts.CoreOpsFunctionFnOnceTupleShared1CandidateBool.call_once,
        zero_run]
  · rw [all]
    cases v with
    | none => simp only [put,nonzero]; exact swap _ _ _
    | some c =>
      cases z : zero c <;> simp only [put,nonzero,Option.any,z,List.filter_cons,Bool.not_true,Bool.not_false,ite_true,ite_false,
        Bool.false_eq_true] <;> rw [swap]

theorem equal (c : source.Candidate) : source.Candidate.Insts.CoreCmpPartialEqCandidate.eq c c = ok true := by
  unfold source.Candidate.Insts.CoreCmpPartialEqCandidate.eq
  simp only [ite_true]
  unfold source.Source.Insts.CoreCmpPartialEqSource.eq
  cases c.source <;> simp [Discriminant.read_discriminant,source.Source.read_discriminant,core.cmp.impls.PartialEqU32.eq,
    core.cmp.impls.PartialEqU128.eq,lift]

theorem match_ (c : source.Candidate) : core.cmp.PartialEq.ne.trait_default
    (core.cmp.PartialEqOption source.Candidate.Insts.CoreCmpPartialEqCandidate) (some c) (some c) = ok false := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,equal]

theorem prefers (p : Policy) : core.cmp.PartialEq.ne.trait_default Policy.Insts.CoreCmpPartialEqPolicy p Policy.PreferNonzero =
    ok (match p with | .PreferNonzero => false | _ => true) := by
  cases p <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,Policy.Insts.CoreCmpPartialEqPolicy.eq,
    Discriminant.read_discriminant,Policy.read_discriminant]

/-- With distinct coordinates the least row is unique. -/
theorem unique (g : Row → Std.U128) (xs : List Row) (a b : Option Row) (inj : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y)
    (ha : Least g xs a) (hb : Least g xs b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => rw [show xs = [] from ha] at hb; exact absurd hb.1 (by simp)
  | some a =>
    cases b with
    | none => rw [show xs = [] from hb] at ha; exact absurd ha.1 (by simp)
    | some b => rw [inj a ha.1 b hb.1 (UScalar.eq_of_val_eq (Nat.le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)))]

/-- The candidate at a coordinate. -/
def lookup (rows : List Row) (at_ : Std.U128) : Option source.Candidate := (rows.find? fun r => decide (r.1 = at_)).map (·.2)

theorem found (rows : List Row) (own : (rows.map Prod.fst).Nodup) (r : Row) (m : r ∈ rows) : lookup rows r.1 = some r.2 := by
  induction rows with
  | nil => simp at m
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at own
    rcases List.mem_cons.mp m with rfl | m
    · simp [lookup]
    · have apart : x.1 ≠ r.1 := fun e => own.1 (e ▸ List.mem_map_of_mem m)
      have := ih own.2 m
      simpa [lookup,List.find?_cons,apart] using this

/-- The election from the two indexes is the election from all the rows, for any number of rows in any order
and any answers about strong definitions, missing ones included. -/
theorem elected {A B C : Type} (second : core.ops.function.FnOnce A Unit (Option (Option Row)))
    (fetch : core.ops.function.FnOnce B Std.U128 (Option (Option source.Candidate)))
    (strength : core.ops.function.FnMut C Std.U128 (Option Bool)) (p : Policy) (rows : Slice Row)
    (own : (rows.val.map Prod.fst).Nodup) (first next : Option Row) (a : A) (b : B) (c : C)
    (isf : Least Prod.fst (index p rows.val) first) (isn : Least Prod.fst (nonzero (index p rows.val)) next)
    (runs : second.call_once a () = ok (some next)) (get : ∀ k, fetch.call_once b k = ok (some (lookup rows.val k))) :
    Policy.choose second fetch strength p first a b c = initial_choice_with_policy strength rows p c := by
  have inj : ∀ x ∈ rows.val, ∀ y ∈ rows.val, x.1 = y.1 → x = y := fun x hx y hy e => by
    have hx := found _ own x hx
    have hy := found _ own y hy
    rw [e,hy] at hx
    exact Prod.ext e (Option.some.inj hx).symm
  obtain ⟨r,run,isr⟩ := least (IteratorSliceIter Row)
    (initial_choice_with_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1PairU128CandidateU128 strength)
    (fun x => key p x.1) ⟨rows,0⟩ p rows.val (Iterator.Yields.ofSlice rows 0) (fun ⟨x,y⟩ => by
      simp [initial_choice_with_policy.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1PairU128CandidateU128.call_mut,key_run])
  have link : first = r.map fun x => (key p x.1,x.2) := by
    refine unique Prod.fst (index p rows.val) _ _ ?_ isf ?_
    · intro x hx y hy e
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp hy
      rw [inj x mx y my ((key_eq p _ _).mp e)]
    · cases r with
      | none => rw [show rows.val = [] from isr]; rfl
      | some r => exact ⟨List.mem_map_of_mem isr.1,fun x hx => by obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hx; exact isr.2 x mx⟩
  subst link
  rw [initial_choice_with_policy]
  simp only [core.slice.Slice.iter,bind_ok]
  refine Eq.trans ?_ (Straight.pass run _).symm
  cases r with
  | none => rfl
  | some r =>
    obtain ⟨at_,first⟩ := r
    simp only [Option.map,Policy.choose,key_run,key_twice,bind_ok,prefers,uncurry]
    cases p with
    | First => rfl
    | Last => rfl
    | PreferNonzero =>
      simp only [Bool.false_eq_true,ite_false,zero_run,bind_ok]
      cases z : zero first with
      | false => rfl
      | true =>
        simp only [ite_true]
        have same : index .PreferNonzero rows.val = rows.val := by simp [index,key]
        rw [same] at isn
        obtain ⟨n,choice,least_⟩ := least (IteratorFilter (IteratorSliceIter Row)
            (initial_choice_with_policy.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PairU128CandidateBool strength))
          (initial_choice_with_policy.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PairU128CandidateU128 strength)
          Prod.fst ⟨⟨rows,0⟩,()⟩ () (nonzero rows.val)
          (kept _ _ _ _ _ _ (Iterator.Yields.ofSlice rows 0) (fun ⟨x,y⟩ => by
            simp [initial_choice_with_policy.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1PairU128CandidateBool.call_mut,
              zero_run])) (fun ⟨x,y⟩ => rfl)
        have : next = n := unique Prod.fst _ _ _ (fun x hx y hy => inj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1) isn least_
        subst this
        refine (Straight.pass runs _).trans ?_
        refine Eq.trans ?_ (Straight.pass (filtered _ _ _ _) _).symm
        refine Eq.trans ?_ (Straight.pass choice _).symm
        cases next with
        | none => simp only [core.option.Try.branch,bind_ok]
        | some n =>
          obtain ⟨k,other⟩ := n
          have mem := (List.mem_filter.mp isn.1).1
          have live : zero other = false := by simpa using (List.mem_filter.mp isn.1).2
          have later : ¬ k ≤ at_ := by
            intro le
            have := isr.2 _ mem
            have e : at_ = k := UScalar.eq_of_val_eq (Nat.le_antisymm this le)
            have := inj _ isr.1 _ mem e
            rw [Prod.mk.injEq] at this
            rw [this.2,live] at z
            exact Bool.false_ne_true z
          have again := get k
          rw [found rows.val own (k,other) mem] at again
          simp only [core.option.Try.branch,bind_ok,uncurry,later,ite_false,zero_run,live,Bool.false_eq_true,again,match_]

/-- Coordinates order by rank, then by symbol, so rows of different symbols are distinct. -/
theorem ordered (rank : Std.U64) (ordinal : Std.U32) :
    ∃ at_, order rank ordinal = ok at_ ∧ at_.val = rank.val * 2 ^ 32 + ordinal.val := by
  have small : ordinal.bv.toNat < 2 ^ 32 := ordinal.bv.isLt
  let high : Std.U128 := ⟨(core.convert.num.FromU128U64.from rank).bv <<< (32#i32).toNat⟩
  refine ⟨high ||| core.convert.num.FromU128U32.from ordinal,by simp only [order,lift,bind_ok,high,
    Straight.shl (t := .U128) _ 32#i32 (by decide),Straight.shlU128 _ 32#i32 (by decide)],?_⟩
  change ((rank.bv.setWidth 128 <<< 32) ||| ordinal.bv.setWidth 128).toNat = rank.bv.toNat * 2 ^ 32 + ordinal.bv.toNat
  have wide : rank.bv.toNat < 2 ^ 64 := rank.bv.isLt
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega : _ < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : ordinal.bv.toNat < 2 ^ 128),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt small]

#print axioms ordered
#print axioms edited
#print axioms elected

end WeakChoice
