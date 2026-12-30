import PeIcfRefine
import ParLaws
import PartialLoop
import SliceParts

/-! Which section each folded one gets the place of. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_icf_refine bald_par
namespace PeFolds

/-- What names the class of `c` after `represent`: the member that its word names, if there is one. -/
def named (word : Std.U64) (c : Std.U32) : Std.U32 := if word = 0#u64 then c else ~~~(UScalar.cast .U32 word)

private theorem named_zero {w : Std.U64} {c : Std.U32} (h : w = 0#u64) : named w c = c := by unfold named; exact ite_eq_left h
private theorem named_some {w : Std.U64} {c : Std.U32} (h : w ≠ 0#u64) : named w c = ~~~(UScalar.cast .U32 w) := by unfold named; exact ite_eq_right h

theorem represent_ok (par : Par) (classes : Slice Std.U32) (best : Slice (core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)))
    (within : ∀ c ∈ classes.val, c.val < best.val.length) :
    ∃ r, represent par classes best = ok r ∧ r.val = classes.val.map fun c => named ((best.val[c.val]?).elim 0#u64 (·.1)) c := by
  have run : each (represent.closure.Insts.CoreOpsFunctionFnTupleMut3U32Tuple.call best) classes.val = ok (classes.val.map fun c => named ((best.val[c.val]?).elim 0#u64 (·.1)) c) := by
    refine ParLaws.each_pure _ _ _ fun c m => ?_
    have h := within c m
    unfold represent.closure.Insts.CoreOpsFunctionFnTupleMut3U32Tuple.call
    have at_ : Slice.index_usize best (UScalar.cast .Usize c) = ok best.val[c.val] := by
      unfold Slice.index_usize
      have : (UScalar.cast .Usize c).val = c.val := by simp
      simp [this,h]
    rw [List.getElem?_eq_getElem h]
    refine (Straight.pass rfl _).trans ((Straight.pass at_ _).trans ((Straight.pass rfl _).trans ?_))
    simp only [Option.elim]
    generalize (best.val[c.val]).1 = word
    unfold named
    split
    · rw [ite_eq_left (by rfl)]
    · rename_i no
      rw [ite_eq_right (fun e => no (by rw [e]; rfl))]
      exact Straight.pass rfl _
  unfold represent
  rw [ParLaws.iter_mut_ok]
  obtain ⟨after,put,is⟩ := ParLaws.lends_iter_mut par classes (classes.val.map fun c => named ((best.val[c.val]?).elim 0#u64 (·.1)) c) (by simp)
  refine ⟨after.slice,(Straight.pass rfl _).trans ?_,is⟩
  exact (Straight.pass (ParLaws.for_each_ok best (ParLaws.gives_iter_mut par classes) run put) _).trans rfl

private theorem each_calls {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], ys, h => by
    obtain rfl : [] = ys := by simpa [each] using h
    exact .nil
  | x :: xs, ys, h => by
    unfold each at h
    obtain ⟨y,one,h⟩ := PartialLoop.bound h
    obtain ⟨rest,more,h⟩ := PartialLoop.bound h
    obtain rfl := SliceParts.ok_same h
    exact .cons one (each_calls more)

open Classical in
private theorem ref_eq (a b : bald_pe_write_types.InputSectionRef) :
    core.cmp.PartialEq.ne.trait_default bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialEqInputSectionRef a b = ok (decide (a ≠ b)) := by
  have same : bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialEqInputSectionRef.eq a b = ok (decide (a = b)) := by
    unfold bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialEqInputSectionRef.eq
    refine (Straight.pass (x := decide (a.object = b.object)) rfl _).trans ?_
    by_cases h : a.object = b.object
    · rw [ite_eq_left (by simp [h])]
      change ok (decide (a.section = b.section)) = _
      by_cases k : a.section = b.section
      · rw [decide_eq_true k,decide_eq_true (show a = b by cases a; cases b; simp_all)]
      · rw [decide_eq_false k,decide_eq_false (show a ≠ b from fun e => k (e ▸ rfl))]
    · rw [ite_eq_right (by simp [h]),decide_eq_false (show a ≠ b from fun e => h (e ▸ rfl))]
  change (do let same ← bald_pe_write_types.InputSectionRef.Insts.CoreCmpPartialEqInputSectionRef.eq a b; ok (!same)) = _
  rw [same]
  refine (Straight.pass rfl _).trans ?_
  by_cases h : a = b <;> simp [h]

open Classical in
/-- What a node gives: nothing if it names its class, and itself with the one that does otherwise. -/
private theorem row_ok (nodes : Slice bald_pe_icf_types.Node) (classes : Slice Std.U32) (i : Std.Usize) (n : bald_pe_icf_types.Node) :
    PartialLoop.Gives (rows.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3NodeOptionPairInputSectionRefInputSectionRef.call (nodes,classes) (i,n)) fun o =>
      ∃ (c : Std.U32) (m : bald_pe_icf_types.Node), classes.val[i.val]? = some c ∧ nodes.val[c.val]? = some m ∧ o = if n.input = m.input then none else some (n.input,m.input) := by
  unfold rows.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared3NodeOptionPairInputSectionRefInputSectionRef.call
  refine PartialLoop.Gives.step fun c h1 => PartialLoop.Gives.step fun j h2 => PartialLoop.Gives.step fun m h3 => PartialLoop.Gives.step fun b h4 => ?_
  obtain rfl := SliceParts.ok_same h2
  have hm := SliceParts.got_slice _ h3
  rw [show (UScalar.cast .Usize c).val = c.val by simp] at hm
  rw [ref_eq] at h4
  obtain rfl := SliceParts.ok_same h4
  intro o h5
  refine ⟨c,m,SliceParts.got_slice _ h1,hm,?_⟩
  by_cases e : n.input = m.input
  · rw [ite_eq_left e]; simpa [core.bool.Bool.then_some,e] using h5.symm
  · rw [ite_eq_right e]; simpa [core.bool.Bool.then_some,e] using h5.symm

open Classical in
/-- **Each folded section and the one that takes its place.** The two are nodes, and the second names the class of the first. The folded ones are in the order of the nodes. -/
theorem rows_ok (par : Par) (nodes : Slice bald_pe_icf_types.Node) (classes : Slice Std.U32) : PartialLoop.Gives (rows par nodes classes) fun r =>
    (r.val.map (·.1)).Sublist (nodes.val.map (·.input)) ∧ ∀ p ∈ r.val, ∃ (i : Nat) (n m : bald_pe_icf_types.Node) (c : Std.U32),
      nodes.val[i]? = some n ∧ classes.val[i]? = some c ∧ nodes.val[c.val]? = some m ∧ n.input ≠ m.input ∧ p = (n.input,m.input) := by
  unfold rows
  refine PartialLoop.Gives.step fun it h1 => PartialLoop.Gives.step fun e h2 => PartialLoop.Gives.step fun fm h3 => fun v ran => ?_
  obtain rfl := SliceParts.ok_same (show ok (⟨par,nodes⟩ : rayon.slice.Iter _) = ok it from h1)
  obtain rfl := SliceParts.ok_same (show ok (⟨⟨par,nodes⟩⟩ : rayon.iter.enumerate.Enumerate _) = ok e from h2)
  obtain rfl := SliceParts.ok_same (show ok (⟨⟨⟨par,nodes⟩⟩,(nodes,classes)⟩ : rayon.iter.filter_map.FilterMap _ _) = ok fm from h3)
  obtain ⟨numbers,counted,items,places⟩ := ParLaws.numbered_ok nodes.val 0 (by have := nodes.property; omega)
  have kept_ := ParLaws.collect_filter_map (ParLaws.gives_enumerate (ParLaws.gives_iter par nodes) counted) _ _ ran
  unfold kept at kept_
  obtain ⟨given,ran,out⟩ := PartialLoop.bound kept_
  have out : given.filterMap id = v.val := SliceParts.ok_same out
  rw [← out]
  have calls := each_calls ran
  constructor
  · rw [← items]
    clear * - calls
    induction calls with
    | nil => simp
    | @cons x y xs ys one _ ih =>
      obtain ⟨c,m,_,_,e⟩ := row_ok nodes classes x.1 x.2 y one
      split at e
      · subst e; simpa using List.Sublist.cons _ ih
      · subst e; simpa using ih
  · intro p mem
    obtain ⟨y,my,e⟩ := List.mem_filterMap.mp mem
    obtain rfl : y = some p := e
    obtain ⟨⟨i,n⟩,mx,one⟩ := ParLaws.each_from ran _ my
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mx
    have hn : nodes.val[j]? = some n := by rw [← items,List.getElem?_map,hj]; rfl
    have hi : i.val = j := by
      have : (numbers.map (·.1.val))[j]? = some i.val := by rw [List.getElem?_map,hj]; rfl
      rw [places] at this
      obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp this
      simpa using e.symm
    obtain ⟨c,m,hc,hm,e⟩ := row_ok nodes classes i n _ one
    split at e
    · cases e
    · rename_i ne
      exact ⟨j,n,m,c,hn,hi ▸ hc,hm,ne,Option.some.inj e⟩

/-- **What `strongest` has to find,** the one loop here that Lean doesn't see, since many threads write to the same words. A word is zero if its class has no
member but the one that names it. Otherwise it is made of the largest alignment in the class and a member with that alignment, whose number is inverted. -/
def Strongest (align : Nat → Nat) (classes : List Std.U32) (best : List Std.U64) : Prop :=
  ∀ (c : Nat) (w : Std.U64), best[c]? = some w →
    if w = 0#u64 then ∀ i, (classes[i]?).map (·.val) = some c → i = c
    else ∃ m, m < 2^32 ∧ (classes[m]?).map (·.val) = some c ∧ w.val = align m * 2^32 + (2^32-1-m) ∧ ∀ i, (classes[i]?).map (·.val) = some c → align i ≤ align m

private theorem inverted {w : Std.U64} {a m : Nat} (small : m < 2^32) (is : w.val = a * 2^32 + (2^32-1-m)) : (~~~(UScalar.cast .U32 w)).val = m := by
  have low : (UScalar.cast .U32 w).val = 2^32-1-m := by
    rw [UScalar.cast_val_eq,is]
    simp only [UScalarTy.numBits]
    omega
  have : (~~~(UScalar.cast .U32 w)).val = 2^32 - 1 - (UScalar.cast .U32 w).val := by
    change (~~~(UScalar.cast .U32 w).bv).toNat = _
    rw [BitVec.toNat_not]
    rfl
  omega

/-- **A folded section goes to one of its class that is at least as aligned.** `classes` are as refinement leaves them. -/
theorem folds_ok (par : Par) (nodes : Slice bald_pe_icf_types.Node) (classes : Slice Std.U32) (best : Slice (core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64)))
    (align : Nat → Nat) (within : ∀ c ∈ classes.val, c.val < best.val.length) (found : Strongest align classes.val (best.val.map (·.1))) :
    ∃ again, represent par classes best = ok again ∧ PartialLoop.Gives (rows par nodes again) fun r => ∀ p ∈ r.val, ∃ (i j : Nat) (n m : bald_pe_icf_types.Node) (c : Std.U32),
      nodes.val[i]? = some n ∧ nodes.val[j]? = some m ∧ classes.val[i]? = some c ∧ classes.val[j]? = some c ∧ align i ≤ align j ∧ n.input ≠ m.input ∧ p = (n.input,m.input) := by
  obtain ⟨again,ran,is⟩ := represent_ok par classes best within
  refine ⟨again,ran,fun r go p mem => ?_⟩
  obtain ⟨i,n,m,k,hn,hk,hm,ne,e⟩ := (rows_ok par nodes again r go).2 p mem
  rw [is,List.getElem?_map] at hk
  obtain ⟨c,hc,hk⟩ := Option.map_eq_some_iff.mp hk
  have inside := within c (List.mem_of_getElem? hc)
  have word := found c.val (best.val[c.val]).1 (by simp [inside])
  rw [List.getElem?_eq_getElem inside] at hk
  change named (best.val[c.val]).1 c = k at hk
  split at word
  · rename_i zero
    obtain rfl : c = k := (named_zero zero).symm.trans hk
    obtain rfl := word i (by rw [hc]; rfl)
    exact absurd (by rw [hn] at hm; cases hm; rfl) ne
  · rename_i some_
    replace hk : ~~~(UScalar.cast .U32 (best.val[c.val]).1) = k := (named_some some_).symm.trans hk
    obtain ⟨j,small,hj,made,most⟩ := word
    have kj : k.val = j := by rw [← hk]; exact inverted small made
    obtain ⟨d,hd,same⟩ := Option.map_eq_some_iff.mp hj
    obtain rfl : d = c := UScalar.eq_of_val_eq same
    exact ⟨i,j,n,m,d,hn,kj ▸ hm,hc,hd,most i (by rw [hc]; rfl),ne,e⟩

#print axioms represent_ok
#print axioms rows_ok
#print axioms folds_ok
end PeFolds
