import DropDefined
import LateRefs

/-! `keep` filters the references of a member in place, and `dropped_exact` says what `drop_defined_earlier` leaves. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_resolve_extract_pipeline
namespace DropDefined
open PartialLoop (bound got got_mut returns)
open DropMap (Firsts look same Lowers)
open SegmentClaims (Defining Defines Rose Dropped keep)
open SeedNeeds (Table Entry)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `keep` leaves the entries that the closure accepts, in order. -/
theorem keep_exact {F : Type} (fn : core.ops.function.Fn F Entry Bool) {f : F} {es es' : alloc.vec.Vec Entry} {cs cs' want} (Keep : Entry → Prop) [DecidablePred Keep]
    (verdict : ∀ q ∈ es.val, ∀ b, fn.call f q = ok b → (b = true ↔ Keep q)) (run : bald_resolve_extract_speculate.keep fn es cs want f = ok (cs', es')) : es'.val = es.val.filter fun q => Keep q := by
  unfold bald_resolve_extract_speculate.keep at run
  obtain ⟨⟨es1, cs1, kept⟩, looped, run⟩ := bound run
  have done_ : es1.val.take kept.val = es.val.filter fun q => Keep q := by
    clear run
    unfold bald_resolve_extract_speculate.keep_loop at looped
    refine returns (inv := fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec Entry × alloc.vec.Vec (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer) × Std.Usize =>
        x.1.end.val = es.val.length ∧ x.1.start.val ≤ es.val.length ∧ x.2.2.2.val ≤ x.1.start.val ∧ x.2.1.val.length = es.val.length ∧ x.2.1.val.drop x.1.start.val = es.val.drop x.1.start.val ∧
          x.2.1.val.take x.2.2.2.val = (es.val.take x.1.start.val).filter fun q => Keep q)
      (post := fun y => y.1.val.take y.2.2.val = es.val.filter fun q => Keep q) ?_ ⟨rfl, Nat.zero_le _, Nat.le_refl _, rfl, rfl, by simp⟩ looped
    clear looped
    rintro ⟨it, e1, c1, k⟩ r ⟨last, le, small, size, rest, front⟩ step
    dsimp only at last le small size rest front step
    unfold bald_resolve_extract_speculate.keep_loop.body at step
    obtain ⟨⟨o, it'⟩, next, step⟩ := bound step
    have what := LateRefs.next_exact next
    cases o with
    | none =>
      cases same step
      show e1.val.take k.val = _
      rw [front, List.take_of_length_le (by have := what.1; omega)]
    | some n =>
      obtain ⟨rfl, lt, moved, same_⟩ := what
      obtain ⟨q, item, step⟩ := bound step
      have item := got _ item
      have hn : it.start.val < es.val.length := by omega
      have item0 : es.val[it.start.val]? = some q := by
        have a := congrArg (·[0]?) rest
        simp only [List.getElem?_drop, Nat.add_zero] at a
        rw [← a]; exact item
      have rest' : e1.val.drop (it.start.val + 1) = es.val.drop (it.start.val + 1) := by
        have := congrArg (List.drop 1) rest
        simpa [List.drop_drop] using this
      have grows : es.val.take (it.start.val + 1) = es.val.take it.start.val ++ [q] := by rw [List.take_add_one, item0]; rfl
      obtain ⟨b, asked, step⟩ := bound step
      have said := verdict q (List.mem_of_getElem? item0) b asked
      cases b with
      | false =>
        cases same step
        refine ⟨by rw [same_]; exact last, by dsimp only; omega, by dsimp only; omega, size, by dsimp only; rw [moved]; exact rest', ?_⟩
        dsimp only
        have no : ¬Keep q := fun h => by simpa using said.mpr h
        rw [moved, grows, List.filter_append, front]; simp [no]
      | true =>
        have yes : Keep q := said.mp rfl
        have step := (ite_eq_left rfl).symm.trans step
        obtain ⟨⟨_, back⟩, mark, step⟩ := bound step
        have mark := (got_mut _ mark).2
        obtain ⟨⟨e2, c2⟩, pair, step⟩ := bound step
        have wrote : e2 = back q := by
          cases want with
          | false => exact (Prod.mk.inj (same pair)).1.symm
          | true =>
            have pair := (ite_eq_left rfl).symm.trans pair
            obtain ⟨⟨_, _⟩, _, pair⟩ := bound pair
            obtain ⟨⟨⟨_, _⟩, _⟩, _, pair⟩ := bound pair
            exact (Prod.mk.inj (same pair)).1.symm
        obtain ⟨k', add, step⟩ := bound step
        obtain ⟨z, a1, a2, vz⟩ := Straight.plusSize k 1#usize (by have := e1.slice.property; have : e1.val.length ≤ Std.Usize.max := this; have : (1#usize : Std.Usize).val = 1 := rfl; omega)
        obtain rfl : k' = z := by first | exact same (add.symm.trans a1) | exact (same add).symm.trans a2
        have vk : k'.val = k.val + 1 := vz
        cases same step
        have val_ : e2.val = e1.val.set k.val q := by rw [wrote]; exact mark q
        refine ⟨by rw [same_]; exact last, by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [val_, List.length_set]; exact size, ?_, ?_⟩
        · dsimp only
          rw [moved, val_, List.drop_set_of_lt (by omega)]; exact rest'
        · dsimp only
          rw [vk, moved, val_, grows, List.filter_append, ← front, List.take_add_one, List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self (by omega)]
          simp [yes]
  obtain ⟨es2, cut, run⟩ := bound run
  obtain ⟨es3, cut', val_⟩ := Straight.result (alloc.vec.Vec.truncate_spec es1 kept)
  cases same (cut.symm.trans cut')
  rw [← done_, ← val_]
  cases want with
  | false => exact congrArg (fun x : alloc.vec.Vec Entry => x.val) (Prod.mk.inj (same run)).2.symm
  | true =>
    have run := (ite_eq_left rfl).symm.trans run
    obtain ⟨_, _, run⟩ := bound run
    exact congrArg (fun x : alloc.vec.Vec Entry => x.val) (Prod.mk.inj (same run)).2.symm
#print axioms keep_exact

section
variable {M : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M)

open Classical in
theorem keep_each {t : Table} {found : List (List Entry)} : ∀ (is : List Std.Usize) (ess out : List (List Entry)) (done_ : List Std.Usize), is.length = ess.length → out.length = ess.length →
    (∀ (n : Nat) (es : List Entry), ess[n]? = some es → out[n]? = some (es.filter fun q => ¬Dropped members m t found (done_ ++ is.take (n + 1)) q)) → out = keep members m t found done_ is ess := by
  intro is
  induction is with
  | nil => intro ess out done_ a b _; cases ess with | nil => exact List.length_eq_zero_iff.mp b | cons _ _ => cases a
  | cons i is ih =>
    intro ess out done_ a b all
    cases ess with
    | nil => cases a
    | cons es ess =>
      cases out with
      | nil => cases b
      | cons o out =>
        unfold keep
        have h0 := all 0 es rfl
        rw [List.getElem?_cons_zero, Option.some.injEq] at h0
        rw [h0]
        congr 1
        refine ih ess out (done_ ++ [i]) (by simpa using a) (by simpa using b) fun n e he => ?_
        have := all (n + 1) e (by simpa using he)
        rw [List.getElem?_cons_succ, List.take_succ_cons] at this
        rw [List.append_assoc]; exact this

theorem zip_numbers {α : Type} {xs : List α} {ys : List (Std.Usize × α)} (a : ys.map Prod.snd = xs) (b : (ys.map fun y => y.1.val) = List.range' 0 xs.length) {y : Std.Usize × α} :
    y ∈ ys ↔ xs[y.1.val]? = some y.2 := by
  have len : ys.length = xs.length := by rw [← a, List.length_map]
  have fst (n : Nat) (h : n < ys.length) : (ys[n]).1.val = n := by
    have := congrArg (·[n]?) b
    simpa [List.getElem?_eq_getElem h, show n < xs.length by omega] using this
  have snd (n : Nat) (h : n < ys.length) : xs[n]? = some (ys[n]).2 := by rw [← a, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp h
    rw [fst n hn]; exact snd n hn
  · intro h
    obtain ⟨hx, _⟩ := List.getElem?_eq_some_iff.mp h
    have hn : y.1.val < ys.length := by omega
    have e : ys[y.1.val] = y := Prod.ext (UScalar.eq_of_val_eq (fst _ hn)) (Option.some.inj ((snd _ hn).symm.trans h))
    rw [← e]; exact List.getElem_mem hn

/-- **What is left of the references**: those whose name no member up to theirs defines, of the members that the segment loads. -/
theorem dropped_exact {par : bald_par.Par} {t : Table} {c : bald_resolve_extract_chosen.Chosen (σ := σ)} {flags : Slice Bool} {claimed : Slice (Std.Usize × Std.Usize)} {found found' : Slice Adds} {why : Bool} (len : claimed.val.length = found.val.length)
    (run : bald_resolve_extract_speculate.drop_defined_earlier members par m (t, c, flags) claimed found why = ok found') :
    found'.val.map (fun x => x.1.val) = keep members m t (found.val.map fun x => x.1.val) [] (claimed.val.map Prod.snd) (found.val.map fun x => x.1.val) := by
  classical
  unfold bald_resolve_extract_speculate.drop_defined_earlier at run
  dsimp only at run
  obtain ⟨i, h, run⟩ := bound run
  cases same h
  obtain ⟨fi, h, run⟩ := bound run
  cases same h
  obtain ⟨risen, collected, run⟩ := bound run
  -- The set has the names that have risen.
  have names : ∀ k, k ∈ risen.keys ↔ Rose t (found.val.map fun x => x.1.val) k := by
    obtain ⟨items, drive, collected⟩ := bound collected
    obtain ⟨yss, flat, each_⟩ := ParFold.flat_items (ParLaws.gives_iter par found) drive
    intro k
    rw [ParFold.set_items core.cmp.EqUsize DropMap.eq_size collected k, flat, List.mem_flatten]
    have list_ (x : Adds) (ys : List Std.Usize) (h : ∃ s it, bald_resolve_extract_speculate.drop_defined_earlier.closure.Insts.CoreOpsFunctionFnTupleShared8PairVecQueueEntryVecPairShared10SliceU8WhyReferrerRisen.call members t x = ok s ∧
        core.iter.traits.collect.IntoIterator.Blanket.into_iter bald_resolve_extract_speculate.Risen.Insts.CoreIterTraitsIteratorIteratorUsize s = ok it ∧
        alloc.vec.FromIteratorVec.iterToList bald_resolve_extract_speculate.Risen.Insts.CoreIterTraitsIteratorIteratorUsize it [] = ok ys) : k ∈ ys ↔ ∃ q ∈ x.1.val, q.entry.key = ok k ∧ q.definition_state t ≠ ok .None := by
      obtain ⟨s, it, h1, h2, h3⟩ := h
      obtain ⟨es, cs⟩ := x
      obtain ⟨_, hi, h1⟩ := bound (show (do let i ← core.slice.Slice.iter es.deref; ok (⟨t, i⟩ : bald_resolve_extract_speculate.Risen)) = ok s from h1)
      cases same hi
      cases same h1
      cases same h2
      rw [risen_list t _ (Nat.le_refl _) h3 k]
      simp [LoopWalk.items, alloc.vec.Vec.deref]
    constructor
    · rintro ⟨ys, my, mk⟩
      obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp my
      obtain ⟨lens, pairs⟩ := List.forall₂_iff_get.mp each_
      have one := pairs n (by omega) hn
      obtain ⟨q, mq, rest⟩ := (list_ _ _ one).mp (by simpa only [List.get_eq_getElem, e] using mk)
      exact ⟨_, List.mem_map_of_mem (List.getElem_mem _), q, mq, rest⟩
    · rintro ⟨es, me, q, mq, rest⟩
      obtain ⟨x, mx, rfl⟩ := List.mem_map.mp me
      obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp mx
      obtain ⟨lens, pairs⟩ := List.forall₂_iff_get.mp each_
      have one := pairs n hn (by omega)
      refine ⟨_, List.getElem_mem (show n < yss.length by omega), (list_ _ _ one).mpr ⟨q, ?_, rest⟩⟩
      simpa only [List.get_eq_getElem, e] using mq
  obtain ⟨b, empty, run⟩ := bound run
  cases b with
  | true =>
    cases same run
    have none_ : risen.keys = [] := by simpa using same empty
    refine keep_each members m _ _ _ [] (by simpa using len) rfl fun n es he => ?_
    rw [he, eq_comm, Option.some.injEq, List.filter_eq_self]
    rintro q _
    simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨k, _, rose, _⟩
    have := (names k).mpr rose
    rw [none_] at this; cases this
  | false =>
    have run := (ite_eq_right (by simp)).symm.trans run
    obtain ⟨i1, h, run⟩ := bound run
    cases same h
    obtain ⟨e, h, run⟩ := bound run
    cases same h
    obtain ⟨f, h, run⟩ := bound run
    cases same h
    obtain ⟨first, reduced, run⟩ := bound run
    have room := claimed.property
    obtain ⟨ys, num, at_, places⟩ := ParLaws.numbered_ok claimed.val 0 (by omega)
    have right := ParFold.folded (ParLaws.gives_enumerate (ParLaws.gives_iter par claimed) num) (Right members m risen.keys)
      (fun z h => by cases same h; exact right_none members m _) (fun z h => by cases same h; exact right_none members m _)
      (fun l a x b r h => item_exact members m r h) (fun l r a b c ra rb h => merge_exact members m ra rb h) reduced
    obtain ⟨⟨im, back⟩, h, run⟩ := bound run
    obtain ⟨_, hi, h⟩ := bound (show (do let i ← ok (⟨par, found⟩ : rayon.slice.IterMut Adds); ok (i, rayon.slice.IterMut.slice)) = ok (im, back) from h)
    cases same hi
    cases same h
    obtain ⟨⟨e1, back1⟩, h, run⟩ := bound run
    cases same h
    obtain ⟨e2, wrote, run⟩ := bound run
    cases same run
    obtain ⟨size, all⟩ := ParFold.written wrote
    refine keep_each members m _ _ _ [] (by simpa using len) (by simpa using size) fun n es he => ?_
    rw [List.getElem?_map] at he
    obtain ⟨⟨es, cs⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨p, ⟨es', cs'⟩, vp, call, hy⟩ := all n _ hx
    rw [List.getElem?_map]
    refine (congrArg (Option.map _) hy).trans ?_
    obtain ⟨⟨cs2, es2⟩, kept, call⟩ := bound call
    cases same call
    rw [Option.map_some, Option.some.injEq]
    refine keep_exact _ (fun q => ¬Dropped members m t _ ([] ++ (claimed.val.map Prod.snd).take (n + 1)) q) (fun q _ b said => ?_) kept
    unfold bald_resolve_extract_speculate.drop_defined_earlier.closure_3.closure.Insts.CoreOpsFunctionFnTupleShared25QueueEntryBool.call at said
    dsimp only at said
    obtain ⟨k, key, said⟩ := bound said
    have key : q.entry.key = ok k := key
    obtain ⟨o, got_, said⟩ := bound said
    have got_ : o = look first k := by
      have h := std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize first k id (fun _ _ => rfl) (fun x => DropMap.eq_size k x)
      exact same (got_.symm.trans h)
    obtain ⟨b', none_, said⟩ := bound said
    have be : b = b' := by
      cases b' with
      | true => exact (same said).symm
      | false =>
        have said := (ite_eq_right (by simp)).symm.trans said
        obtain ⟨_, _, said⟩ := bound said
        obtain ⟨_, _, said⟩ := bound said
        exact (same said).symm
    subst be
    have means : b = true ↔ ∀ d, look first k = some d → n < d.val := by
      rw [← got_]
      cases o with
      | none => cases same none_; simp
      | some d =>
        have none_ : decide (d > p) = b := same none_
        rw [← none_]
        simp only [decide_eq_true_eq, Option.some.injEq, forall_eq', ← vp]
        exact Iff.rfl
    rw [means, List.nil_append]
    have sees (d : Std.Usize) : Sees members m risen.keys ys k d ↔ ∃ x, claimed.val[d.val]? = some x ∧ Defines members m x.2 k ∧ k ∈ risen.keys := by
      constructor
      · rintro ⟨x, mx, rfl, h⟩; exact ⟨x.2, (zip_numbers at_ places).mp mx, h⟩
      · rintro ⟨x, hx, h⟩; exact ⟨(d, x), (zip_numbers at_ places).mpr hx, rfl, h⟩
    constructor
    · rintro far ⟨k', key', rose, i, mi, defines⟩
      cases same (key.symm.trans key')
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp mi
      have hj' : j < n + 1 ∧ j < claimed.val.length := by simpa using hj
      have room' : j ≤ Std.Usize.max := by omega
      obtain ⟨d, hd, low⟩ := right.low k ⟨j, by scalar_tac⟩ ((sees _).mpr ⟨claimed.val[j], List.getElem?_eq_getElem hj'.2, by simpa [← e] using defines, (names k).mpr rose⟩)
      have := far d hd
      have low : d.val ≤ j := low
      omega
    · intro kept d hd
      by_contra near
      apply kept
      obtain ⟨x, hx, defines, mk⟩ := (sees d).mp (right.source _ (DropMap.look_mem hd))
      refine ⟨k, key, (names k).mp mk, x.2, ?_, defines⟩
      rw [List.mem_iff_getElem?]
      exact ⟨d.val, by rw [List.getElem?_take_of_lt (by omega), List.getElem?_map, hx]; rfl⟩
#print axioms dropped_exact
end
end DropDefined
