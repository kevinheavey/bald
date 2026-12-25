import ParLaws
import ParMore
import PartialLoop

/-! What a successful `fold` with `reduce`, `flat_map_iter`, `for_each` and the collection of a set say about the closures under them. -/
open Aeneas Aeneas.Std Result
namespace ParFold
open bald_par PartialLoop

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem each_back {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys := by
  intro xs
  induction xs with
  | nil => intro ys h; cases same h; exact .nil
  | cons x xs ih =>
    intro ys h
    obtain ⟨y, one, h⟩ := bound h
    obtain ⟨zs, more, h⟩ := bound h
    cases same h
    exact .cons one (ih more)

section
variable {Self Item T ID OP ID2 F : Type}

/-- What the workers make of their runs, and `join` of neighbours. -/
theorem folded {inst : rayon.iter.ParallelIterator Self Item} {op : core.ops.function.Fn F (T × Item) T} {identity : core.ops.function.Fn ID Unit T}
    {join : core.ops.function.Fn OP (T × T) T} {identity2 : core.ops.function.Fn ID2 Unit T} {i : Self} {xs : List Item} {id : ID} {f : F} {id2 : ID2} {g : OP} (h : ParLaws.Gives inst i xs)
    (Right : List Item → T → Prop) (start : ∀ z, identity.call id () = ok z → Right [] z) (start2 : ∀ z, identity2.call id2 () = ok z → Right [] z)
    (step : ∀ l a x b, Right l a → op.call f (a, x) = ok b → Right (l ++ [x]) b) (two : ∀ l r a b c, Right l a → Right r b → join.call g (a, b) = ok c → Right (l ++ r) c) {out : T}
    (run : rayon.iter.ParallelIterator.reduce.default (rayon.iter.fold.Fold.Insts.RayonIterParallelIterator inst op identity) join identity2 ⟨i, id, f⟩ id2 g = ok out) : Right xs out := by
  have folds : ∀ (ys : List Item) {l : List Item} {a b : T}, Right l a → ys.foldlM (fun a x => op.call f (a, x)) a = ok b → Right (l ++ ys) b := by
    intro ys
    induction ys with
    | nil => intro l a b r h; cases same h; simpa using r
    | cons y ys ih =>
      intro l a b r h
      rw [List.foldlM_cons] at h
      obtain ⟨c, one, h⟩ := bound h
      simpa using ih (step _ _ _ _ r one) h
  have tree : ∀ (t : Runs Item) (n : Nat) {t' : Runs T} {y : T}, t.mapRuns (fun _ xs => do
      let start ← identity.call id ()
      let y ← xs.foldlM (fun a x => op.call f (a, x)) start
      ok [y]) n = ok t' → t'.join (rayon.iter.ParallelIterator.fold join identity2 id2 g) (fun a b => join.call g (a, b)) = ok y → Right t.items y := by
    intro t
    induction t with
    | one ys =>
      intro n t' y h k
      simp only [Runs.mapRuns] at h
      obtain ⟨zs, h1, e⟩ := bound h
      cases same e
      obtain ⟨z, s, h1⟩ := bound h1
      obtain ⟨y', all, h1⟩ := bound h1
      cases same h1
      unfold Runs.join rayon.iter.ParallelIterator.fold at k
      obtain ⟨z2, s2, k⟩ := bound k
      rw [List.foldlM_cons] at k
      obtain ⟨c, one, k⟩ := bound k
      cases same k
      exact two [] _ _ _ _ (start2 _ s2) (by simpa using folds ys (start _ s) all) one
    | two l r il ir =>
      intro n t' y h k
      obtain ⟨l', h1, h⟩ := bound h
      obtain ⟨r', h2, h⟩ := bound h
      cases same h
      obtain ⟨a, k1, k⟩ := bound k
      obtain ⟨b, k2, k⟩ := bound k
      exact two _ _ _ _ _ (il _ h1 k1) (ir _ h2 k2) k
  unfold rayon.iter.ParallelIterator.reduce.default at run
  obtain ⟨items, drive, run⟩ := bound run
  obtain ⟨base, first, drive⟩ := bound drive
  obtain ⟨runs, cut, drive⟩ := bound drive
  cases same drive
  rw [← ParLaws.driven h first]
  exact tree base.runs 0 cut run
#print axioms folded

/-- The items of the iterators that the closure makes, one after the other. -/
theorem flat_items {SI Iter : Type} {inst : rayon.iter.ParallelIterator Self Item} {fn : core.ops.function.Fn F Item SI} {into : core.iter.traits.collect.IntoIterator SI T Iter} {i : Self} {f : F} {xs : List Item}
    (h : ParLaws.Gives inst i xs) {items : Items T} (run : (rayon.iter.flat_map_iter.FlatMapIter.Insts.RayonIterParallelIterator inst fn into).drive ⟨i, f⟩ = ok items) :
    ∃ yss : List (List T), items.all = yss.flatten ∧ List.Forall₂ (fun x ys => ∃ s it, fn.call f x = ok s ∧ into.into_iter s = ok it ∧ alloc.vec.FromIteratorVec.iterToList into.iteratorInst it [] = ok ys) xs yss := by
  obtain ⟨base, first, run⟩ := bound run
  obtain ⟨runs, cut, run⟩ := bound run
  cases same run
  rw [← ParLaws.driven h first]
  suffices ∀ (t : Runs Item) (n : Nat) {t' : Runs T}, t.mapRuns (fun _ xs => do
      let all ← each (fun x => do
        let s ← fn.call f x
        let it ← into.into_iter s
        alloc.vec.FromIteratorVec.iterToList into.iteratorInst it []) xs
      ok all.flatten) n = ok t' →
      ∃ yss : List (List T), t'.items = yss.flatten ∧ List.Forall₂ (fun x ys => ∃ s it, fn.call f x = ok s ∧ into.into_iter s = ok it ∧ alloc.vec.FromIteratorVec.iterToList into.iteratorInst it [] = ok ys) t.items yss from
    this base.runs 0 cut
  intro t
  induction t with
  | one ys =>
    intro n t' h
    simp only [Runs.mapRuns] at h
    obtain ⟨zs, h1, e⟩ := bound h
    cases same e
    obtain ⟨yss, all, h1⟩ := bound h1
    cases same h1
    refine ⟨yss, rfl, (each_back all).imp fun x y one => ?_⟩
    obtain ⟨s, a, one⟩ := bound one
    obtain ⟨it, b, one⟩ := bound one
    exact ⟨s, it, a, b, one⟩
  | two l r il ir =>
    intro n t' h
    obtain ⟨l', h1, h⟩ := bound h
    obtain ⟨r', h2, h⟩ := bound h
    cases same h
    obtain ⟨a, ea, fa⟩ := il _ h1
    obtain ⟨b, eb, fb⟩ := ir _ h2
    exact ⟨a ++ b, by show l'.items ++ r'.items = _; rw [ea, eb, List.flatten_append], List.rel_append fa fb⟩
#print axioms flat_items
end

/-- A set has the items that it is collected from. -/
theorem set_items {V : Type} {Hash Build Default : Type _} [DecidableEq V] (eq : core.cmp.Eq V) (compare : ∀ x y, eq.partialEqInst.eq x y = ok (decide (x = y))) {hash : Hash} {build : Build} {def_ : Default} {items : Items V}
    {s : std.collections.hash.set.HashSet V} (run : (std.collections.hash.set.HashSetVSGlobal.Insts.RayonIterFromParallelIterator eq hash build def_).from_items items = ok s) : ∀ k, k ∈ s.keys ↔ k ∈ items.all := by
  suffices ∀ (xs : List V) {a b : std.collections.hash.set.HashSet V}, xs.foldlM (fun s x => do let (_, s) ← s.insert eq x; ok s) a = ok b → ∀ k, k ∈ b.keys ↔ k ∈ a.keys ∨ k ∈ xs by
    intro k; simpa using this items.all run k
  intro xs
  induction xs with
  | nil => intro a b h k; cases same h; simp
  | cons x xs ih =>
    intro a b h k
    rw [List.foldlM_cons] at h
    obtain ⟨c, one, h⟩ := bound h
    obtain ⟨⟨_, c'⟩, put, one⟩ := bound one
    cases same one
    have e := same ((std.collections.hash.set.HashSet.insert.spec eq a x fun y => compare y x).symm.trans put)
    rw [ih h k, List.mem_cons, ← (Prod.mk.inj e).2]
    split
    · constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl (by assumption)
        · exact .inr h
    · simp only [List.mem_cons]; tauto
#print axioms set_items

/-- `for_each` over numbered `&mut` items puts back what the closure makes of each. -/
theorem written {T F : Type} {par : Par} {s : Slice T} {fn : Writes F (Std.Usize × T) T} {f : F} {e : rayon.iter.enumerate.Enumerate (rayon.slice.IterMut T)}
    (run : rayon.iter.ParallelIterator.for_each.default (rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT T)) fn ⟨⟨par, s⟩⟩ f = ok e) :
    e.base.slice.val.length = s.val.length ∧ ∀ (n : Nat) x, s.val[n]? = some x → ∃ (i : Std.Usize) (y : T), i.val = n ∧ fn.call f (i, x) = ok y ∧ e.base.slice.val[n]? = some y := by
  obtain ⟨items, drive, run⟩ := bound run
  obtain ⟨out, all, run⟩ := bound run
  obtain ⟨base, put, run⟩ := bound run
  cases same run
  have room := s.property
  obtain ⟨ys, num, at_, places⟩ := ParLaws.numbered_ok s.val 0 (by omega)
  have h := ParLaws.driven (ParLaws.gives_enumerate (ParLaws.gives_iter_mut par s) num) drive
  have each_ := each_back all
  rw [h] at each_
  have put : (if h : out.length = s.val.length then ok ({ (⟨par, s⟩ : rayon.slice.IterMut T) with slice := .from out (h ▸ s.property) }) else fail .panic) = ok base := put
  split at put
  · rename_i len
    cases same put
    refine ⟨by simpa using len, fun n x hx => ?_⟩
    obtain ⟨hn, ex⟩ := List.getElem?_eq_some_iff.mp hx
    have ly : ys.length = s.val.length := by rw [← at_, List.length_map]
    obtain ⟨lens, pairs⟩ := List.forall₂_iff_get.mp each_
    have one := pairs n (by omega) (by omega)
    simp only [List.get_eq_getElem] at one
    have e2 : (ys[n]'(by omega)).2 = x := by
      rw [← ex]
      have := congrArg (·[n]?) at_
      simpa [List.getElem?_eq_getElem (show n < ys.length by omega), List.getElem?_eq_getElem hn] using this
    have e1 : (ys[n]'(by omega)).1.val = n := by
      have := congrArg (·[n]?) places
      simpa [List.getElem?_eq_getElem (show n < ys.length by omega), hn] using this
    refine ⟨(ys[n]'(by omega)).1, out[n]'(by omega), e1, ?_, ?_⟩
    · rw [← e2]; exact one
    · simp [List.getElem?_eq_getElem (show n < out.length by omega)]
  · simp at put
#print axioms written
end ParFold
