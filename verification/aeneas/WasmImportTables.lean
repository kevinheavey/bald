import WasmImportRows
import ParseRun
import PartialLoop

/-! What the tables of imports hold after each of their operations. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_wasm_import_rows ParseRun
namespace WasmImportTables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The comparison only takes equal keys for equal. -/
def Exact {K : Type} (e : core.cmp.Eq K) : Prop := ∀ a b, e.partialEqInst.eq a b = ok true → a = b

theorem exact_word : Exact core.cmp.EqU32 := fun a b h => by simpa using h

omit [Foreign σ] [Calls σ] in
theorem exact_text : Exact (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) := fun a b h => by
  simpa [core.str.traits.PartialEqStr.eq] using h

theorem exact_pair {A B : Type} {a : core.cmp.Eq A} {b : core.cmp.Eq B} (ha : Exact a) (hb : Exact b) : Exact (Pair.Insts.CoreCmpEq a b) := by
  intro x y h
  obtain ⟨one,first,h⟩ := bind_ok.mp (show (a.partialEqInst.eq x.1 y.1 >>= fun s => if s then b.partialEqInst.eq x.2 y.2 else ok false) = ok true from h)
  cases one with
  | false => simp at h
  | true => exact Prod.ext (ha _ _ first) (hb _ _ (by simpa using h))

theorem exact_triple {A B C : Type} {a : core.cmp.Eq A} {b : core.cmp.Eq B} {c : core.cmp.Eq C} (ha : Exact a) (hb : Exact b) (hc : Exact c) :
    Exact (TupleVUT.Insts.CoreCmpEq a b c) := by
  intro x y h
  obtain ⟨one,first,h⟩ := bind_ok.mp (show (a.partialEqInst.eq x.1 y.1 >>= fun s => if s then core.tuple.PartialEqPair.eq b.partialEqInst c.partialEqInst x.2 y.2 else ok false) = ok true from h)
  cases one with
  | false => simp at h
  | true => exact Prod.ext (ha _ _ first) (exact_pair hb hc _ _ (by simpa using h))

private theorem split_ok {K V : Type} {e : core.cmp.Eq K} (exact_ : Exact e) {k : K} : ∀ {m l : List (K × V)} {found},
    hashbrown_1.map.HashMap.entry.split e k l m = ok found → ∀ x, found = some x → x.1 ++ x.2.1 :: x.2.2 = l ++ m ∧ x.2.1.1 = k := by
  intro m
  induction m with
  | nil =>
    intro l found h
    have := (by simpa [hashbrown_1.map.HashMap.entry.split] using h : none = found)
    subst this
    exact nofun
  | cons x rest ih =>
    intro l found h
    unfold hashbrown_1.map.HashMap.entry.split at h
    obtain ⟨same_,one,h⟩ := bind_ok.mp h
    cases same_ with
    | true =>
      have := (by simpa using h : some (l,x,rest) = found)
      subst this
      intro y e
      cases e
      exact ⟨rfl,(exact_ _ _ one).symm⟩
    | false =>
      intro y e
      have := ih (l := l ++ [x]) (found := found) (by simpa using h) y e
      simpa using this

/-- An interned item is known by its key, or it becomes the last. -/
theorem intern_ok {K T F : Type} {e : core.cmp.Eq K} (exact_ : Exact e) {hash : core.hash.Hash K} {inst : core.ops.function.FnOnce F Unit T}
    {ids ids' : List (K × Std.U32)} {items items' : alloc.vec.Vec T} {key : K} {item : F} {i : Std.U32} (room : items.val.length < 2^32)
    (run : bald_wasm_values.numbers.intern e hash inst ids items key item = ok (i,ids',items')) :
    (ids' = ids ∧ items' = items ∧ (key,i) ∈ ids) ∨
      ∃ x, inst.call_once item () = ok x ∧ ids' = (key,i) :: ids ∧ items'.val = items.val ++ [x] ∧ i.val = items.val.length := by
  unfold bald_wasm_values.numbers.intern at run
  obtain ⟨⟨en,back⟩,entry,run⟩ := bind_ok.mp run
  unfold hashbrown_1.map.HashMap.entry at entry
  obtain ⟨found,look,entry⟩ := bind_ok.mp entry
  cases found with
  | some x =>
    obtain ⟨l,x,r⟩ := x
    have entry := (by simpa using entry : _ = en ∧ _ = back)
    obtain ⟨rfl,rfl⟩ := entry
    obtain ⟨whole,is_⟩ := split_ok exact_ look _ rfl
    simp only [List.nil_append] at whole
    simp only at is_
    simp [hashbrown_1.map.OccupiedEntry.get,hashbrown_1.map.HashMap.entry.back] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    exact .inl ⟨whole,rfl,by rw [← whole,← is_]; simp⟩
  | none =>
    have entry := (by simpa using entry : _ = en ∧ _ = back)
    obtain ⟨rfl,rfl⟩ := entry
    dsimp only at run
    obtain ⟨_,run,last⟩ := bind_ok.mp run
    obtain ⟨id,c,run⟩ := bind_ok.mp run
    obtain ⟨t,made,run⟩ := bind_ok.mp run
    obtain ⟨items1,push,run⟩ := bind_ok.mp run
    simp [hashbrown_1.map.VacantEntry.insert,hashbrown_1.map.HashMap.entry.back] at run
    subst run
    simp at last
    obtain ⟨rfl,rfl,rfl⟩ := last
    refine .inr ⟨t,made,rfl,PartialLoop.pushed _ push,?_⟩
    rw [← same c,UScalar.cast_val_eq]
    simpa using Nat.mod_eq_of_lt room

/-- What a lookup finds is there. -/
theorem get_ok {K V Q S A H : Type} {e : core.cmp.Eq K} {h : core.hash.Hash K} {b : core.hash.BuildHasher S H} {a : allocator_api2.stable.alloc.Allocator A} {hq : core.hash.Hash Q}
    {eq_ : equivalent.Equivalent Q K} {q : Q} {k : K} (one : ∀ j, eq_.equivalent q j = ok true → j = k) {v : V} : ∀ {m : List (K × V)},
    hashbrown_1.map.HashMap.get e h b a hq eq_ m q = ok (some v) → (k,v) ∈ m := by
  intro m
  induction m with
  | nil => intro run; simp [hashbrown_1.map.HashMap.get] at run
  | cons x rest ih =>
    intro run
    unfold hashbrown_1.map.HashMap.get at run ih
    simp only [List.foldr_cons] at run
    obtain ⟨same_,test,run⟩ := bind_ok.mp run
    cases same_ with
    | true =>
      have := (by simpa using run : x.2 = v)
      rw [← one _ test,← this]
      simp
    | false => exact List.mem_cons_of_mem _ (ih (by simpa using run))

/-- An insertion keeps what other lookups find. -/
theorem insert_ok {K V S A H : Type} {e : core.cmp.Eq K} {h : core.hash.Hash K} {b : core.hash.BuildHasher S H} {a : allocator_api2.stable.alloc.Allocator A}
    {m m' : List (K × V)} {k : K} {v : V} {o} (run : hashbrown_1.map.HashMap.insert e h b a m k v = ok (o,m')) : m' = (k,v) :: m := by
  unfold hashbrown_1.map.HashMap.insert at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  exact (by simpa using run : _ ∧ _ = m').2.symm

private theorem go_ok {K V Q : Type} {eq_ : equivalent.Equivalent Q K} {q : Q} {k : K} (one : ∀ j, eq_.equivalent q j = ok true → j = k) :
    ∀ {m : List (K × V)} {o back}, hashbrown_1.map.HashMap.get_mut.go eq_ q m = ok (o,back) →
      (∀ v, o = some v → (k,v) ∈ m) ∧ ∀ w p, p ∈ back w → p ∈ m ∨ ∃ v, o = some v ∧ w = some p.2 ∧ p.1 = k := by
  intro m
  induction m with
  | nil =>
    intro o back run
    simp [hashbrown_1.map.HashMap.get_mut.go] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨nofun,fun _ _ h => by simp at h⟩
  | cons x rest ih =>
    intro o back run
    unfold hashbrown_1.map.HashMap.get_mut.go at run
    obtain ⟨same_,test,run⟩ := bind_ok.mp run
    cases same_ with
    | true =>
      simp at run
      obtain ⟨rfl,rfl⟩ := run
      have is_ := one _ test
      refine ⟨fun v e => by cases e; rw [← is_]; simp,fun w p h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · cases w with
        | none => exact .inl (by simp)
        | some w => exact .inr ⟨_,rfl,rfl,is_⟩
      · exact .inl (List.mem_cons_of_mem _ h)
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨⟨o1,back1⟩,run1,run⟩ := bind_ok.mp run
      simp at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨a,b⟩ := ih run1
      refine ⟨fun v e => List.mem_cons_of_mem _ (a v e),fun w p h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl (by simp)
      · exact (b w p h).imp (List.mem_cons_of_mem _) id

/-- What a lookup for a change finds is there. Afterwards that entry may be another. -/
theorem get_mut_ok {K V Q S A H : Type} {e : core.cmp.Eq K} {h : core.hash.Hash K} {b : core.hash.BuildHasher S H} {a : allocator_api2.stable.alloc.Allocator A} {hq : core.hash.Hash Q}
    {eq_ : equivalent.Equivalent Q K} {q : Q} {k : K} (one : ∀ j, eq_.equivalent q j = ok true → j = k) {m : List (K × V)} {o back}
    (run : hashbrown_1.map.HashMap.get_mut e h b a hq eq_ m q = ok (o,back)) :
    (∀ v, o = some v → (k,v) ∈ m) ∧ ∀ w p, p ∈ (back w : List (K × V)) → p ∈ m ∨ ∃ v, o = some v ∧ w = some p.2 ∧ p.1 = k := by
  unfold hashbrown_1.map.HashMap.get_mut at run
  obtain ⟨⟨_,_⟩,go_,run⟩ := bind_ok.mp run
  simp at run
  obtain ⟨rfl,rfl⟩ := run
  exact go_ok one go_

/-- A name is looked up by its letters. -/
theorem by_name (q : Str) : ∀ j, (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq (Shared0T.Insts.CoreBorrowBorrow Str)).equivalent q j = ok true → j = q := by
  intro j h
  simp [equivalent.Equivalent.Blanket.equivalent,Shared0T.Insts.CoreBorrowBorrow.borrow,core.str.traits.PartialEqStr.eq] at h
  exact h.symm

open alloc.collections.btree.map in
private theorem cut_ok {K V : Type} {ord : core.cmp.Ord K} (exact_ : ∀ x y, ord.cmp x y = ok .eq → x = y) {k : K} : ∀ {es l : List (K × V)} {h r},
    split (core.borrow.Borrow.Blanket K) ord k es = ok (l,h,r) → es = l ++ h.toList ++ r ∧ ∀ e, h = some e → e.1 = k := by
  intro es
  induction es with
  | nil =>
    intro l h r run
    simp [split] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    exact ⟨rfl,nofun⟩
  | cons x es ih =>
    intro l h r run
    unfold split at run
    obtain ⟨j,here,run⟩ := bind_ok.mp run
    have here := (by simpa [core.borrow.Borrow.Blanket,core.borrow.Borrow.Blanket.borrow] using here : x.1 = j)
    subst here
    obtain ⟨order,test,run⟩ := bind_ok.mp run
    cases order with
    | lt =>
      obtain ⟨⟨l1,h1,r1⟩,more,run⟩ := bind_ok.mp run
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      obtain ⟨a,b⟩ := ih more
      exact ⟨by rw [a]; simp,b⟩
    | eq =>
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨rfl,fun e h => by cases h; exact exact_ _ _ test⟩
    | gt =>
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      exact ⟨rfl,nofun⟩

open alloc.collections.btree.map in
/-- An ordered table has the entry that was put there, and otherwise what it had for other keys. -/
theorem ordered_insert {K V A : Type} {a : core.alloc.AllocatorClone A} {ord : core.cmp.Ord K} (exact_ : ∀ x y, ord.cmp x y = ok .eq → x = y)
    {m m' : BTreeMap K V A} {k : K} {v : V} {o} (run : BTreeMap.insert a ord m k v = ok (o,m')) :
    (k,v) ∈ m'.entries ∧ (∀ p ∈ m'.entries, p = (k,v) ∨ p ∈ m.entries) ∧ ∀ p ∈ m.entries, p.1 = k ∨ p ∈ m'.entries := by
  unfold BTreeMap.insert at run
  obtain ⟨⟨left_,hit,right_⟩,cut,run⟩ := bind_ok.mp run
  obtain ⟨whole,is_⟩ := cut_ok exact_ cut
  have stored : (hit.map Prod.fst).getD k = k := by
    cases hit with
    | none => rfl
    | some e => exact is_ e rfl
  replace run : (if (left_ ++ ((hit.map Prod.fst).getD k,v) :: right_).length ≤ Usize.max then
      ok (hit.map Prod.snd,(⟨left_ ++ ((hit.map Prod.fst).getD k,v) :: right_,true⟩ : BTreeMap K V A)) else fail .maximumSizeExceeded) = ok (o,m') := run
  rw [stored] at run
  split at run
  · simp at run
    obtain ⟨rfl,rfl⟩ := run
    rw [whole]
    refine ⟨by simp,fun p hp => ?_,fun p hp => ?_⟩
    · simp only [List.mem_append,List.mem_cons] at hp ⊢
      tauto
    · simp only [List.mem_append,List.mem_cons,Option.mem_toList] at hp ⊢
      rcases hp with (hp | hp) | hp
      · tauto
      · exact .inl (is_ p hp)
      · tauto
  · simp at run

#print axioms intern_ok
#print axioms ordered_insert
end WasmImportTables
