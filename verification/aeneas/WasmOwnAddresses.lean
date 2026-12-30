import WasmIntern
import OverflowMode
import WasmCut
import Aeneas.Std.BTreeMapSpec

/-! The module's own globals for addresses. They follow each other, and two symbols share one only if they are the same missing thing. -/
open Aeneas Aeneas.Std Result bald_wasm_values PartialLoop WasmIntern alloc.collections.btree.map
namespace WasmOwnAddresses
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Ref := Std.Usize × Std.Usize
abbrev Missing := Std.U8 × Str × Option Std.U64

/-! ## Keys -/

/-- Symbols are ordered by object, then by their places. -/
def rank (r : Ref) : Nat := r.1.val * 2^64 + r.2.val

theorem small (n : Std.Usize) : n.val < 2^64 := by
  have : n.val ≤ Std.Usize.max := by scalar_tac
  rcases System.Platform.numBits_eq with e | e <;> simp [Std.Usize.max, Std.Usize.numBits, UScalarTy.numBits, e] at this <;> omega

theorem rank_inj {a b : Ref} (h : rank a = rank b) : a = b := by
  have := small a.2
  have := small b.2
  unfold rank at h
  exact Prod.ext (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq (by omega))

theorem compares : Compares (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) rank := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  have := small b
  have := small d
  change core.tuple.OrdPair.cmp core.cmp.OrdUsize core.cmp.OrdUsize (a, b) (c, d) = _
  simp only [core.tuple.OrdPair.cmp, core.cmp.OrdUsize, core.cmp.impls.OrdUsize.cmp, rank]
  generalize e : compare (a.val*2^64+b.val) (c.val*2^64+d.val) = o
  rcases Nat.lt_trichotomy a.val c.val with h | h | h
  · rw [← e, Nat.compare_eq_lt.mpr (by omega)]
    simp [Nat.compare_eq_lt.mpr h]
  · rcases Nat.lt_trichotomy b.val d.val with k | k | k
    · rw [← e, Nat.compare_eq_lt.mpr (by omega)]
      simp [h, Nat.compare_eq_lt.mpr k]
    · rw [← e, Nat.compare_eq_eq.mpr (by omega)]
      simp [h, k]
    · rw [← e, Nat.compare_eq_gt.mpr (by omega)]
      simp [h, Nat.compare_eq_gt.mpr k]
  · rw [← e, Nat.compare_eq_gt.mpr (by omega)]
    simp [Nat.compare_eq_gt.mpr h]

abbrev keyEq : core.cmp.Eq Missing := TupleVUT.Insts.CoreCmpEq core.cmp.EqU8 (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
  (core.option.Option.Insts.CoreCmpEq core.cmp.EqU64)

theorem exact_ : Exact keyEq := by
  rintro ⟨a, s, v⟩ ⟨b, t, w⟩
  change core.tuple.PartialEqTriple.eq _ _ _ _ _ = _ ↔ _
  by_cases h : a = b <;> by_cases k : s = t <;> cases v <;> cases w <;>
    simp_all [core.tuple.PartialEqTriple.eq, core.tuple.PartialEqPair.eq, core.cmp.PartialEqShared, core.option.PartialEqOption.eq]

/-! ## The globals -/

/-- **What is known of the globals.** `supplied` are those of the loader. `tells` says of a symbol which missing thing it is, if any. -/
structure Homes (supplied : List (Ref × Std.U32)) (tells : Ref → Option Missing) (g : numbers.AddressGlobals) : Prop where
  sorted : Ordered rank g.of.entries
  kept : ∀ p ∈ supplied, p ∈ g.of.entries
  shared : Interned (fun k r => tells r = some k) g.missing g.own.val
  /-- A symbol has a global of the loader, or one that is for it or for the missing thing that it is. -/
  own : ∀ r n, (r, n) ∈ g.of.entries → (r, n) ∈ supplied ∨ ∃ (p : Nat) (o : Ref), g.own.val[p]? = some o ∧ n.val = g.first.val+p ∧
    (tells r = none ∧ o = r ∨ ∃ k p', tells r = some k ∧ (k, p') ∈ (g.missing : List (Missing × Std.U32)) ∧ p'.val = p)
  /-- Each of the module's own is for some symbol. -/
  used : ∀ (p : Nat) o, g.own.val[p]? = some o → ∃ n, (o, n) ∈ g.of.entries ∧ (o, n) ∉ supplied ∧ n.val = g.first.val+p

theorem Homes.new {supplied : BTreeMap Ref Std.U32 alloc.alloc.Global} {tells} {first : Std.U32} (sorted : Ordered rank supplied.entries) :
    Gives (numbers.AddressGlobals.new supplied first) fun g => Homes supplied.entries tells g ∧ g.first = first := by
  unfold numbers.AddressGlobals.new
  refine Gives.step fun m made => Gives.ret ⟨?_, rfl⟩
  cases ok_inj made
  exact ⟨sorted, fun _ h => h, ⟨by simp, by simp⟩, fun r n h => .inl h, by simp⟩

/-- One number for each symbol. -/
theorem Homes.one {supplied tells g} (h : Homes supplied tells g) {r : Ref} {n m : Std.U32} (hn : (r, n) ∈ g.of.entries) (hm : (r, m) ∈ g.of.entries) :
    n = m := by
  have nodup : (g.of.entries.map (rank ·.1)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact h.sorted.imp fun lt => Nat.ne_of_lt lt
  exact congrArg Prod.snd (List.inj_on_of_nodup_map nodup hn hm rfl)

theorem plus {a b c : Std.U32} (room : a.val+b.val < 2^32) (h : a + b = ok c ∨ lift (Std.U32.wrapping_add a b) = ok c) : c.val = a.val+b.val := by
  obtain ⟨v, add, eq⟩ := Wasm.Cut.returned (Std.U32.add_spec (x := a) (y := b) (by scalar_tac))
  rcases h with h | h
  · rw [← ok_inj (add.symm.trans h)]; exact eq
  · have spec := UScalar.add_equiv a b
    rw [add] at spec
    have : v = c := ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm).symm.trans (ok_inj h)
    rw [← this]; exact eq

theorem minus {a c : Std.U32} (pos : 0 < a.val) (h : a - 1#u32 = ok c ∨ lift (Std.U32.wrapping_sub a 1#u32) = ok c) : c.val = a.val-1 := by
  obtain ⟨v, sub, eq⟩ := Wasm.Cut.returned (Std.U32.sub_spec (x := a) (y := 1#u32) (by simp; omega))
  have eq : v.val = a.val-1 := by simpa using eq.1
  rcases h with h | h
  · rw [← ok_inj (sub.symm.trans h)]; exact eq
  · have spec := UScalar.sub_equiv a 1#u32
    rw [sub] at spec
    have : v = c := ((UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm).symm.trans (ok_inj h)
    rw [← this]; exact eq

/-- **A symbol gets a global,** and those before keep theirs. -/
theorem address_ok {T : Type} (inst : core.ops.function.FnOnce T Unit (Option Missing)) {supplied tells} {g : numbers.AddressGlobals}
    (h : Homes supplied tells g) (r : Ref) (f : T) (told_ : ∀ x, inst.call_once f () = ok x → x = tells r)
    (room : g.first.val+g.own.val.length+1 < 2^32) :
    Gives (numbers.AddressGlobals.add inst g r f) fun g' => Homes supplied tells g' ∧ g'.first = g.first ∧ (∃ n, (r, n) ∈ g'.of.entries) ∧
      ∀ p ∈ g.of.entries, p ∈ g'.of.entries := by
  obtain ⟨l, hit, right, run, cut⟩ := split.spec compares r h.sorted
  unfold numbers.AddressGlobals.add
  refine Gives.step fun ⟨e, back⟩ opened => ?_
  unfold BTreeMap.entry at opened
  rw [run] at opened
  cases hit with
  | some x =>
    have opened := (by simpa using opened : _ = e ∧ _ = back)
    obtain ⟨rfl, rfl⟩ := opened
    have whole : l ++ x :: right = g.of.entries := by simpa using cut.join.symm
    have is_ : x.1 = r := rank_inj (cut.equal x rfl)
    refine Gives.ret ?_
    simp only [whole]
    exact ⟨⟨h.sorted, h.kept, h.shared, h.own, h.used⟩, trivial, ⟨x.2, by rw [← is_, ← whole]; simp⟩, fun _ hp => hp⟩
  | none =>
    have opened := (by simpa using opened : _ = e ∧ _ = back)
    obtain ⟨rfl, rfl⟩ := opened
    have whole : g.of.entries = l ++ right := by simpa using cut.join
    have fresh : ∀ n, (r, n) ∉ g.of.entries := by
      intro n mem
      rw [whole] at mem
      rcases List.mem_append.mp mem with m | m
      · exact Nat.lt_irrefl (rank r) (cut.before (r, n) m)
      · exact Nat.lt_irrefl (rank r) (cut.after (r, n) m)
    have ordered : ∀ n : Std.U32, Ordered rank (l ++ (r, n) :: right) := by
      intro n
      have s := h.sorted
      rw [whole] at s
      obtain ⟨a, b, c⟩ := List.pairwise_append.mp s
      refine List.pairwise_append.mpr ⟨a, List.pairwise_cons.mpr ⟨cut.after, b⟩, fun x hx y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact cut.before _ hx
      · exact c x hx y hy
    have mem_ : ∀ (n : Std.U32) p, p ∈ l ++ (r, n) :: right ↔ p = (r, n) ∨ p ∈ g.of.entries := by
      intro n p
      rw [whole]; simp only [List.mem_append, List.mem_cons]; tauto
    refine Gives.step fun o told => ?_
    have told := told_ o told
    subst told
    refine Gives.step fun ⟨own, missing, place⟩ got_ => Gives.step fun n sum => Gives.step fun ⟨i1, insert⟩ put => Gives.ret ?_
    have put := (by simpa [alloc.collections.btree.map.entry.VacantEntry.insert] using put : n = i1 ∧ _ = insert)
    obtain ⟨rfl, rfl⟩ := put
    -- What is left to say of the two ways to a place.
    have finish : ∀ (new : List Ref), own.val = g.own.val ++ new → Interned (fun k r => tells r = some k) missing own.val →
        (∀ p ∈ g.missing, p ∈ (missing : List (Missing × Std.U32))) → (new = [] ∨ new = [r] ∧ place.val = g.own.val.length) →
        (∃ o, own.val[place.val]? = some o ∧ (tells r = none ∧ o = r ∨ ∃ k, tells r = some k ∧ (k, place) ∈ (missing : List (Missing × Std.U32)))) →
        Homes supplied tells {g with of := ⟨l ++ (r, n) :: right, true⟩, own := own, missing := missing} ∧ g.first = g.first ∧
          (∃ n', (r, n') ∈ l ++ (r, n) :: right) ∧ ∀ p ∈ g.of.entries, p ∈ l ++ (r, n) :: right := by
      intro new own_ shared grow which ⟨o, at_, owner⟩
      have le : place.val < own.val.length := (List.getElem?_eq_some_iff.mp at_).1
      have bound_ : own.val.length ≤ g.own.val.length+1 := by rw [own_]; rcases which with rfl | ⟨rfl, _⟩ <;> simp
      have n_ : n.val = g.first.val+place.val := plus (by omega) (by first | exact .inl sum | exact .inr sum)
      refine ⟨⟨ordered n, fun p hp => (mem_ n p).mpr (.inr (h.kept p hp)), shared, fun q m hq => ?_, fun p o hp => ?_⟩, rfl, ⟨n, by simp⟩,
        fun p hp => (mem_ n p).mpr (.inr hp)⟩
      · rcases (mem_ n _).mp hq with e | hq
        · cases e
          refine .inr ⟨place.val, o, at_, n_, ?_⟩
          rcases owner with a | ⟨k, a, b⟩
          · exact .inl a
          · exact .inr ⟨k, place, a, b, rfl⟩
        · rcases h.own q m hq with a | ⟨p, o, a, b, c⟩
          · exact .inl a
          · refine .inr ⟨p, o, by simp only [own_]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1]; exact a, b, ?_⟩
            rcases c with c | ⟨k, p', c, d, e⟩
            · exact .inl c
            · exact .inr ⟨k, p', c, grow _ d, e⟩
      · simp only [own_] at hp
        rcases Nat.lt_or_ge p g.own.val.length with lt | ge
        · rw [List.getElem?_append_left lt] at hp
          obtain ⟨m, a, b, c⟩ := h.used p o hp
          exact ⟨m, (mem_ n _).mpr (.inr a), b, c⟩
        · rw [List.getElem?_append_right ge] at hp
          rcases which with rfl | ⟨rfl, here⟩
          · simp at hp
          · have lt := (List.getElem?_eq_some_iff.mp hp).1
            have e : p = g.own.val.length := by simp at lt; omega
            subst e
            have : r = o := by simpa using hp
            subst this
            exact ⟨n, (mem_ n _).mpr (.inl rfl), fun m => fresh n (h.kept _ m), by rw [n_, here]⟩
    cases t : tells r with
    | none =>
      rw [t] at got_
      obtain ⟨v, push, got_⟩ := bound got_
      obtain ⟨c, cast, got_⟩ := bound got_
      obtain ⟨p1, sub, got_⟩ := bound got_
      have v_ := pushed _ push
      have := (by simpa using got_ : v = own ∧ g.missing = missing ∧ p1 = place)
      obtain ⟨rfl, rfl, rfl⟩ := this
      have len : (alloc.vec.Vec.len v).val = g.own.val.length+1 := by simp [v_]
      have c_ : c.val = g.own.val.length+1 := by rw [← ok_inj cast, cast32 (by rw [len]; omega), len]
      have p_ : p1.val = g.own.val.length := by
        have := minus (a := c) (by omega) (by first | exact .inl sub | exact .inr sub)
        omega
      refine finish [r] v_ ⟨h.shared.once, fun k i mem => ?_⟩ (fun _ hp => hp) (.inr ⟨rfl, p_⟩) ⟨r, by rw [p_, v_]; simp, .inl ⟨t, rfl⟩⟩
      obtain ⟨x, a, b⟩ := h.shared.there k i mem
      exact ⟨x, by rw [v_, List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1]; exact a, b⟩
    | some k =>
      rw [t] at got_
      obtain ⟨⟨p1, hm1, v1⟩, interned, got_⟩ := bound got_
      have := (by simpa using got_ : v1 = own ∧ hm1 = missing ∧ p1 = place)
      obtain ⟨rfl, rfl, rfl⟩ := this
      obtain ⟨shared, there, grown, more⟩ := intern_ok exact_ _ _ h.shared k r (fun x made => by cases ok_inj made; exact t) (by omega) _ interned
      simp only at shared there grown more
      obtain ⟨o, at_, _⟩ := shared.there k p1 there
      rcases grown with same | ⟨x, made, grown, here⟩
      · exact finish [] (by simp [same]) shared more (.inl rfl) ⟨o, at_, .inr ⟨k, t, there⟩⟩
      · cases ok_inj made
        exact finish [r] grown shared more (.inr ⟨rfl, here⟩) ⟨o, at_, .inr ⟨k, t, there⟩⟩

/-- **Two symbols have one global of the module's own only if they are the same missing thing,** and then they do. -/
theorem Homes.apart {supplied tells g} (h : Homes supplied tells g) {r q : Ref} {n m : Std.U32} (hr : (r, n) ∈ g.of.entries) (hq : (q, m) ∈ g.of.entries)
    (r_ : (r, n) ∉ supplied) (q_ : (q, m) ∉ supplied) : n = m ↔ r = q ∨ ∃ k, tells r = some k ∧ tells q = some k := by
  obtain ⟨p, o, a, b, c⟩ := (h.own r n hr).resolve_left r_
  obtain ⟨p', o', a', b', c'⟩ := (h.own q m hq).resolve_left q_
  constructor
  · intro e
    subst e
    have : p = p' := by omega
    subst this
    cases a.symm.trans a'
    rcases c with ⟨t, rfl⟩ | ⟨k, i, t, mem, at_⟩ <;> rcases c' with ⟨u, rfl⟩ | ⟨k', i', u, mem', at_'⟩
    · exact .inl rfl
    · obtain ⟨x, hx, kx⟩ := h.shared.there _ _ mem'
      rw [at_', a] at hx
      cases hx
      rw [t] at kx; cases kx
    · obtain ⟨x, hx, kx⟩ := h.shared.there _ _ mem
      rw [at_, a] at hx
      cases hx
      rw [u] at kx; cases kx
    · obtain ⟨x, hx, kx⟩ := h.shared.there _ _ mem
      obtain ⟨x', hx', kx'⟩ := h.shared.there _ _ mem'
      rw [at_, a] at hx
      rw [at_', a] at hx'
      cases hx; cases hx'
      exact .inr ⟨k, t, by rw [u, ← kx', kx]⟩
  · rintro (rfl | ⟨k, t, u⟩)
    · exact h.one hr hq
    · rcases c with ⟨t', _⟩ | ⟨k1, i, t1, mem, at_⟩
      · rw [t] at t'; cases t'
      rcases c' with ⟨u', _⟩ | ⟨k2, i', u1, mem', at_'⟩
      · rw [u] at u'; cases u'
      cases t.symm.trans t1
      cases u.symm.trans u1
      have := h.shared.one mem mem'
      subst this
      exact UScalar.eq_of_val_eq (by omega)

#print axioms Homes.new
#print axioms address_ok
#print axioms Homes.apart
end WasmOwnAddresses
