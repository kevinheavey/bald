import WasmReachEdges
import Straight

/-! Marking a position marks that one and no other, in each of the three forms that `Reachable` has. A position that was marked by
accident would do harm: nobody would queue what it references. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

abbrev Table := bald_ragged_table.RaggedTable Bool
abbrev Reachable := bald_wasm_values.reachable.Reachable

/-- The place of a column of a row in the entries of a table. -/
def Table.at? (t : Table) (r c : Nat) : Option Nat :=
  match t.starts.val[r]?, t.starts.val[r+1]? with
  | some i, some j => if i.val+c < j.val then some (i.val+c) else none
  | _, _ => none

/-- Each row starts where the one before it ends. -/
def Table.Good (t : Table) : Prop := t.starts.val.Pairwise (fun a b => a.val ≤ b.val)

/-- The place of a column of a row in a bitmap. -/
def bit? (rows : List Ref) (r c : Nat) : Option Nat :=
  match rows[r]? with
  | some (base, len) => if c < len.val then some (base.val*64+c) else none
  | none => none

/-- No two rows of a bitmap share a word. -/
def Rows.Good (rows : List Ref) : Prop := rows.Pairwise fun a b => a.1.val*64+a.2.val ≤ b.1.val*64

/-- Each row has all of its words. -/
def Rows.Fits (rows : List Ref) (words : Nat) : Prop := ∀ a ∈ rows, a.1.val*64+a.2.val ≤ words*64

/-- What is marked. -/
def held : Reachable → Ref → Prop
  | .Ordered s, q => ∃ n, Table.at? s.marks q.1.val q.2.val = some n ∧ s.marks.entries.val[n]? = some true
  | .Dense t _, q => ∃ n, Table.at? t q.1.val q.2.val = some n ∧ t.entries.val[n]? = some true
  | .Bits rows words _, q => ∃ n w, bit? rows.val q.1.val q.2.val = some n ∧ words.val[n/64]? = some w ∧ w.bv.getLsbD (n%64) = true

/-- The rows lie one after another. -/
def Good : Reachable → Prop
  | .Ordered s => Table.Good s.marks
  | .Dense t _ => Table.Good t
  | .Bits rows words _ => Rows.Good rows.val ∧ Rows.Fits rows.val words.val.length

theorem index_ok {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i e
    rw [← ok_inj h]
    simpa using e

theorem vec_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x :=
  index_ok (s := v.slice) h

theorem vec_set {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut at h
  obtain ⟨⟨x', back'⟩, h1, h2⟩ := bound h
  change Slice.index_mut_usize v.slice i = _ at h1
  unfold Slice.index_mut_usize at h1
  obtain ⟨y, h3, h4⟩ := bound h1
  cases ok_inj h4
  cases ok_inj h2
  exact ⟨index_ok h3, fun z => Slice.set_val_eq _ _ _⟩

theorem Table.at_inj {t : Table} (good : t.Good) {r s c d n : Nat} (h : Table.at? t r c = some n) (h' : Table.at? t s d = some n) :
    r = s ∧ c = d := by
  unfold at? at h h'
  have order : ∀ {a b : Nat} {x y : Std.Usize}, a ≤ b → t.starts.val[a]? = some x → t.starts.val[b]? = some y → x.val ≤ y.val := by
    intro a b x y le hx hy
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact Nat.le_refl _
    · exact List.pairwise_iff_getElem.mp good a b h1 h2 lt
  split at h <;> try cases h
  rename_i i j hi hj
  split at h
  swap
  · cases h
  split at h' <;> try cases h'
  rename_i i' j' hi' hj'
  split at h'
  swap
  · cases h'
  simp only [Option.some.injEq] at h h'
  have : r = s := by
    rcases Nat.lt_trichotomy r s with lt | eq | lt
    · have := order lt hj hi'; omega
    · exact eq
    · have := order lt hj' hi; omega
  subst this
  rw [hi] at hi'
  cases hi'
  exact ⟨rfl, by omega⟩

theorem bit_inj {rows : List Ref} (good : Rows.Good rows) {r s c d n : Nat} (h : bit? rows r c = some n) (h' : bit? rows s d = some n) :
    r = s ∧ c = d := by
  unfold bit? at h h'
  split at h <;> try cases h
  rename_i b l hr
  split at h
  swap
  · cases h
  split at h' <;> try cases h'
  rename_i b' l' hs
  split at h'
  swap
  · cases h'
  simp only [Option.some.injEq] at h h'
  have order : ∀ {a a' : Nat} {x y : Ref}, a < a' → rows[a]? = some x → rows[a']? = some y → x.1.val*64+x.2.val ≤ y.1.val*64 := by
    intro a b x y lt hx hy
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    exact List.pairwise_iff_getElem.mp good a b h1 h2 lt
  have : r = s := by
    rcases Nat.lt_trichotomy r s with lt | eq | lt
    · have := order lt hr hs; dsimp only at this; omega
    · exact eq
    · have := order lt hs hr; dsimp only at this; omega
  subst this
  rw [hr] at hs
  cases hs
  exact ⟨rfl, by omega⟩

theorem range_ok {α : Type} {v : alloc.vec.Vec α} {a b : Std.Usize} {s back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) v ⟨a, b⟩ = ok (s, back)) :
    a.val ≤ b.val ∧ b.val ≤ v.val.length ∧ s.val = v.val.slice a.val b.val ∧ ∀ t, (back t).val = v.val.setSlice! a.val t.val := by
  have inside : a.val ≤ b.val ∧ b.val ≤ v.val.length := by
    by_contra out
    unfold alloc.vec.Vec.index_mut at h
    obtain ⟨x, h, _⟩ := bound h
    change core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨a, b⟩ v.slice = _ at h
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at h
    split at h
    next x => simp only [UScalar.le_equiv] at x; exact out ⟨x.1, x.2⟩
    · simp at h
  obtain ⟨⟨s', back'⟩, run, one, _, two⟩ := Straight.result (alloc.vec.Vec.index_mut_Range_spec v ⟨a, b⟩ inside.1 inside.2)
  rw [h] at run
  cases ok_inj run
  refine ⟨inside.1, inside.2, one, fun t => ?_⟩
  rw [two]
  exact Slice.setSlice!_val _ _ _

/-- What `mark` does to the entries. -/
theorem table_mark {t t' : Table} {r c : Std.Usize} {b} (run : bald_ragged_table.RaggedTableBool.mark t r c = ok (b, t')) :
    ∃ n, Table.at? t r.val c.val = some n ∧ n < t.entries.val.length ∧ t'.starts = t.starts ∧ t'.entries.val = t.entries.val.set n true ∧
      (b = false → t.entries.val[n]? = some true) := by
  unfold bald_ragged_table.RaggedTableBool.mark at run
  obtain ⟨⟨s, back⟩, h1, run⟩ := bound run
  obtain ⟨⟨x, back1⟩, h2, run⟩ := bound run
  unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut bald_ragged_table.RaggedTable.row_mut at h1
  obtain ⟨i, hi, h1⟩ := bound h1
  obtain ⟨r1, hr, h1⟩ := bound h1
  obtain ⟨j, hj, h1⟩ := bound h1
  obtain ⟨⟨s', back2⟩, hs, h1⟩ := bound h1
  have hi := index_ok hi
  have hj := index_ok hj
  have small : r.val+1 ≤ Std.Usize.max := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    have := t.starts.property
    omega
  have next : r1.val = r.val+1 := by
    obtain ⟨z, one, two, val⟩ := Straight.plusSize r 1#usize (by simpa using small)
    have : r1 = z := by
      first
      | exact ok_inj (hr.symm.trans one)
      | (rw [← ok_inj hr]; exact two)
    rw [this, val]; rfl
  rw [next] at hj
  obtain ⟨le, inside, cut, put⟩ := range_ok hs
  cases ok_inj h1
  unfold Slice.index_mut_usize at h2
  obtain ⟨y, h3, h4⟩ := bound h2
  cases ok_inj h4
  have h3 := index_ok h3
  have long : c.val < j.val-i.val := by
    have := (List.getElem?_eq_some_iff.mp h3).1
    rw [cut] at this
    simp only [List.slice, List.length_take, List.length_drop] at this
    omega
  refine ⟨i.val+c.val, ?_, by omega, ?_, ?_, ?_⟩
  · unfold Table.at?
    rw [hi, hj]
    exact ite_eq_left (by omega)
  · simp only [core.mem.replace] at run
    cases ok_inj run; rfl
  · simp only [core.mem.replace] at run
    cases ok_inj run
    change (back2 (Slice.set s c true)).val = _
    rw [put, Slice.set_val_eq, cut]
    have near : i.val+c.val < t.entries.val.length := by omega
    have size : ((List.take (j.val-i.val) (List.drop i.val t.entries.val)).set c.val true).length = j.val-i.val := by
      rw [List.length_set, List.length_take, List.length_drop]; omega
    unfold List.slice
    simp only [List.setSlice!, size, show min (j.val-i.val) (t.entries.val.length-i.val) = j.val-i.val by omega]
    rw [List.take_of_length_le (Nat.le_of_eq size)]
    apply List.ext_getElem?
    intro n
    rcases Nat.lt_or_ge n i.val with front | n_
    · rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take, ite_eq_left front,
        List.getElem?_set, ite_eq_right (by omega)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le n_
    have lead : (List.take i.val t.entries.val).length = i.val := by rw [List.length_take]; omega
    rw [List.append_assoc, List.getElem?_append_right (by omega), lead, Nat.add_sub_cancel_left]
    rcases Nat.lt_or_ge m (j.val-i.val) with mid | back
    · rw [List.getElem?_append_left (by omega), List.getElem?_set, List.getElem?_set, List.getElem?_take, ite_eq_left mid, List.getElem?_drop,
        List.length_take, List.length_drop]
      by_cases same : c.val = m
      · subst same
        rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right same, ite_eq_right (by omega)]
    · rw [List.getElem?_append_right (by omega), size, List.getElem?_drop, List.getElem?_set, ite_eq_right (by omega)]
      congr 1; omega
  · intro old
    simp only [core.mem.replace] at run
    cases ok_inj run
    have : x = true := by simpa using old
    rw [cut, this] at h3
    simp only [List.slice, List.getElem?_take, List.getElem?_drop] at h3
    rwa [ite_eq_left long] at h3

/-- Marking in a table marks one position. -/
theorem table_exact {t t' : Table} {p : Ref} {b} (good : t.Good) (run : bald_ragged_table.RaggedTableBool.mark t p.1 p.2 = ok (b, t')) :
    t'.Good ∧ (∀ q : Ref, (∃ n, Table.at? t' q.1.val q.2.val = some n ∧ t'.entries.val[n]? = some true) ↔
      (q = p ∨ ∃ n, Table.at? t q.1.val q.2.val = some n ∧ t.entries.val[n]? = some true)) ∧
      (b = false → ∃ n, Table.at? t p.1.val p.2.val = some n ∧ t.entries.val[n]? = some true) := by
  obtain ⟨n, place, inside, starts, entries, old⟩ := table_mark run
  have same : ∀ r c, Table.at? t' r c = Table.at? t r c := fun r c => by unfold Table.at?; rw [starts]
  refine ⟨by unfold Table.Good; rw [starts]; exact good, fun q => ?_, fun e => ⟨n, place, old e⟩⟩
  rw [entries]
  constructor
  · rintro ⟨m, hm, set⟩
    rw [same] at hm
    rw [List.getElem?_set] at set
    split at set
    next e =>
      subst e
      obtain ⟨one, two⟩ := Table.at_inj good hm place
      exact .inl (Prod.ext (UScalar.eq_of_val_eq one) (UScalar.eq_of_val_eq two))
    next => exact .inr ⟨m, hm, set⟩
  · rintro (rfl | ⟨m, hm, set⟩)
    · exact ⟨n, by rw [same]; exact place, by rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left inside]⟩
    · refine ⟨m, by rw [same]; exact hm, ?_⟩
      rw [List.getElem?_set]
      split <;> simp_all

theorem already {w : BitVec 64} {k : Nat} (set : w &&& 1#64 <<< k ≠ 0#64) : w ||| 1#64 <<< k = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases e : i = k
  · subst e
    have on : w.getLsbD i = true := by
      by_contra off
      apply set
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      by_cases e : j = i
      · subst e; simp [off]
      · simp [Nat.lt_iff_le_and_ne]; omega
    simp [on]
  · simp [Nat.lt_iff_le_and_ne]; omega

theorem marked_bit {w : BitVec 64} {j k : Nat} (small : j < 64) : (w ||| 1#64 <<< k).getLsbD j = true ↔ w.getLsbD j = true ∨ j = k := by
  rcases Nat.lt_trichotomy j k with e | e | e
  · simp [small, e]; omega
  · subst e; simp [small]
  · have one : j-k ≠ 0 := by omega
    have two : j ≠ k := by omega
    simp [small, Nat.not_lt.mpr (Nat.le_of_lt e), one, two]

/-- What `insert` does to the words of a bitmap. -/
theorem word_mark {rows : alloc.vec.Vec Ref} {words : alloc.vec.Vec Std.U64} {count : Std.Usize} {p : Ref} {b} {s' : Reachable}
    (fits : Rows.Fits rows.val words.val.length)
    (run : bald_wasm_values.reachable.Reachable.insert (.Bits rows words count) p = ok (b, s')) :
    ∃ n w words' count', bit? rows.val p.1.val p.2.val = some n ∧ words.val[n/64]? = some w ∧ s' = .Bits rows words' count' ∧
      words'.val = words.val.set (n/64) ⟨w.bv ||| 1#64 <<< (n%64)⟩ ∧ (b = false → w.bv.getLsbD (n%64) = true) := by
  obtain ⟨r, c⟩ := p
  unfold bald_wasm_values.reachable.Reachable.insert at run
  simp only [uncurry] at run
  obtain ⟨⟨base, len⟩, hr, run⟩ := bound run
  have hr := vec_ok hr
  obtain ⟨_, short, run⟩ := bound run
  have short : c.val < len.val := by
    unfold massert at short
    split at short
    · assumption
    · simp at short
  obtain ⟨i2, h2, run⟩ := bound run
  obtain ⟨_, div, val2⟩ := Straight.result (Std.Usize.div_spec c (y := 64#usize) (by simp))
  cases ok_inj (h2.symm.trans div)
  have val2 : i2.val = c.val/64 := by simpa using val2
  obtain ⟨i3, h3, run⟩ := bound run
  have room := fits _ (List.mem_of_getElem? hr)
  dsimp only at room
  have most := words.property
  have val3 : i3.val = base.val+c.val/64 := by
    obtain ⟨z, one, two, val⟩ := Straight.plusSize base i2 (by rw [val2]; omega)
    have : i3 = z := by
      first
      | exact ok_inj (h3.symm.trans one)
      | (rw [← ok_inj h3]; exact two)
    rw [this, val, val2]
  obtain ⟨⟨w, back⟩, h4, run⟩ := bound run
  obtain ⟨hw, put⟩ := vec_set h4
  obtain ⟨i4, h5, run⟩ := bound run
  obtain ⟨_, rem, val4⟩ := Straight.result (Std.Usize.rem_spec c (y := 64#usize) (by simp))
  cases ok_inj (h5.symm.trans rem)
  have val4 : i4.val = c.val%64 := by simpa using val4
  obtain ⟨bit, h6, run⟩ := bound run
  have small : c.val%64 < 64 := Nat.mod_lt _ (by decide)
  have bit_ : bit.bv = 1#64 <<< (c.val%64) := by
    first
    | (have h6 : UScalar.shiftLeft 1#u64 i4.val = _ := h6
       simp only [UScalar.shiftLeft, val4, UScalarTy.numBits, small, ite_true] at h6
       rw [← ok_inj h6]; rfl)
    | (have same : (UScalar.cast .U32 i4 : Std.U32).val = c.val%64 := by
         rw [UScalar.cast_val_eq, val4]
         exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
       have h6 := ok_inj h6
       rw [Straight.shlU64By _ _ (by rw [same]; exact small), same] at h6
       rw [← h6]; rfl)
  have place : bit? rows.val r.val c.val = some (base.val*64+c.val) := by
    unfold bit?; rw [hr]; exact ite_eq_left short
  have at_ : (base.val*64+c.val)/64 = i3.val := by rw [val3]; omega
  have low : (base.val*64+c.val)%64 = c.val%64 := by omega
  obtain ⟨i5, h7, run⟩ := bound run
  have h7 : i5.bv = (w.bv &&& (1#64 <<< (c.val%64)) : BitVec 64) := by rw [← bit_, ← ok_inj h7]; rfl
  refine ⟨base.val*64+c.val, w, ?_⟩
  rw [place, at_, low]
  split at run
  next on =>
    cases ok_inj run
    have set : w.bv &&& (1#64 <<< (c.val%64)) ≠ (0#64 : BitVec 64) := by
      intro none
      have : i5 = 0#u64 := (UScalar.eq_equiv_bv_eq _ _).mpr (by rw [h7]; exact none)
      simp [this] at on
    refine ⟨_, _, rfl, hw, rfl, ?_, fun _ => ?_⟩
    · rw [put]
      congr 1
      exact (UScalar.eq_equiv_bv_eq _ _).mpr (already set).symm
    · rw [← already set]
      exact (marked_bit small).mpr (.inr rfl)
  next =>
    obtain ⟨w1, h8, run⟩ := bound run
    obtain ⟨count', _, run⟩ := bound run
    cases ok_inj run
    refine ⟨_, _, rfl, hw, rfl, ?_, nofun⟩
    rw [put]
    congr 1
    refine (UScalar.eq_equiv_bv_eq _ _).mpr ?_
    rw [← ok_inj h8, ← bit_]; rfl

/-- **`insert` marks the position it is given and no other,** and says whether that is new. -/
theorem insert_exact {s s' : Reachable} {p : Ref} {b} (good : Good s)
    (run : bald_wasm_values.reachable.Reachable.insert s p = ok (b, s')) : Good s' ∧ (∀ q, held s' q ↔ q = p ∨ held s q) ∧ (b = false → held s p) := by
  cases s with
  | Ordered set =>
    unfold bald_wasm_values.reachable.Reachable.insert at run
    obtain ⟨⟨b1, set1⟩, h1, run⟩ := bound run
    cases ok_inj run
    unfold bald_ragged_table.RaggedSet.insert at h1
    obtain ⟨⟨b2, t⟩, h2, h1⟩ := bound h1
    have := table_exact good h2
    simp only [uncurry] at h1
    split at h1
    · obtain ⟨v, _, h1⟩ := bound h1
      cases ok_inj h1; exact ⟨this.1, this.2.1, fun e => by cases e⟩
    next old => cases ok_inj h1; exact ⟨this.1, this.2.1, fun _ => this.2.2 (by simpa using old)⟩
  | Dense t n =>
    unfold bald_wasm_values.reachable.Reachable.insert at run
    obtain ⟨⟨b2, t'⟩, h2, run⟩ := bound run
    have := table_exact good h2
    simp only [uncurry] at run
    split at run
    · obtain ⟨v, _, run⟩ := bound run
      cases ok_inj run; exact ⟨this.1, this.2.1, fun e => by cases e⟩
    next old => cases ok_inj run; exact ⟨this.1, this.2.1, fun _ => this.2.2 (by simpa using old)⟩
  | Bits rows words count =>
    obtain ⟨n, w, words', count', place, hw, rfl, new, old⟩ := word_mark good.2 run
    refine ⟨⟨good.1, by rw [new, List.length_set]; exact good.2⟩, fun q => ?_, fun e => ⟨n, w, place, hw, old e⟩⟩
    have inside := (List.getElem?_eq_some_iff.mp hw).1
    unfold held
    dsimp only
    rw [new]
    constructor
    · rintro ⟨m, w', hm, hw', on⟩
      rw [List.getElem?_set] at hw'
      split at hw'
      next e =>
        cases hw'
        rw [marked_bit (Nat.mod_lt _ (by decide))] at on
        rcases on with on | on
        · exact .inr ⟨m, w, hm, by rw [← e]; exact hw, on⟩
        · have : m = n := by omega
          subst this
          obtain ⟨one, two⟩ := bit_inj good.1 hm place
          exact .inl (Prod.ext (UScalar.eq_of_val_eq one) (UScalar.eq_of_val_eq two))
      next => exact .inr ⟨m, w', hm, hw', on⟩
    · rintro (rfl | ⟨m, w', hm, hw', on⟩)
      · refine ⟨n, _, place, by rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left inside], ?_⟩
        rw [marked_bit (Nat.mod_lt _ (by decide))]
        exact .inr rfl
      · by_cases e : n/64 = m/64
        · rw [← e, hw] at hw'
          cases hw'
          refine ⟨m, _, hm, by rw [List.getElem?_set, ite_eq_left e, ite_eq_left inside], ?_⟩
          rw [marked_bit (Nat.mod_lt _ (by decide))]
          exact .inl on
        · exact ⟨m, w', hm, by rw [List.getElem?_set, ite_eq_right e]; exact hw', on⟩

abbrev Marked := alloc.collections.btree.set.BTreeSet Ref alloc.alloc.Global

/-- What a set of positions holds. -/
def Marked.has (s : Marked) (q : Ref) : Prop := ∃ e ∈ s.entries, e.1 = q

abbrev order : core.cmp.Ord Ref := Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize

theorem order_eq {a b : Ref} (h : order.cmp a b = ok .eq) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  change core.tuple.OrdPair.cmp core.cmp.OrdUsize core.cmp.OrdUsize (a1, a2) (b1, b2) = _ at h
  unfold core.tuple.OrdPair.cmp at h
  have same : ∀ {x y : Std.Usize}, core.cmp.OrdUsize.cmp x y = ok .eq → x = y := by
    intro x y e
    simp [core.cmp.OrdUsize] at e
    exact UScalar.eq_of_val_eq (by simpa using e)
  obtain ⟨o, h1, h⟩ := bound h
  cases o with
  | eq => exact Prod.ext (same h1) (same h)
  | lt | gt => cases ok_inj h

theorem split_parts {q : Ref} : ∀ {xs l r : List (Ref × Unit)} {h},
    alloc.collections.btree.map.split (core.borrow.Borrow.Blanket Ref) order q xs = ok (l, h, r) →
      xs = l ++ h.toList ++ r ∧ ∀ e ∈ h, e.1 = q
  | [], l, r, h, run => by
    cases ok_inj run; simp
  | e::xs, l, r, h, run => by
    unfold alloc.collections.btree.map.split at run
    obtain ⟨k, hk, run⟩ := bound run
    cases ok_inj hk
    obtain ⟨o, ho, run⟩ := bound run
    cases o with
    | lt =>
      obtain ⟨⟨l', h', r'⟩, rest, run⟩ := bound run
      cases ok_inj run
      obtain ⟨one, two⟩ := split_parts rest
      exact ⟨by rw [one]; simp, two⟩
    | eq =>
      cases ok_inj run
      exact ⟨by simp, by simpa using order_eq ho⟩
    | gt => cases ok_inj run; simp

/-- The same for the sets of globals and tags. -/
theorem set_exact {s s' : Marked} {p : Ref} {b}
    (run : alloc.collections.btree.set.BTreeSet.insert core.alloc.AllocatorCloneGlobal order s p = ok (b, s')) :
    ∀ q, s'.has q ↔ q = p ∨ s.has q := by
  unfold alloc.collections.btree.set.BTreeSet.insert at run
  obtain ⟨⟨old, m⟩, h1, run⟩ := bound run
  cases ok_inj run
  unfold alloc.collections.btree.map.BTreeMap.insert at h1
  obtain ⟨⟨l, h, r⟩, h2, h1⟩ := bound h1
  obtain ⟨join, equal⟩ := split_parts h2
  simp only [uncurry] at h1
  split at h1
  swap
  · simp at h1
  cases ok_inj h1
  have stored : (h.map Prod.fst).getD p = p := by
    cases h with
    | none => rfl
    | some e => exact equal e rfl
  intro q
  unfold Marked.has
  rw [join, stored]
  constructor
  · rintro ⟨e, mem, rfl⟩
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | mem
    · exact .inr ⟨e, by simp [mem], rfl⟩
    · exact .inl rfl
    · exact .inr ⟨e, by simp [mem], rfl⟩
  · rintro (rfl | ⟨e, mem, rfl⟩)
    · exact ⟨(_, ()), by simp, rfl⟩
    · simp only [List.mem_append, Option.mem_toList] at mem
      rcases mem with (mem | mem) | mem
      · exact ⟨e, by simp [mem], rfl⟩
      · exact ⟨(p, ()), by simp, (equal e mem).symm⟩
      · exact ⟨e, by simp [mem], rfl⟩

#print axioms insert_exact
#print axioms set_exact
end WasmReach
