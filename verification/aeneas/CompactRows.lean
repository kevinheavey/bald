import LayoutPlacement
import Straight

/-! Compact placement tables. An offset word below the sentinel is
the offset itself. At the sentinel the file's side table supplies it. -/
open Aeneas Aeneas.Std Result bald_layout_placement
open alloc.vec

namespace CompactRows

/-- Only the offset word decides whether this slot needs a side-table lookup. -/
def Decodes (word : Std.U32) (extra : Option Std.U64) (offset : Std.U64) : Prop :=
  if word = core.num.U32.MAX then extra = some offset
  else core.convert.num.FromU64U32.from word = offset

/-- The logical placements of a file. Unused wide entries may be stale. -/
structure Holds (t : Placements) (rows : List Placement) : Prop where
  length : t.slots.val.length = rows.length
  size : t.wide.val.length = 0 ∨ t.wide.val.length = t.slots.val.length
  slot : ∀ (i : Nat) (c : Compact) (p : Placement), t.slots.val[i]? = some c → rows[i]? = some p →
    c.out_sec = p.out_sec ∧ Decodes c.low t.wide.val[i]? p.offset

private theorem reserve (w : WideOffsets) (n : Std.Usize) (size : w.val.length = 0 ∨ w.val.length = n.val) :
    ∃ v, (do let b ← Vec.is_empty w
             if b then Vec.resize core.clone.CloneU64 w n 0#u64 else ok w) = ok v ∧
        v.val.length = n.val ∧ ∀ (j : Nat) (x : Std.U64), w.val[j]? = some x → v.val[j]? = some x := by
  by_cases empty : w.val.length = 0
  · obtain ⟨v,run⟩ : ∃ v, Vec.resize core.clone.CloneU64 w n 0#u64 = ok v := by
      simp [Vec.resize,Vec.length,empty]
    refine ⟨v,by simp [Vec.is_empty,Vec.length,empty,run],?_,?_⟩
    · simp [Vec.resize,Vec.length,empty] at run
      subst v
      simp
    · intro j x h
      rw [List.getElem?_eq_none (by omega)] at h
      contradiction
  · exact ⟨w,by simp [Vec.is_empty,Vec.length,empty],size.resolve_left empty,fun _ _ h => h⟩

private theorem store (w : WideOffsets) (i n : Std.Usize) (offset : Std.U64) (inside : i.val < n.val)
    (size : w.val.length = 0 ∨ w.val.length = n.val) :
    ∃ w', w.store i n offset = ok w' ∧ w'.val.length = n.val ∧ w'.val[i.val]? = some offset ∧
      ∀ (j : Nat) (x : Std.U64), j ≠ i.val → w.val[j]? = some x → w'.val[j]? = some x := by
  obtain ⟨v,init,len,keep⟩ := reserve w n size
  have bound : i.val < v.val.length := by omega
  obtain ⟨⟨old,back⟩,at_,_,rfl⟩ := Straight.result (Vec.index_mut_usize_spec v i bound)
  refine ⟨Vec.set v i offset,?_,?_,?_,?_⟩
  · unfold WideOffsets.store
    simp only [Vec.is_empty,bind_ok] at init ⊢
    rw [init]
    simp only [Vec.index_mut_slice_index,at_,bind_ok]
    rfl
  · simpa [Vec.set] using len
  · simp [Vec.set,List.getElem?_set_self bound]
  · intro j x ne had
    simpa [Vec.set,List.getElem?_set_ne (Ne.symm ne)] using keep j x had

theorem pack (w : WideOffsets) (i n : Std.Usize) (offset : Std.U64) (inside : i.val < n.val)
    (size : w.val.length = 0 ∨ w.val.length = n.val) :
    ∃ word w', w.pack i n offset = ok (word,w') ∧
      (w'.val.length = 0 ∨ w'.val.length = n.val) ∧ Decodes word w'.val[i.val]? offset ∧
      ∀ (j : Nat) (x : Std.U64), j ≠ i.val → w.val[j]? = some x → w'.val[j]? = some x := by
  unfold WideOffsets.pack
  simp only [lift,bind_ok]
  split
  next small =>
    refine ⟨_,_,rfl,size,?_,fun _ _ _ h => h⟩
    have low : (UScalar.cast .U32 offset : Std.U32).val = offset.val := by
      have b : offset.val < 4294967295 := small
      simp
      omega
    have ne : UScalar.cast .U32 offset ≠ core.num.U32.MAX := by
      intro eq
      rw [eq] at low
      have b : offset.val < 4294967295 := small
      have top : core.num.U32.MAX.val = 4294967295 := rfl
      omega
    simp only [Decodes,ne,ite_false]
    apply UScalar.eq_of_val_eq
    change (UScalar.cast .U64 (UScalar.cast .U32 offset) : Std.U64).val = offset.val
    rw [UScalar.cast_val_eq,low]
    have b : offset.val < 4294967295 := small
    exact Nat.mod_eq_of_lt (by change offset.val < 18446744073709551616; omega)
  next =>
    obtain ⟨v,run,len,hit,others⟩ := store w i n offset inside size
    refine ⟨core.num.U32.MAX,v,?_,Or.inr len,?_,others⟩
    · simp [run]
    · simpa [Decodes] using hit

#print axioms pack

variable {t : Placements} {rows : List Placement}

private theorem read_cell (h : Holds t rows) (i : Std.Usize) {c : Compact} {p : Placement}
    (stored : t.slots.val[i.val]? = some c) (found : rows[i.val]? = some p) :
    c.out_sec = p.out_sec ∧ t.unpack i c = ok p := by
  obtain ⟨target,offset⟩ := h.slot _ _ _ stored found
  refine ⟨target,?_⟩
  unfold Placements.unpack WideOffsets.unpack
  unfold Decodes at offset
  split at offset
  next wide =>
    obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp offset
    have read : Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) t.wide i = ok p.offset := by
      obtain ⟨_,run,rfl⟩ := Straight.result (Vec.index_usize_spec t.wide i inside)
      rw [← same]
      exact run
    simp [wide,read,target]
  next small => simp [small,offset,target]

theorem read (h : Holds t rows) (i : Std.Usize) {p : Placement} (found : rows[i.val]? = some p) :
    t.at i = ok p ∧ t.target i = ok p.out_sec := by
  have inside : i.val < t.slots.val.length := by
    rw [h.length]
    exact (List.getElem?_eq_some_iff.mp found).choose
  obtain ⟨c,run,rfl⟩ := Straight.result (Slice.index_usize_spec t.slots i inside)
  obtain ⟨target,cell⟩ := read_cell h i (List.getElem?_eq_getElem inside) found
  simp [Placements.at,Placements.target,run,cell,target]

theorem get (h : Holds t rows) (i : Std.Usize) : t.get i = ok rows[i.val]? := by
  have one : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Compact) t.slots i =
      ok t.slots.val[i.val]? := by
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq]
  unfold Placements.get
  rw [one]
  by_cases inside : i.val < t.slots.val.length
  · have inRows := h.length ▸ inside
    have found := List.getElem?_eq_getElem (l := rows) inRows
    have stored := List.getElem?_eq_getElem (l := t.slots.val) inside
    rw [found,stored]
    have cell := (read_cell h i stored found).2
    simp [core.option.Option.map,
      Placements.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1CompactPlacement.call_once,cell]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt inside),List.getElem?_eq_none (by rw [← h.length]; omega)]
    simp [core.option.Option.map]

#print axioms read
#print axioms get

private theorem changed (h : Holds t rows) (i : Std.Usize) (p : Placement)
    (inside : i.val < rows.length) :
    ∃ word w, t.wide.pack i (Slice.len t.slots) p.offset = ok (word,w) ∧
      Holds ⟨t.slots.set i ⟨p.out_sec,word⟩,w⟩ (rows.set i.val p) := by
  have within : i.val < (Slice.len t.slots).val := by simpa [h.length] using inside
  obtain ⟨word,w,run,size,hit,others⟩ :=
    pack t.wide i (Slice.len t.slots) p.offset within (by simpa using h.size)
  refine ⟨word,w,run,by simp [h.length],by simpa using size,?_⟩
  intro j c q here there
  simp only [Slice.set_val_eq] at here
  by_cases same : i.val = j
  · subst j
    rw [List.getElem?_set_self (by rwa [h.length])] at here
    rw [List.getElem?_set_self inside] at there
    cases here
    cases there
    exact ⟨rfl,hit⟩
  · rw [List.getElem?_set_ne same] at here there
    obtain ⟨target,offset⟩ := h.slot j c q here there
    refine ⟨target,?_⟩
    unfold Decodes at offset ⊢
    split at offset
    next wide => simpa [wide] using others j q.offset (Ne.symm same) offset
    next small => simpa [small] using offset

/-- Setting just the offset leaves every target available for a concurrent scan. -/
theorem set_offset (h : Holds t rows) (i : Std.Usize) (offset : Std.U64)
    {p : Placement} (found : rows[i.val]? = some p) :
    ∃ t', t.set_offset i offset = ok t' ∧ Holds t' (rows.set i.val {p with offset}) := by
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp found
  have bound : i.val < t.slots.val.length := by rwa [h.length]
  obtain ⟨word,w,run,held⟩ := changed h i {p with offset} inside
  obtain ⟨⟨c,back⟩,at_,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec t.slots i bound)
  have target := (h.slot _ _ _ (List.getElem?_eq_getElem bound) found).1
  refine ⟨_,?_,held⟩
  simp [Placements.set_offset,run,at_,target]

/-- Replacing a whole placement changes only that logical row. -/
theorem set (h : Holds t rows) (i : Std.Usize) (p : Placement) (inside : i.val < rows.length) :
    ∃ t', t.set i p = ok t' ∧ Holds t' (rows.set i.val p) := by
  have bound : i.val < t.slots.val.length := by rwa [h.length]
  obtain ⟨word,w,run,held⟩ := changed h i p inside
  obtain ⟨⟨c,back⟩,at_,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec t.slots i bound)
  let c : Compact := {t.slots.val[i.val] with out_sec := p.out_sec}
  let s := t.slots.set i c
  have bound' : i.val < s.val.length := by simpa [s] using bound
  obtain ⟨⟨_,_⟩,then_,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec s i bound')
  have here : s.val[i.val] = c := by simp [s]
  have len : Slice.len s = Slice.len t.slots := UScalar.eq_of_val_eq (by simp [s])
  refine ⟨_,?_,held⟩
  unfold Placements.set
  simp only [at_,bind_ok]
  change Placements.set_offset ⟨s,t.wide⟩ i p.offset = _
  simp [Placements.set_offset,then_,here,len,run]
  apply Slice.ext
  simp [s,c]

#print axioms set_offset
#print axioms set
end CompactRows
