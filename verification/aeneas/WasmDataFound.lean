import WasmDataStage
import WasmSegmentGather
import WasmLinkBald

/-! `Found`, which stage `Data` asks for, from the numbers that layout gives out (`Assigned`) and the lists that `join` gets and makes. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning
namespace WasmDataPlaced
open WasmSegment (Key Pooled)
variable {τ : Type} [bald_wasm_image_data.Foreign τ] [bald_wasm_image_data.Calls τ]

/-- **What layout's record `a` says about what `join` gets.** `pools` are the pools of strings, which have addresses by now. -/
structure Holding (input : bald_wasm_image_data.Input) (a : Assigned) (x : Selected) (l : Link)
    (pools : List bald_wasm_image_data.bald_wasm_strings.strings.Pool) : Prop where
  /-- The table of addresses is that of layout. -/
  address : ∀ (k : Key) row v, bald_wasm_image_data.bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index input.patcher.data_addrs k.1 = ok row →
    row.val[k.2.val]? = some (some v) → a.data (k.1.val, k.2.val) = some v.val
  /-- Only the segments of the list have addresses. -/
  listed : ∀ r n, a.data r = some n → ∃ k ∈ input.data.val, (k.1.val, k.2.val) = r
  /-- Only strings go to a pool, and they have no fields. -/
  strings : ∀ f s info body fixups, l.segment? f s = some (info, body, fixups) →
    if Segment.strings info then fixups = [] else ∀ k ∈ input.data.val, (k.1.val, k.2.val) = (x.object f, s) → ¬ Pooled input k true
  /-- A string is as far from the start of its segment as in the file, or where the pool has it. -/
  string : ∀ f s p n info body fixups, l.segment? f s = some (info, body, fixups) → Segment.strings info = true → a.string (x.object f) s p = some n →
    ∃ k ∈ input.data.val, (k.1.val, k.2.val) = (x.object f, s) ∧ p ≤ body.size ∧
      (Pooled input k false → ∃ m, a.data (x.object f, s) = some m ∧ n = m+p) ∧
      (Pooled input k true → ∃ pool ∈ pools, ∃ base : Std.U64, ∃ q, pool.base = some base ∧ n = base.val+q ∧ Holds pool q body p (pieceSize true body p))

private theorem key_eq {k q : Key} (h : (k.1.val, k.2.val) = (q.1.val, q.2.val)) : k = q := by
  injection h with a b
  exact Prod.ext (UScalar.eq_of_val_eq a) (UScalar.eq_of_val_eq b)

/-- **`join` finds each piece of data where the numbers say.** `own` are the segments that it places by themselves, as `join_ok` gives them. `start` says that
a segment of which any string has a number has one itself. -/
theorem found_ok {input : bald_wasm_image_data.Input} {a : Assigned} {x : Selected} {l : Link} {im : Image} {own : List Key}
    {pools : List bald_wasm_image_data.bald_wasm_strings.strings.Pool} (h : Holding input a x l pools) (fits : a.Fits x l im)
    (start : ∀ f s p, (im.at (.data f s p)).isSome = true → (im.at (.data f s 0)).isSome = true)
    (every : ∀ k ∈ input.data.val, ∃ b, Pooled input k b ∧ (b = false → k ∈ own)) (alone : ∀ k ∈ own, Pooled input k false) :
    Found input x.object l im own pools := by
  -- A number of data, as the record has it.
  have number : ∀ {f s p n}, im.at (.data f s p) = some n → ∃ info body fixups, l.segment? f s = some (info, body, fixups) ∧
      (if Segment.strings info then a.string (x.object f) s p else if p = 0 then a.data (x.object f, s) else none) = some n := by
    intro f s p n at_
    rw [fits.number] at at_
    obtain ⟨⟨info, body, fixups⟩, seg, at_⟩ := Option.bind_eq_some_iff.mp at_
    exact ⟨info, body, fixups, seg, at_⟩
  constructor
  · intro f s n k at_ mem one two row run v cell
    subst two
    have there := h.address k row v run cell
    obtain ⟨info, body, fixups, seg, at_⟩ := number at_
    by_cases strings : Segment.strings info = true
    · rw [ite_eq_left strings] at at_
      obtain ⟨q, _, same, _, plain, _⟩ := h.string _ _ _ _ _ _ _ seg strings at_
      obtain rfl : q = k := key_eq (by rw [same, one])
      obtain ⟨m, is_, rfl⟩ := plain (alone _ mem)
      rw [← one, there] at is_
      exact Option.some.inj is_
    · rw [ite_eq_right strings, ite_eq_left rfl, ← one, there] at at_
      exact Option.some.inj at_
  · intro f s n info body fixups at_ seg no
    obtain ⟨_, _, _, seg', at_⟩ := number at_
    cases seg.symm.trans seg'
    simp only [no, Bool.false_eq_true, ite_false, ite_true] at at_
    obtain ⟨k, mem, same⟩ := h.listed _ _ at_
    obtain ⟨b, pooled, here⟩ := every k mem
    have free := h.strings _ _ _ _ _ seg
    simp only [no, Bool.false_eq_true, ite_false] at free
    cases b with
    | true => exact absurd pooled (free k mem same)
    | false => injection same with one two; exact ⟨k, here rfl, one, two⟩
  · intro f s p n info body fixups at_ seg yes
    have first := start f s p (by rw [at_]; rfl)
    obtain ⟨m, first⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨_, _, _, seg', at_⟩ := number at_
    cases seg.symm.trans seg'
    obtain ⟨_, _, _, seg', first'⟩ := number first
    cases seg.symm.trans seg'
    rw [ite_eq_left yes] at at_ first'
    have bare := h.strings _ _ _ _ _ seg
    rw [ite_eq_left yes] at bare
    refine ⟨bare, ?_⟩
    obtain ⟨k, mem, same, le, plain, inside⟩ := h.string _ _ _ _ _ _ _ seg yes at_
    obtain ⟨b, pooled, here⟩ := every k mem
    cases b with
    | true => exact .inr (inside pooled)
    | false =>
      obtain ⟨c, hc, rfl⟩ := plain pooled
      obtain ⟨q, _, same', _, plain', _⟩ := h.string _ _ _ _ _ _ _ seg yes first'
      obtain rfl : q = k := key_eq (same'.trans same.symm)
      obtain ⟨c', hc', rfl⟩ := plain' pooled
      cases hc.symm.trans hc'
      injection same with one two
      exact .inl ⟨_, here rfl, one, two, le, _, first, by omega⟩

#print axioms found_ok
end WasmDataPlaced
