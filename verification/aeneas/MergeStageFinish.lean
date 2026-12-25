import FinishWhole
import MergeStageNames

/-! What `finish_merge_dedup` leaves is what stage 84 asks of the output names. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
open _root_.bald_layout_bin_merge_dedup (Bytes Rests Owned Book)
open bald_layout_merge_types (OutputSectionId OutputSection)
open LinkReference BaldStage

/-- The finished layout `s` has the sections of `finish_merge_dedup`. Whatever comes after it only makes them larger, and the pools of `s` are
the rooms of the shards. A loaded name is one with SHF_ALLOC, and no merged section is thread-local or without contents. -/
theorem names_of_whole {s : Sections} {offsets shards : Std.Usize} {K : Type} {pd : bald_layout_bin_merge_dedup.PreDedupN offsets} {old new : List OutputSection}
    {maps : List bald_layout_merge_types.FragMap} {osec : List OutputSectionId} {regions : Nat → Array Region shards} {bases : Nat → Array Std.U64 shards}
    {first size : Nat → Nat} (w : Whole pd old new maps osec regions bases first size) {kept : Nat → Nat → List (Owned K)}
    (books : ∀ i < osec.length, ∀ rs : Array Region shards, OfShards pd.shards.val i rs → ∀ sh, Book (kept i sh) (at_ (·.1.val) rs.val sh))
    (pow : ∀ d ∈ pd.shards.val, ∀ a ∈ d.aligns.val, ∃ k, a.val = 2^k) (loaded : ∀ m ∈ pd.name_meta.val, m.flags.val.testBit 1 = true)
    (final : ∀ (i : Nat) (o : OutputSectionId) (t : OutputSection), osec[i]? = some o → new[o.val]? = some t → ∃ out, s.outputs[o.val]? = some out ∧ t.size.val ≤ out.size.val ∧
      out.align.val = t.align.val ∧ out.sh_type.val ≠ 8 ∧ (t.flags.val.testBit 1 = true → out.flags.val.testBit 1 = true) ∧ LinkObjects.isTls out.flags.val = false)
    (range : ∀ i o, osec[i]? = some o → ∃ r ∈ s.pools o.val, r.1 ≤ first i ∧ size i ≤ r.1 + r.2) : Names s osec kept regions bases first size where
  apart := w.apart
  books i lt sh := books i lt _ (w.laid i lt).1 sh
  pow i lt r mr := by
    obtain ⟨sh,h⟩ := List.mem_iff_getElem?.mp mr
    have small := (List.getElem?_eq_some_iff.mp h).1
    rw [(regions i).property] at small
    obtain ⟨d,sz,al,h1,_,h3,h4⟩ := (w.laid i lt).1 sh small
    rw [h] at h4
    cases h4
    exact pow d (List.mem_of_getElem? h1) al (List.mem_of_getElem? h3)
  laid i lt := (w.laid i lt).2.1
  output i o io := by
    have lt : i < pd.names.val.length := by rw [← w.count]; exact (List.getElem?_eq_some_iff.mp io).1
    obtain ⟨o',t,m,_,h1,h2,_,h4,_,_,h7,h8⟩ := w.found i _ (List.getElem?_eq_getElem lt)
    rw [io] at h1
    cases h1
    obtain ⟨out,g1,g2,g3,g4,g5,g6⟩ := final i o t io h2
    obtain ⟨k,eq⟩ := w.fine t (List.mem_of_getElem? h2)
    have := Nat.two_pow_pos k
    exact ⟨out,g1,Nat.le_trans h8 g2,⟨k,by rw [g3,eq]; exact Nat.max_eq_right (by omega)⟩,g4,g5 (h7 (loaded m (List.mem_of_getElem? h4))),g6⟩
  range := range

#print axioms names_of_whole
end bald_layout_bin_merge_finish
