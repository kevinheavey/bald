import Lean
import PatchFieldAgreement
import PatchFieldRelative

namespace PatchField.Controls
open LinkPatch LinkLayout PatchedLink

private def old := ByteArray.mk #[90,11,12,13,14,15,16,17,18,91]
private def pc : Field := ⟨.pc32,3,0x401004,0x401000,-4⟩
private def prior : Field := {pc with target := 0x401008 + 0x100f0e0d}
private def ops := [write pc]

-- Same unaligned store as the native validator/writer control. The wire
-- format has file size, count, destination, length and hole count as u64.
private def plan := ByteArray.mk #[
  10,0,0,0,0,0,0,0, 1,0,0,0,0,0,0,0,
  3,0,0,0,0,0,0,0, 4,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0, 248,255,255,255]

#guard (Parallel.run old plan).toOption.map ByteArray.data == some #[90,11,12,248,255,255,255,17,18,91]
#guard check old ops [pc]
#guard (relative old prior pc).map (·.map (·.input)) == some [[248,255,255,255]]
#guard (relative old prior prior).map List.length == some 0
#guard (relative old prior {prior with target := prior.target + 2^32}).isNone
#guard !check old [] [pc]
#guard check old [] [prior]
#guard !check old ops [{pc with target := pc.target+1}]
#guard !check old [⟨2,pc.write.bytes,[]⟩] [pc]
#guard !check old [⟨3,pc.write.bytes.reverse,[]⟩] [pc]
#guard !check old [⟨3,pc.write.bytes,[⟨1,2⟩]⟩] [pc]
#guard !Parallel.prepare old.size (ops ++ ops)
#guard !check old ops [pc,prior]
#guard !check old ops [{pc with target := 0x100000000}]

private def adjacent : Field := ⟨.abs16,7,0,0x1211,0⟩
#guard check old ops [adjacent,pc]
#guard !check old ops [{adjacent with target := 0},pc]
#guard (windows 1 [adjacent,pc]).map (fun w => (w.start,w.stop)) == [(2,8)]

-- The window copy edits both gaps and skips the stored displacement.
private def restored := ByteArray.mk #[
  10,0,0,0,0,0,0,0, 1,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0, 8,0,0,0,0,0,0,0, 1,0,0,0,0,0,0,0,
  1,2,0,0,0,0,7,8, 2,0,0,0,0,0,0,0, 6,0,0,0,0,0,0,0]

#guard ((Parallel.run old plan).toOption.bind fun b => (Parallel.run b restored).toOption).map
  ByteArray.data == some #[90,1,2,248,255,255,255,7,8,91]

private def raw := [11,12,0,0,0,0,17,18]
private def link (f : Field) : Written Nat :=
  ⟨[piece 1 raw [f]],image old,fun _ _ _ => 0,0,none⟩

-- Instantiate every premise, including the predecessor and the actual decode.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem changed : ∃ out, Parallel.Result old plan out ops ∧ image out = (link pc).image := by
  have full : image old = (link prior).image := by
    funext j
    by_cases inside : 1 ≤ j ∧ j < 9
    · have finite : ∀ i : Fin 9, image old i.val = (link prior).image i.val := by decide
      exact finite ⟨j,inside.2⟩
    · have miss : ¬(piece 1 raw [prior]).Has j := inside
      simp [Written.image,stamped,Written.plain,link,miss]
  have decoded : readPlan plan old.size = .ok ops := by
    simp only [readPlan,Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  obtain ⟨out,result,eq,_⟩ := field_agreement (base := 1) (raw := raw)
    (prior := [prior]) (fs := [pc]) (w := link prior) (v := link pc) decoded
    (by rw [Parallel.prepare,Bool.and_eq_true,LinkReference.Intervals.separated]
        exact ⟨by decide,List.pairwise_singleton ..⟩)
    (relative_checked (a := prior) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl)
    (by decide) (by decide) rfl
    ⟨rfl,rfl,by simp [piece]⟩ ⟨by simp [link],by simp [link]⟩ full
  exact ⟨out,result,eq⟩

run_cmd do
  for name in [``PatchField.support, ``PatchField.steady, ``PatchField.exact,
      ``PatchField.relative_checked, ``PatchField.window_mends, ``PatchField.field_agreement, ``changed] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end PatchField.Controls
