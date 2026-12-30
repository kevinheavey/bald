import WasmLinkStages

/-! Stage `Customs` from its two halves: each input's section, with its fields filled in, is where the claim looks for it
(`joins_ok` in verification/aeneas/WasmCustomRows.lean), and these fields are right (`patch_ok` in verification/aeneas/WasmPatchMention.lean). -/
namespace WasmLink.Meaning
open CoreLink

/-- **Stage `Customs`.** `patched f i` is section `i` of file `f` with its fields filled in. -/
theorem customs_stage {s : Settings} {l : Link} {im : Image} {m : Module} {p : Positions} {patched : Nat → Nat → List UInt8}
    (parts : ∀ j ∈ l.joins s.strip, j.name.startsWith ".debug_" = false → ∃ c ∈ m.customs, c.name = j.name ∧
      ∀ x ∈ j.parts, (c.data.data.toList.drop x.start).take (patched x.file x.custom).length = patched x.file x.custom)
    (fields : ∀ j ∈ l.joins s.strip, j.name.startsWith ".debug_" = false → ∀ x ∈ j.parts, ∃ c fixups, l.custom? x.file x.custom = some (c, fixups) ∧
      (patched x.file x.custom).length = c.data.size ∧
      ∀ data : ByteArray, (data.extract x.start (x.start+c.data.size)).data.toList = patched x.file x.custom → Joined p l im m j.name data x) :
    Customs s l im m p := by
  intro j mem plain
  obtain ⟨c, there, name, holds⟩ := parts j mem plain
  refine ⟨c, there, name, fun x hx => ?_⟩
  obtain ⟨own, _, _, size, joined⟩ := fields j mem plain x hx
  refine joined c.data ?_
  rw [ByteArray.data_extract, Array.toList_extract, ← size, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  exact holds x hx

#print axioms customs_stage
end WasmLink.Meaning
