import SystemExampleOwn

/-! The Lean linker writes this file (`writes`). -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
set_option maxRecDepth 100000
set_option cbv.maxSteps 100000000
reach body directory fileHeader segmentTable from SystemLinkWrite in SystemLink.Image
evaluated hasIt : Bool := image.layout.has ".eh_frame_hdr"
theorem tidy (b t : ByteArray) (f : ByteArray → CoreLink.Result ByteArray) :
    ((do let y ← Except.ok b; let z ← f y; pure (z ++ t)) : CoreLink.Result ByteArray) = (f b).map (· ++ t) := by
  show (f b >>= _) = _
  cases f b <;> rfl
theorem write_plain (x : SystemLink.Image) (no : x.layout.has ".eh_frame_hdr" = false) {b : ByteArray} (h : body x = .ok b) :
    x.write = (Patch.put b 0 (fileHeader x (directory x).2 ++ segmentTable x)).map (· ++ (directory x).1) := by
  unfold SystemLink.Image.write
  rw [h]
  simp only [no,Bool.false_eq_true,ite_false]
  exact tidy b _ fun y => Patch.put y 0 (fileHeader x (directory x).2 ++ segmentTable x)
theorem writes : image.write = .ok own := by
  rw [write_plain image (hasIt_is.trans rfl) bodies,lead_is,headed_is,tail_is]
  exact congrArg Except.ok own_is
end SystemExample
