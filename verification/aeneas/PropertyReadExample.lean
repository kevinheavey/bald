import PropertyRead
import PropertyReadData

/-! An object whose section has two notes, one with IBT and one with SHSTK, meets the hypotheses of `PropertyRead`. -/
open Aeneas Aeneas.Std Result bald_gnu_property_metadata PropertyRead PropertyReadData
namespace PropertyReadExample

theorem example_notes : ∃ xs, Notes example_ (Sized four) 0 xs := by
  refine ⟨_,.own ⟨by decide,by decide,by decide,by decide⟩ (by decide) (by decide) (by decide)
    (.item (k := 0xc0000002#u32) (n := 4#u32) (by decide) (by decide) (by simp [Sized]) (by decide) .done)
    (.own ⟨by decide,by decide,by decide,by decide⟩ (by decide) (by decide) (by decide)
      (.item (k := 0xc0000002#u32) (n := 4#u32) (by decide) (by decide) (by simp [Sized]) (by decide)
        (.item (k := 0xc0010002#u32) (n := 4#u32) (by decide) (by decide) (by simp [Sized]) (by decide) .done)) (.done (by decide)))⟩

/-- Bald and the Lean linker find both features. -/
theorem example_features : ∃ ws m data, data.val = example_ ∧ bald_gnu_property_metadata.read worded data false false 8#u64 false () false = ok (.Ok (ws,m)) ∧
    ∀ bit < 2, ∃ w ∈ ws.val, w.1 = 0xc0000002#u32 ∧ w.2.val.testBit bit = true := by
  obtain ⟨xs,notes⟩ := example_notes
  have long : example_.length = 80 := by decide
  let data : Slice Std.U8 := .from example_ (by rw [long]; scalar_tac)
  have is : data.val = example_ := by simp [data]
  obtain ⟨ws,m,run,all⟩ := features_read (f := worded) (four := four) (t := ()) (fun _ => rfl) example_ 0 80 (by rw [long])
    data (by rw [is]; rfl) (by scalar_tac) (by rw [is]; exact notes)
  refine ⟨ws,m,data,is,run,fun bit small => (all bit).mp ?_⟩
  have both : SystemLink.featureBits .x86 (LinkBytes.bytes example_) 0xc0000002 0 80 = 3 := by decide +kernel
  rw [both]
  match bit,small with
  | 0,_ => rfl
  | 1,_ => rfl

#print axioms example_features
end PropertyReadExample
