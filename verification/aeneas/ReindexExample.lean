import ReferenceRewrite

/-! The CodeView record of a function whose scope and type both move, for which the references are apart. -/
open Aeneas Aeneas.Std Result bald_codeview_reindex
namespace ReindexExample
open ReferenceRewrite

/-- The scope 0x1001 is at byte 4 and the type 0x1000 at byte 8. -/
def record : List Std.U8 := [14#u8,0#u8,1#u8,22#u8,1#u8,16#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8]
def mapping : Tables := Array.make 2#usize [⟨.from [4103#u32,0#u32] (by scalar_tac)⟩,⟨.from [4097#u32,4105#u32] (by scalar_tac)⟩]
def references : List Reference := [⟨4#u16,.Id⟩,⟨8#u16,.Type⟩]

theorem moved : let out := references.foldl (apply record mapping) record
    LeFields.word out 4 = 4105 ∧ LeFields.word out 8 = 4103 := by
  have apart : references.Pairwise fun a b => a.at.val + 4 ≤ b.at.val ∨ b.at.val + 4 ≤ a.at.val := by simp [references]
  exact ⟨rewrites_each record mapping references apart ⟨4#u16,.Id⟩ (by simp [references]) 4105#u32 (by rfl),
    rewrites_each record mapping references apart ⟨8#u16,.Type⟩ (by simp [references]) 4103#u32 (by rfl)⟩

#print axioms moved
end ReindexExample
