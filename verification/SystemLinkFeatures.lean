import SystemLinkImage

/-! The processor features, such as IBT, that a planned file promises to support. -/
namespace SystemLink

/-- A processor feature is on exactly if every file has it, or the command forces it. -/
theorem feature_shared (p : Plan) (bit : Nat) (small : bit < 2) :
    (features p).testBit bit = true ↔ (∀ f ∈ p.link.source.files, f.features.testBit bit = true) ∨ p.options.forced.testBit bit = true := by
  have fold : ∀ (fs : List ObjectFile) (n : Nat), (fs.foldl (fun n f => n &&& f.features) n).testBit bit = true ↔
      n.testBit bit = true ∧ ∀ f ∈ fs, f.features.testBit bit = true := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih => intro n; rw [List.foldl_cons,ih]; simp [and_assoc]
  unfold features
  rw [Nat.testBit_or,Bool.or_eq_true,← Array.foldl_toList,fold]
  have three : (3 : Nat).testBit bit = true := by rcases bit with _ | _ | _ <;> first | rfl | omega
  simp [three]

end SystemLink
