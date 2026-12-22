import LinkReferenceScript

/-! Prove the numeric sort used by a script selecting numbered array
contributions. Ties use GNU name order, then original input order. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

def priority (p : Part) := (Script.priority p.scriptInput).getD 0
def spelling (p : Part) := Script.spelling p.scriptInput

def prior (a b : Part) : Bool :=
  priority a < priority b || (priority a == priority b && decide (spelling a ≤ spelling b))

private theorem trans (a b c : Part) (ab : prior a b) (bc : prior b c) : prior a c := by
  simp only [prior,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at *
  rcases ab with h | ⟨eq,x⟩ <;> rcases bc with h' | ⟨eq',y⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  exact .inr ⟨eq.trans eq',Std.le_trans x y⟩

private theorem total (a b : Part) : prior a b || prior b a := by
  simp only [prior,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  have := Std.le_total (a := spelling a) (b := spelling b)
  grind

private theorem key {a b : Part}
    (x : (Script.priority a.scriptInput).isSome) (y : (Script.priority b.scriptInput).isSome) :
    Script.earlier a.scriptInput b.scriptInput [.priority] = prior a b := by
  obtain ⟨i,left⟩ := Option.isSome_iff_exists.mp x
  obtain ⟨j,right⟩ := Option.isSome_iff_exists.mp y
  simp only [Script.earlier,Script.byPriority,left,right,prior,priority,Option.getD_some,spelling]
  by_cases eq : a.scriptInput.name = b.scriptInput.name
  · have same : Script.priority a.scriptInput = Script.priority b.scriptInput := by
      simp only [Script.priority,eq]
    rw [left,right] at same
    cases same
    simp [eq,Script.spelling]
  apply Bool.eq_iff_iff.mpr
  by_cases n : i = j <;> simp [eq,n]
  exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

theorem priority_order (xs : List Part) (num : ∀ p ∈ xs, (Script.priority p.scriptInput).isSome) :
    let ys := xs.mergeSort fun a b => Script.earlier a.scriptInput b.scriptInput [.priority]
    ys.Pairwise (fun a b => priority a ≤ priority b) ∧
    ∀ a b, [a,b].Sublist xs → a.name = b.name → [a,b].Sublist ys := by
  have compare : xs.mergeSort (fun a b => Script.earlier a.scriptInput b.scriptInput [.priority]) =
      xs.mergeSort prior := by
    simpa using List.map_mergeSort (f := id) (s := prior) (l := xs)
      (r := fun a b => Script.earlier a.scriptInput b.scriptInput [.priority])
      (fun a am b bm => key (num a am) (num b bm))
  rw [compare]
  constructor
  · apply List.Pairwise.imp _ (List.pairwise_mergeSort trans total xs)
    intro a b h
    simp only [prior,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    omega
  intro a b sub eq
  apply List.pair_sublist_mergeSort trans total _ sub
  have natural (p : Part) (mem : p ∈ xs) : p.scriptInput.name = p.name := by
    by_cases common : p.block.id % LinkIndex.stride = inputCommon
    · have impossible := num p mem
      by_cases large : p.flags &&& 0x10000000 = 0 <;>
        simp [Part.scriptInput,common,large,Script.priority,guard,failure] at impossible
    · simp [Part.scriptInput,common]
  have same := (natural a (sub.subset (by simp))).trans
    (eq.trans (natural b (sub.subset (by simp))).symm)
  have h : priority a = priority b := by simp only [priority,Script.priority,same]
  simp [prior,h,spelling,Script.spelling,same]

end LinkReference.Packing.ScriptLayout
