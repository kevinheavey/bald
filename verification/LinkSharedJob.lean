import LinkSharedCommand
import LinkEvaluateReady

/-! The reference writes a program. -/
namespace LinkShared.Run
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

noncomputable def req : LinkReference.Request := {regular := [one,two],options := j1.options}
def out : ResultOf Job → Job
  | .ok j => j
  | .error _ => {source := {input := ⟨[],[],.lazy⟩, blocks := [], roots := [], gc := false}, parts := [], start := ⟨0,0,0,0,0,0,none⟩, options := {}, absolute := []}
evaluated answer : ResultOf Job := Entities.resolve req
evaluated job : Job := out answer
theorem resolved : Entities.resolve req = .ok job := by rw [answer_is,← job_is]; rfl

evaluated placed : Layout := Merge.placement job []
evaluated phys : Job := Sharing.physical job []
evaluated progs : List Program := programs (Sharing.physical job []) (noteStart phys)
evaluated total : Nat := (Merge.image job []).dir.size
evaluated fields : List LinkLayout.Field := plan job.source placed (oracle job.source.input)
evaluated fields' : List LinkLayout.Field := plan phys.source placed (oracle job.source.input)
theorem fields_same : fields = fields' := rfl
theorem ready : Merge.Ready job [] := by
  unfold Merge.Ready Sharing.Preserves Sharing.Housed Positioned
  simp only [placed_is,phys_is,progs_is,fields_is,fields'_is,total_is]
  have tables : (Merge.tables job []).encodable = true ∧
      ((Merge.tables job []).symbols.all fun s => !s.name.contains 0) = true := by decide_cbv
  refine ⟨⟨?a1,?a2,?a3⟩,?b,⟨?c1,?c2,?c3,?c4⟩,?d,?e,?f,?g,?h,?i,⟨?j,?k⟩,?l,?m,?n⟩
  case a1 => decide +kernel
  case a2 => decide +kernel
  case a3 => exact fun f m => fields_same ▸ m
  case b => decide +kernel
  case c1 => decide +kernel
  case c2 => decide +kernel
  case c3 => decide +kernel
  case c4 => decide +kernel
  case d => decide +kernel
  case e => decide +kernel
  case f => decide +kernel
  case g => decide +kernel
  case h => decide +kernel
  case i => decide +kernel
  case j => decide +kernel
  case k => decide_cbv
  case l => exact tables.1
  case m =>
    intro s m; simpa using List.all_eq_true.mp tables.2 s m
  case n => exact fun _ m => nomatch m

-- Packing and protection use the same directory. Check its value once.
evaluated outputDir : Directory := (Merge.image job []).dir
theorem written : ∃ b, Entities.link req = .ok b := by
  have none_ : Sharing.aliases job = [] := List.isEmpty_iff.mp (by decide +kernel)
  have feasible : Feasible (Merge.image job []).source (Merge.image job []).placement 12888 := by
    refine ⟨(LinkResolve.valid_exact _).mp ?_,?_,?_⟩
    · decide +kernel
    · change covered (Sharing.physical job []).source (Merge.placement job []) = true
      rw [phys_is,placed_is]
      decide +kernel
    · change LinkLayout.Allowed 12888 (plan (Sharing.physical job []).source (Merge.placement job []) (oracle (Sharing.physical job []).source.input))
      rw [phys_is,placed_is]
      decide +kernel
  have packed : Cell.ready (Merge.image job []).dir.size 0 (Merge.image job []).dir.cells = true := by
    rw [outputDir_is]
    decide +kernel
  obtain ⟨base,made⟩ := (Cell.pack_iff _ _).mpr ((Cell.ready_iff _ _ _).mp packed)
  have size_ : base.size = 12888 := (Cell.pack_correct made).1.trans total_is
  obtain ⟨b,out⟩ := LinkReference.progress (base := base) |>.mpr (size_ ▸ feasible)
  have prot : (Merge.image job []).dir.Protected (plan (Merge.image job []).source (Merge.image job []).placement (LinkResolve.lookup (Merge.image job []).source.input)) := by
    rw [LinkPlan.lookup_oracle,outputDir_is]
    change outputDir.Protected (plan (Sharing.physical job []).source (Merge.placement job []) (oracle (Sharing.physical job []).source.input))
    rw [phys_is,placed_is]
    decide +kernel
  refine ⟨b,?_⟩
  unfold Entities.link
  rw [resolved]
  change Merge.write job = _
  unfold Merge.write
  simp only [none_]
  have enc : (Merge.image job []).encode = some b := by
    unfold Runtime.Image.encode
    simp only [prot,made,guard,ite_true]
    exact out
  simp only [ready,enc,decide_true]
  rfl

#print axioms written
end LinkShared.Run
