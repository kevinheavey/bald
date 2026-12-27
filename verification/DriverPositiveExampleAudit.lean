import SystemExampleAudit
import DriverPositiveExampleView

/-! Check the independent writer audit, including field positions and values. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

both_examples
open SystemExample (step)
theorem no_frames : image.layout.parts[".eh_frame"]? = none := by cbv
theorem no_entries : (image.entries ++ image.jumps).toList = [] := by decide_cbv
theorem no_row_of : image.tables.rowOf = {} := by cbv
theorem no_rows : image.tables.rowOf.toList = [] := by rw [no_row_of]; exact Std.HashMap.toList_empty
theorem no_sites : view.sites.size = 0 := by
  unfold view; exact Std.HashMap.size_emptyWithCapacity
theorem no_sites_of : view.entries.length = 0 := by decide_cbv
theorem no_relocs : image.entries.size + image.jumps.size = 0 := by decide_cbv
theorem no_spans : view.spans file = #[] := by cbv
theorem no_exports : SystemLink.exported image.plan.options image.plan.link = [] := by cbv
theorem no_defined : ∀ row ∈ image.tables.rows.toList, row.defined = false := by decide_cbv
theorem nothing_near (a n : Nat) : SystemLink.Compare.beside (view.spans file) a n = [] := by
  rw [no_spans]; unfold SystemLink.Compare.beside; simp
/-- The bytes of each section are in the file. -/
noncomputable def kept (i : Nat) : Bool :=
  let c := image.plan.atoms[i]!.data
  let a := image.layout.atoms[i]!
  if c.tls && c.zero then view.template.any fun t => decide (t.1+t.2.1 ≤ a ∧ a+c.size ≤ t.1+t.2.2.1)
  else if c.zero || c.size == 0 then view.zeros file a c.size
  else (view.offset file a c.size).any fun p =>
    (SystemLink.clear image.machine (file.extract p (p+c.size)) c.relocs.toList).data == (SystemLink.clear image.machine c.data c.relocs.toList).data
theorem all_kept : ∀ i ∈ List.range image.plan.atoms.size, kept i = true := by decide_cbv
evaluated fields : List SystemLink.Image.Field := image.fields.toList
theorem audited : (image.audit file).toOption.isSome = true := by
  have m : image.machine = .x86 := by decide_cbv
  unfold SystemLink.Image.audit
  split
  · rename_i e h; rw [m] at h; cases views.symm.trans h
  · rename_i v h
    have same : v = view := by rw [m] at h; exact Except.ok.inj (h.symm.trans views)
    subst same
    repeat refine step (by first
      | decide_cbv
      | rw [fields_is]; unfold fields; simp <;> first
        | decide_cbv
        | exact ⟨by decide_cbv,4099,by decide_cbv,by decide_cbv⟩
        | exact fun h => absurd h (by decide_cbv)
      | exact fun f mem => absurd mem (by rw [no_frames]; simp)
      | exact fun e mem => absurd mem (by rw [no_entries]; simp)
      | exact fun r mem => absurd mem (by rw [no_rows]; simp)
      | exact fun s _ w mem => absurd mem (by rw [nothing_near]; simp)
      | exact fun s _ _ w mem => absurd mem (by rw [nothing_near]; simp)
      | exact ⟨fun k mem => absurd mem (by rw [no_exports]; simp),fun row mem d => absurd d (by rw [no_defined row mem]; simp)⟩
      | exact fun h => absurd h (by decide_cbv)
      | exact ⟨no_sites_of.trans no_relocs.symm,no_sites.trans no_sites_of.symm⟩
      | exact fun i mem => by
          have k := all_kept i mem
          unfold kept at k
          dsimp only at k ⊢
          split at k
          · rename_i t; rw [ite_eq_left t]; simpa [Option.any_eq_true] using k
          · rename_i t; rw [ite_eq_right t]
            split at k
            · rename_i z; rw [ite_eq_left z]; exact k
            · rename_i z; rw [ite_eq_right z]; simpa [Option.any_eq_true] using k) fun _ => ?_
    all_goals rfl
end_examples

end LinkReference.Equivalence.DriverPositiveExample
