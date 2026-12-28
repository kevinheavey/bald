import SystemExampleAudit
import DriverDataWrittenView

/-! Discharge the writer audit for the data relocation at file offset 4099. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataWritten
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DataSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

open SystemExample (step)
theorem no_frames : image.layout.parts[".eh_frame"]? = none := by cbv
theorem no_entries : (image.entries ++ image.jumps).toList = [] := by kernel_rfl
theorem no_row_of : image.tables.rowOf = {} := by rfl
theorem no_rows : image.tables.rowOf.toList = [] := by rw [no_row_of]; exact Std.HashMap.toList_empty
theorem no_sites : view.sites.size = 0 := by
  unfold view; exact Std.HashMap.size_emptyWithCapacity
theorem no_sites_of : view.entries.length = 0 := by rfl
theorem no_relocs : image.entries.size + image.jumps.size = 0 := by
  simpa using congrArg List.length no_entries
theorem no_spans : view.spans file = #[] := by kernel_rfl
theorem no_exports : SystemLink.exported image.plan.options image.plan.link = [] := by rfl
theorem no_defined : ∀ row ∈ image.tables.rows.toList, row.defined = false := by decide +kernel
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
  have m : image.machine = .x86 := by rfl
  unfold SystemLink.Image.audit
  split
  · rename_i e h; rw [m] at h; cases views.symm.trans h
  · rename_i v h
    have same : v = view := by rw [m] at h; exact Except.ok.inj (h.symm.trans views)
    subst same
    repeat refine step (by first
      | decide +kernel
      | exact ⟨no_sites_of.trans no_relocs.symm,no_sites.trans no_sites_of.symm⟩
      | exact fun f mem => absurd mem (by rw [no_frames]; simp)
      | exact fun e mem => absurd mem (by rw [no_entries]; simp)
      | exact fun r mem => absurd mem (by rw [no_rows]; simp)
      | exact fun s _ w mem => absurd mem (by rw [nothing_near]; simp)
      | exact fun s _ _ w mem => absurd mem (by rw [nothing_near]; simp)
      | exact ⟨fun k mem => absurd mem (by rw [no_exports]; simp),fun row mem d => absurd d (by rw [no_defined row mem]; simp)⟩
      | decide_cbv
      | rw [fields_is]; unfold fields; simp <;> first
        | decide_cbv
        | exact ⟨by decide_cbv,4099,by decide_cbv,by decide_cbv⟩
        | exact fun h => absurd h (by decide_cbv)
      | exact fun h => absurd h (by decide_cbv)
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

end LinkReference.Equivalence.DriverGnuDomain.DataWritten
