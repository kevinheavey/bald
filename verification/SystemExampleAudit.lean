import SystemExampleMeans

/-! The file passes the audit of the Lean linker. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
theorem some_in {α : Type} (o : Option α) (q : α → Prop) [DecidablePred q] [d : Decidable (∃ p, p ∈ o ∧ q p)] :
    @decide _ d = o.any fun p => decide (q p) := by
  rw [Bool.eq_iff_iff]; cases o <;> simp
theorem no_fields : image.fields = #[] := by kernel_rfl
theorem no_frames : image.layout.parts[".eh_frame"]? = none := by cbv
theorem no_entries : (image.entries ++ image.jumps).toList = [] := by decide +kernel
theorem no_row_of : image.tables.rowOf = {} := by kernel_rfl
theorem no_rows : image.tables.rowOf.toList = [] := by rw [no_row_of]; exact Std.HashMap.toList_empty
theorem no_sites : view.sites.size = 0 := by
  unfold view; exact Std.HashMap.size_emptyWithCapacity
theorem no_sites_of : view.entries.length = 0 := by decide +kernel
theorem no_relocs : image.entries.size + image.jumps.size = 0 := by decide +kernel
theorem no_spans : view.spans file = #[] := by kernel_rfl
theorem no_exports : SystemLink.exported image.plan.options image.plan.link = [] := by cbv
theorem no_defined : ∀ row ∈ image.tables.rows.toList, row.defined = false := by decide +kernel
theorem nothing_near (a n : Nat) : SystemLink.Compare.beside (view.spans file) a n = [] := by
  rw [no_spans]; unfold SystemLink.Compare.beside; simp
evaluated symbolHeaders : Array (Nat × Relr.Elf.Objects.Section) :=
  ((Array.range (SystemLink.Machine.x86.format.sectionCount file)).map fun i =>
    (i,SystemLink.Machine.x86.format.readSection file i (SystemLink.Machine.x86.format.sections file+SystemLink.Machine.x86.format.section_*i))).filter (·.2.kind == 11)
theorem rows_are : SystemLink.Hash.rows .x86 file view.tags = .ok 1 := by
  unfold SystemLink.Hash.rows
  dsimp only
  rw [symbolHeaders_is]
  delta symbolHeaders
  conv => lhs; whnf
  simp only [Format.sectionCount,Format.sections,Format.readSection,Format.address,Format.number,Relr.Elf.number,
    show bytes file = fun p => whole >>> (8*p) % 256 from funext file_bytes]
  kernel_rfl
theorem hash_found : SystemLink.Hash.check .x86 file view.segments view.tags [[]] [] = true := by
  unfold SystemLink.Hash.check SystemLink.Hash.read
  rw [rows_are]
  decide_cbv
/-- The bytes of each section are in the file. -/
noncomputable def kept (i : Nat) : Bool :=
  let c := image.plan.atoms[i]!.data
  let a := image.layout.atoms[i]!
  if c.tls && c.zero then view.template.any fun t => decide (t.1+t.2.1 ≤ a ∧ a+c.size ≤ t.1+t.2.2.1)
  else if c.zero || c.size == 0 then view.zeros file a c.size
  else (view.offset file a c.size).any fun p =>
    (SystemLink.clear image.machine (file.extract p (p+c.size)) c.relocs.toList).data == (SystemLink.clear image.machine c.data c.relocs.toList).data
theorem all_kept : ∀ i ∈ List.range image.plan.atoms.size, kept i = true := by
  simp only [kept,SystemLink.View.zeros,SystemLink.View.offset,file_size,file_extract]
  decide +kernel
theorem step {α : Type} {p : Prop} [Decidable p] {w : String} {f : PLift p → CoreLink.Result α} (h : p)
    (rest : ∀ h, (f h).toOption.isSome = true) : (CoreLink.need p s!"internal error: the output fails its {w} check" >>= f).toOption.isSome = true := by
  unfold CoreLink.need; rw [dite_eq_left h]; exact rest ⟨h⟩
theorem audited : (image.audit file).toOption.isSome = true := by
  have m : image.machine = .x86 := by kernel_rfl
  unfold SystemLink.Image.audit
  split
  · rename_i e h; rw [m] at h; cases views.symm.trans h
  · rename_i v h
    have same : v = view := by rw [m] at h; exact Except.ok.inj (h.symm.trans views)
    subst same
    -- Separate the checks so closed goals need no proof of each reduction.
    repeat (refine step ?_ fun _ => ?_; rotate_left)
    rfl
    all_goals first
      | decide +kernel
      | decide_cbv
      | exact fun f mem => absurd mem (by rw [no_fields]; simp)
      | exact fun f mem => absurd mem (by rw [no_frames]; simp)
      | exact fun _ f mem => absurd mem (by rw [no_fields]; simp)
      | exact fun e mem => absurd mem (by rw [no_entries]; simp)
      | exact fun r mem => absurd mem (by rw [no_rows]; simp)
      | exact fun s _ w mem => absurd mem (by rw [nothing_near]; simp)
      | exact fun s _ _ w mem => absurd mem (by rw [nothing_near]; simp)
      | exact ⟨fun k mem => absurd mem (by rw [no_exports]; simp),fun row mem d => absurd d (by rw [no_defined row mem]; simp)⟩
      | exact fun _ => by
          rw [show image.tables.rows.toList.map (fun r => SystemLink.letters r.name) = [[]] from by decide_cbv,
            show (List.range image.tables.rows.size).filter (fun i => image.tables.rows[i]!.defined) = [] from by decide_cbv,m]
          exact hash_found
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
            · rename_i z; rw [ite_eq_right z]; simpa [Option.any_eq_true] using k
end SystemExample
