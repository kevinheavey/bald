import DriverPreFinishControls
import CommandEnd

/-! Live interface at the search_dirs boundary. -/
namespace DriverPreFinish
open Aeneas Aeneas.Std bald_args CommandWords
section
variable {σ : Type} [Foreign σ] {obs : Observe σ} {s t : State σ} {env : Env}

/-- No other post-state is possible, even if the caller supplies the
PathBuf witness. The environment is characterized in both directions. -/
theorem Direct.exact (d : Direct obs s) :
    Reaches obs s env t ↔ (env = none ∨ env = some [48] ∨ env = some [49]) ∧ t = s := by
  constructor
  · rintro ⟨_,x,p,ran,eq,rfl⟩
    rw [d.fields,continuation] at ran
    split at ran
    · rename_i valid
      cases ran
      have same : p = s.common.args.output :=
        List.map_injective_iff.mpr (fun _ _ => byte) (eq.trans d.out.symm)
      rw [same,d.unchanged]
      exact ⟨valid,rfl⟩
    · cases ran
  · rintro ⟨valid,rfl⟩
    exact d.same valid

/-- For every successful supported path, none of the write sites
touch a Ready field. This includes the GNU dash rewrite. -/
theorem Reaches.ready {b : CommandOptions.Bald σ} (ran : Reaches obs s env t)
    (h : CommandEnd.Ready s b) : CommandEnd.Ready t b := by
  obtain ⟨_,_,_,_,_,rfl⟩ := ran
  exact ⟨h.simple,h.targets,h.kept,h.z,h.reports,h.undefined,h.values,h.explicit,
    h.build,h.mode,h.soname,h.entry,h.init,h.paths,h.base,h.fatal,h.hidden⟩

/-- Producer supplies Direct and Ready after successful finish_options.
The consumer starts with the very same state before search_dirs. -/
theorem preFinish {b : CommandOptions.Bald σ} (d : Direct obs s) (h : CommandEnd.Ready s b)
    (valid : env = none ∨ env = some [48] ∨ env = some [49]) :
    ∃ t, Reaches obs s env t ∧ t = s ∧ CommandEnd.Ready t b ∧
      t.common.args.output = (lit "out").val ∧ t.common.args.output_explicit = true ∧
      t.common.aux_hash = s.common.aux_hash ∧ t.common.print_version = false ∧
      t.common.information.print_output_format = false ∧ t.elf_link.args.verbose = false ∧
      elfOrder (request t.common.orders.elf) = some true ∧
      machoOrder t.common.orders.macho.val.isEmpty = some true := by
  have ran := d.same valid
  have out : s.common.args.output = (lit "out").val :=
    List.map_injective_iff.mpr (fun _ _ => byte)
      (d.out.trans (show [111,117,116] = bytes (lit "out").val by decide +kernel))
  exact ⟨s,ran,rfl,ran.ready h,out,d.explicit,rfl,congrArg Columns.version d.fields,
    congrArg Columns.format d.fields,congrArg Columns.verbose d.fields,d.noRead⟩

end

/-- The translated pair controls exercise this joint precondition, with
the two observations supplied by the GNU defaults fixture. -/
theorem Controls.joint {u : State Unit} (ok : Controls.eligible u) :
    Direct Controls.defaults u ∧ CommandEnd.Ready u (BaldStageCommand.parts u) := by
  obtain ⟨d,p⟩ := Controls.witness ok
  obtain ⟨simple,targets,exports,explicit⟩ := Controls.simple p d.mode
  refine ⟨d,⟨simple,targets,?_,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · constructor <;> rfl
  · simp [exports]
  · simp [CommandAsked.lists,exports,explicit]

#print axioms Controls.joint
#print axioms Direct.exact
#print axioms Reaches.ready
#print axioms preFinish
end DriverPreFinish
