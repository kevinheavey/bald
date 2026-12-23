import PeLtoSupport

/-! What a COFF link hands to the LTO backend. Only a link that stops after ThinLTO indexing asks for lists of imports and
for the native object. -/
open Aeneas Aeneas.Std Result bald_pe_lto_support bald_llvm_lto_types
namespace IndexingOnly

variable {P : Type} [Foreign P]

/-- The link stops after indexing, with or without a list of modules. -/
def Stops (t : Tuning) : Bool := match t.thin_lto with
  | some thin => match thin.index_only with | .Link => false | _ => true
  | none => false

private theorem enabled (i : index_only.IndexOnly) :
    index_only.IndexOnly.enabled i = ok (match i with | .Link => false | _ => true) := by
  cases i <;> simp [index_only.IndexOnly.enabled]

theorem index_only_exact (t : Tuning) : bald_pe_lto_support.index_only t = ok (Stops t) := by
  unfold bald_pe_lto_support.index_only Stops
  cases t.thin_lto with
  | none => simp [core.option.Option.as_ref,core.option.Option.is_some_and]
  | some thin =>
    simp only [core.option.Option.as_ref,core.option.Option.is_some_and,bind_ok,
      index_only.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BoxThinLtoBool.call_once,enabled]

/-- The options are the backend's defaults but for these fields. Copying a path must give the same path. -/
theorem adapter_exact (t : Tuning) (multiple : Bool) (copy : ∀ p : std.path.PathBuf, std.path.PathBuf.Insts.CoreCloneClone.clone p = ok p) :
    ∃ o d, adapter t multiple = ok o ∧ bald_llvm_lto_adapter.adapter.Options.Insts.CoreDefaultDefault.default = ok d ∧
      d.emit_imports = false ∧ d.native_object = none ∧ d.index_only = .Link ∧
      o = {d with
        force_multiple := multiple
        index_only := (t.thin_lto.map (·.index_only)).getD .Link
        emit_imports := Stops t && (t.thin_lto.map (·.emit_imports)).getD false
        native_object := if Stops t then t.thin_lto.bind (·.native_object) else none
        prefix_replace := t.thin_lto.bind (·.prefix_replace)
        suffix_replace := t.thin_lto.bind (·.suffix_replace)} := by
  obtain ⟨d,run,none1,none2,none3,none4,none5⟩ : ∃ d, bald_llvm_lto_adapter.adapter.Options.Insts.CoreDefaultDefault.default = ok d ∧
      d.emit_imports = false ∧ d.native_object = none ∧ d.index_only = .Link ∧ d.prefix_replace = none ∧ d.suffix_replace = none := by
    refine ⟨_,by simp only [bald_llvm_lto_adapter.adapter.Options.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default,index_only.IndexOnly.Insts.CoreDefaultDefault.default,
      index_only.State.Insts.CoreDefaultDefault.default,bind_ok]; rfl,rfl,rfl,rfl,rfl,rfl⟩
  have same : ∀ i : index_only.IndexOnly, index_only.IndexOnly.Insts.CoreCloneClone.clone i = ok i := by
    intro i
    cases i <;> simp [index_only.IndexOnly.Insts.CoreCloneClone.clone,index_only.State.Insts.CoreCloneClone.clone,copy]
  have path : ∀ x : Option std.path.PathBuf, core.option.CloneOption.clone std.path.PathBuf.Insts.CoreCloneClone x = ok x := by
    intro x; cases x <;> simp [core.option.CloneOption.clone,copy]
  have words : ∀ x : Option String, core.option.CloneOption.clone alloc.string.String.Insts.CoreCloneClone x = ok x := by
    intro x; cases x <;> simp [core.option.CloneOption.clone,alloc.string.String.Insts.CoreCloneClone.clone]
  unfold adapter Stops
  cases h : t.thin_lto with
  | none =>
    refine ⟨_,d,by simp only [run,bind_ok]; rfl,run,none1,none2,none3,?_⟩
    simp [none1,none2,none3,none4,none5]
  | some thin =>
    obtain ⟨i,imports,prefix_,suffix_,object⟩ := thin
    simp only [run,bind_ok,same,enabled,path,words]
    cases i <;>
      exact ⟨_,d,by simp only [ite_true,ite_false,Bool.false_eq_true,bind_ok,uncurry]; rfl,rfl,none1,none2,none3,by simp [none1,none2]⟩

#print axioms adapter_exact
#print axioms index_only_exact
end IndexingOnly
