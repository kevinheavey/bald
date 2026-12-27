import DriverAliasLaterSites

/-! Install the five calls of the GNU post-binder path. The binder
constructor and the remaining required-name policy are unchanged. -/
namespace LinkReference.Equivalence.DriverAliasLater
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverDiagnoseJoin DriverDiagnosedBinder DriverResolutionState
open bald_script_gc_roots.DriverAliasState (aliasIds)
open bald_elf_section_edits.DriverSectionEditsState (ClearGNU)
set_option maxRecDepth 8192

variable {δ α β γ τ : Type} [Foreign δ] [bald_script_gc_roots.Foreign α]
  [bald_elf_section_edits.Foreign β] [bald_elf_reserved_symbols.Foreign γ]
  [bald_elf_lto_diagnostics.Foreign τ] [bald_elf_lto_diagnostics.Calls τ]
  (v : Views δ α β γ) (lto : DriverQuietLto.Views δ τ) (q : Path δ) (j : Job δ)

noncomputable def install : Path δ :=
  { q with sites := DriverQuietLto.install lto (sites v q) }

/-- An absent resolve.script gives the actual _73 copied to the job.
No property of Frozen::deref on present scripts is used. -/
theorem noLayout {F : Type} (d : core.ops.deref.Deref F (bald_script_sections.Sections (σ := δ)))
    {source : Option F} (absent : source = none)
    (read : core.option.Option.as_deref d source = ok j.args.script) :
    j.args.script = none := by
  subst source
  exact ok_injective (read.symm.trans (show core.option.Option.as_deref d none = ok none from rfl))

/-- The export equation concerns field 11 of resolve_finish, not the
later post-state. The other fields can be arbitrary, even has_common. -/
theorem later (required : q.elf.dynamic.require_defined.val = [])
    (empty : q.elf.dynamic.defsym_aliases.val = [])
    (exported : aliasIds q.elf.dynamic.defsym_aliases.deref = ok j.res.defsym_aliases)
    (gnu : j.args.ld_lld = false) (script : j.args.script = none)
    (clear : j.args.relocatable = true ∨ ClearGNU (across (sectionFile v) j.args.files))
    (first : File δ) (head : j.args.files.val.head? = some first)
    (machine : first.e_machine = 62#u16) :
    Later (install v lto q) j j.res j.res := by
  obtain ⟨c,s⟩ := edit_return v (arguments j) j.res script gnu clear
  exact ⟨required,gnu,script,
    alias_return v (arguments j) j.res q.elf.dynamic.defsym_aliases.deref
      (by simpa only [alloc.vec.Vec.deref,Slice.from_val] using empty) exported gnu,
    ⟨rfl,rfl,fun _ g atG => ⟨g,atG,.inl rfl⟩⟩,fun _ => c,s,
    ⟨rfl,rfl,fun _ g atG => ⟨g,atG,.inl rfl⟩⟩,
    bind_return v (arguments j) j.res gnu first head machine,
    DriverQuietLto.checked lto (sites v q) (arguments j) j.res⟩

/-- Specialization at the exact job consumed by DriverDiagnosedBinder.driver.
Keep the same pair, the gathered COMMON bit and the same resolution on
both sides. The options need not constrain any other constructor field. -/
theorem pair {ρ F : Type} [bald_resolve_shard_state.Foreign ρ]
    (e : Entry δ ρ) (rest : Res δ) (lists : bald_resolve_shard_state.ShardLists)
    (required : q.elf.dynamic.require_defined.val = [])
    (empty : q.elf.dynamic.defsym_aliases.val = [])
    (exported : aliasIds q.elf.dynamic.defsym_aliases.deref = ok rest.defsym_aliases)
    (gnu : e.args.ld_lld = false)
    (d : core.ops.deref.Deref F (bald_script_sections.Sections (σ := δ)))
    {source : Option F} (absent : source = none)
    (read : core.option.Option.as_deref d source = ok e.args.script)
    (a b : File δ) (files : e.args.files.val = [a,b]) (machine : a.e_machine = 62#u16)
    (left : (v.features a.section_features).val % 2 = 0)
    (right : (v.features b.section_features).val % 2 = 0) :
    let job := e.bound rest lists
    Later (install v lto q) job job.res job.res := by
  refine later v lto q (e.bound rest lists) required empty exported gnu
    (noLayout (e.bound rest lists) d absent read) ?_ a ?_ machine
  · right
    change ClearGNU (across (sectionFile v) e.args.files)
    simp [ClearGNU,across,files,sectionFile,left,right]
  · change e.args.files.val.head? = _
    rw [files]
    rfl

/-- No second choice of resolution at the check. The actual shared
borrow sees the same job that supplies the file and policy arguments. -/
theorem routeResult (h : Later (install v lto q) j j.res j.res)
    (noCommon : j.res.has_common = false) (exe : j.args.shared = false)
    (gc : j.args.gc_sections = false) :
    post (install v lto q) j j.res = some j.res ∧
    Writes OrdinaryWrite j.res j.res ∧ j.res.has_common = false :=
  DriverQuietLto.afterFinish lto q.allocate q.print (sites v q) (arguments j)
    j.res j.res j.res noCommon h.aliasCall h.aliases h.common h.referenceCall
    h.references h.dynamic h.gnu exe h.script gc

/-- The projected job for this program has exactly the two file loans used
by the calls. Only the result after finish needs the gathered no-COMMON
fact and the executable and GC conditions. -/
theorem onProgram {ω : Type} [SharedTypes.Foreign ω] {i : Between}
    (x : LinkRoutes.Program (stages i ω).types) {ρ F : Type} [bald_resolve_shard_state.Foreign ρ]
    (e : Entry δ ρ) (rest : Res δ) (lists : bald_resolve_shard_state.ShardLists)
    (required : q.elf.dynamic.require_defined.val = [])
    (empty : q.elf.dynamic.defsym_aliases.val = [])
    (exported : aliasIds q.elf.dynamic.defsym_aliases.deref = ok rest.defsym_aliases)
    (gnu : e.args.ld_lld = false)
    (d : core.ops.deref.Deref F (bald_script_sections.Sections (σ := δ)))
    {source : Option F} (absent : source = none)
    (read : core.option.Option.as_deref d source = ok e.args.script)
    (a b : File δ) (files : e.args.files.val = [a,b]) (machine : a.e_machine = 62#u16)
    (left : (v.features a.section_features).val % 2 = 0)
    (right : (v.features b.section_features).val % 2 = 0)
    (projected : Projection (program x) (e.bound rest lists))
    (gc : (program x).settings.gc = false) (noCommon : lists.has_common = false) :
    let job := e.bound rest lists
    Later (install v lto q) job job.res job.res ∧
    post (install v lto q) job job.res = some job.res ∧
    Writes OrdinaryWrite job.res job.res ∧ job.res.has_common = false := by
  have h := pair v lto q e rest lists required empty exported gnu d absent read
    a b files machine left right
  exact ⟨h,routeResult v lto q (e.bound rest lists) h noCommon projected.exe
    (projected.gc.trans gc)⟩

#print axioms onProgram
#print axioms noLayout
#print axioms later
#print axioms pair
#print axioms routeResult
end LinkReference.Equivalence.DriverAliasLater
