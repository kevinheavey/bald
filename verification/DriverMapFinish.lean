import DriverBuildIdPair

/-! Compare the observable return of the original Calls with the static
replay on one parsed GNU job. Identification is the last driver operation.
The comparison does not change how any other job is finished. -/
namespace DriverMapFinish
open LinkReference.Equivalence LinkRoutes SystemLink.Stages
open SystemLink.Meaning (Means Selection)
open DriverGnuDomain DriverStaticOpenFinish DriverIdentifyCall DriverNoIdAtFinish

variable {i : Between} {c : Calls i.types} {fs : CoreLink.Files} {args : List String}
  {x : Program i.types}

/-- The terminal hint uses classical choice over a predicate indexed by
the entire call record. Transport all rounds before comparing the choices. -/
theorem last (c : Calls i.types) (x : Program i.types) :
    Stage.last (disabled c) x = Stage.last c x := by
  have eq : Stage.Last (disabled c) x = Stage.Last c x := by
    funext h
    apply propext
    constructor
    all_goals
      rintro ⟨round,stop⟩
      refine ⟨?_,stop⟩
      clear stop
      induction round with
      | first => exact .first
      | next _ addr step ih => exact .next ih addr step
  classical
  exact congrArg (fun P : i.types.Hints → Prop => if e : ∃ h, P h then e.choose else c.first) eq

/-- Even a failing scan, placement or write has the same observable result
on both sides. Only a successful write reaches the original identify call. -/
theorem afterSelect (chosen : (driven c).select fs args = some x) :
    Stage.link c fs args = (Stage.link (disabled c) fs args).bind (c.identify x.settings) := by
  have same : (driven (disabled c)).select fs args = some x := chosen
  rw [← driven_link,← driven_link]
  simp only [Pipeline.link,chosen,same,Option.bind_eq_bind,Option.bind_some,Option.bind_assoc]
  simp only [driven,Stage.arrange,Stage.assign,last]
  rfl

/-- The call implementation and the correspondence of selected settings
are separate from the job's build-ID choice. Neither requires a successful
finish. The domain proof supplies the choice for this selection. -/
theorem compare (options : i.Settings → Settings) (bytes : i.Settings → Nat → ByteArray)
    (implementation : ∀ s, c.identify s = call (payload options bytes s))
    {p : Selection} (member : Domain fs args) (asked : AsksSystemFor inv fs args p)
    (width : (options x.settings).buildId = p.options.buildId)
    (chosen : (driven c).select fs args = some x) :
    (∀ b, c.identify x.settings b = some b) ∧
    Stage.link c fs args = Stage.link (disabled c) fs args := by
  have off := width.trans (DriverBuildIdPair.selected member asked [])
  have identity : c.identify x.settings = some := by
    rw [implementation]
    change call ((options x.settings).buildId.map (bytes x.settings)) = some
    rw [off]
    rfl
  refine ⟨fun b => congrFun identity b,?_⟩
  rw [afterSelect chosen,identity]
  cases Stage.link (disabled c) fs args <;> rfl

/-- Static opening and all output obligations stay on the original Calls.
The resulting bytes themselves witness Means, including the unloaded tail. -/
theorem link (options : i.Settings → Settings) (bytes : i.Settings → Nat → ByteArray)
    (implementation : ∀ s, c.identify s = call (payload options bytes s))
    {m : Meanings (Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : m.invocation = inv) (fields : StaticWrite c m) (stages : OutputOwes c m)
    {p : Selection} {extra kept t l b} (member : Domain fs args)
    (width : (options x.settings).buildId = p.options.buildId)
    (chosen : (driven c).select fs args = some x)
    (ready : Ready (driven c) m fs args p extra kept x t l)
    (written : (driven c).write x t l = some b) :
    (driven c).finish x l b = some b ∧ Stage.link c fs args = some b ∧
    Stage.link c fs args = Stage.link (disabled c) fs args ∧ Means p b ∧ Shows p b := by
  have asked := ready.chose.linked.2.1
  rw [gnu] at asked
  obtain ⟨finish,equal⟩ := compare options bytes implementation member asked width chosen
  obtain ⟨f,opened⟩ := DriverOpenStatic.opens fields.extent fields.headers
    _ _ _ _ _ _ _ _ _ ready written
  have all := fun stage => allStages stages stage _ _ _ _ _ _ _ _ _ f ready written
    (File.open_bytes opened) opened
  have means : Means p b := ⟨extra,m.places t l,f,ready.chose.allowed,opened,delivered all⟩
  exact ⟨finish b,(DriverFinishTrace.lastCall chosen ready.scanned ready.placed written).trans
    (finish b),equal,means,b,.inl rfl,
    SystemLink.Meaning.Means.tells ready.chose.allowed opened (delivered all) (fields.started ready written)⟩

#print axioms last
#print axioms afterSelect
#print axioms compare
#print axioms link
end DriverMapFinish
