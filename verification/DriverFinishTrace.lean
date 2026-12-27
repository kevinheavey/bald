import DriverNoIdAtFinish
import DriverStaticOpenFinish

/-! The last call of a selected static link. The parser contract and the
absence of a build ID are needed only at the command being linked. -/
namespace DriverFinishTrace
open LinkReference LinkReference.Equivalence SystemLink.Stages SystemLink.Meaning
open DriverIdentifyCall DriverNoIdAtFinish DriverStaticOpenFinish

variable {i : Between} {c : LinkRoutes.Calls i.types}
  {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}

/-- After this write there is exactly one remaining call, including when
it fails. Neither a successful link nor a finish frame is assumed. -/
theorem lastCall {files args x t l b}
    (chosen : (driven c).select files args = some x)
    (scanned : (driven c).scan x = some t)
    (placed : (driven c).place x t = some l)
    (written : (driven c).write x t l = some b) :
    LinkRoutes.Stage.link c files args = c.identify x.settings b := by
  rw [← driven_link]
  simp only [Pipeline.link,chosen,Option.bind_eq_bind,Option.bind_some,scanned,
    placed,written]
  rfl

/-- Restrict the evidence to this setting, leaving every call unchanged.
In particular another setting can still request an ID on the same image. -/
private theorem atSetting {x : LinkRoutes.Program i.types}
    (staticWrite : StaticWrite c m) (owes : OutputOwes c m)
    (off : ∀ image, c.identify x.settings image = some image)
    {files args p extra kept t l b}
    (ready : Ready (driven c) m files args p extra kept x t l)
    (written : (driven c).write x t l = some b) :
    (driven c).finish x l b = some b ∧ Shows p b := by
  let localM := { m with knows := fun y q k => m.knows y q k ∧ y.settings = x.settings }
  have forget : ∀ {fs argv q more k y u a},
      Ready (driven c) localM fs argv q more k y u a →
      Ready (driven c) m fs argv q more k y u a :=
    fun r => ⟨⟨r.chose.linked,r.chose.allowed,r.chose.knows.1⟩,r.scanned,r.enough,r.placed⟩
  have fields : StaticWrite c localM := {
    extent _ _ _ _ _ _ _ _ _ r := staticWrite.extent _ _ _ _ _ _ _ _ _ (forget r)
    headers _ _ _ _ _ _ _ _ _ _ _ r := staticWrite.headers _ _ _ _ _ _ _ _ _ _ _ (forget r) }
  have stages : OutputOwes c localM := by
    intro stage sel slots _ _ _ _ _ _ _ _ _ _ r
    exact owes stage sel slots _ _ _ _ _ _ _ _ _ _ (forget r)
  have inputs : FinishInputs (fun _ _ _ => none) c localM := by
    intro _ _ _ _ _ y _ _ image r _
    rw [r.chose.knows.2]
    exact ⟨off image,True.intro⟩
  have here : Ready (driven c) localM files args p extra kept x t l :=
    ⟨⟨ready.chose.linked,ready.chose.allowed,ready.chose.knows,rfl⟩,
      ready.scanned,ready.enough,ready.placed⟩
  obtain ⟨finish,_,right⟩ := shows fields inputs stages here written
  exact ⟨finish,right⟩

variable (base : LinkRoutes.Calls i.types) (options : i.Settings → Settings)
  (bytes : i.Settings → Nat → ByteArray)

local notation "driver" => install base (payload options bytes)

/-- The parsed job, selected program, settings, write and final result all
belong to one run. The settings projection may enable IDs elsewhere.
No assumption about other jobs, note directories or offsets. -/
theorem link (staticWrite : StaticWrite driver m) (owes : OutputOwes driver m)
    {read sized} (parser : Settings.ClaimFor m.invocation read sized)
    {files args p extra kept t l b} {x : LinkRoutes.Program i.types} {state : Command.State}
    (parsed : (m.invocation.interpret args : CoreLink.Snapshot _).run files = .ok state)
    (off : state.job.finish.buildId = none)
    (fits : sized files args) (ran : read files args = some (options x.settings))
    (chosen : (driven driver).select files args = some x)
    (ready : Ready (driven driver) m files args p extra kept x t l)
    (written : (driven driver).write x t l = some b) :
    (options x.settings).buildId = none ∧ (driver).identify x.settings b = some b ∧
    (driven driver).finish x l b = some b ∧ LinkRoutes.Stage.link driver files args = some b ∧
    Shows p b := by
  obtain ⟨same,_,⟨_,_,interpreted,_,_,_,_⟩,width⟩ :=
    selected parser fits ready.chose.linked.2.1 ran
  cases Except.ok.inj (interpreted.symm.trans parsed)
  rw [off] at width
  have absent : (options x.settings).buildId = none := same.trans width
  have identity : ∀ image, (driver).identify x.settings image = some image := by
    intro image
    change call ((options x.settings).buildId.map (bytes x.settings)) image = some image
    rw [absent]
    rfl
  obtain ⟨finish,right⟩ := atSetting staticWrite owes identity ready written
  exact ⟨absent,identity b,finish,(lastCall chosen ready.scanned ready.placed written).trans (identity b),right⟩

#print axioms lastCall
#print axioms link
end DriverFinishTrace
