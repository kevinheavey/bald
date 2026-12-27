import DriverEntryPair
import DriverBuildIdPair

/-! The entry condition belongs to the layout stage. Recover its address
from the opened write and carry it through the selected job's last call. -/
namespace DriverPairFinish
open LinkReference LinkReference.Equivalence SystemLink.Stages SystemLink.Meaning
open DriverIdentifyCall DriverNoIdAtFinish DriverStaticOpenFinish DriverEntryPair

variable {i : Between} (base : LinkRoutes.Calls i.types) (options : i.Settings → Settings)
  (bytes : i.Settings → Nat → ByteArray)
  {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}

local notation "driver" => install base (payload options bytes)

/-- Neither a returned image nor a placement of the start section is
assumed. The same opened file witnesses the entry test before and after
finish, because this particular parsed job has no build ID. -/
theorem link (gnu : m.invocation = DriverGnuDomain.inv)
    (fields : StaticWrite driver m) (owes : OutputOwes driver m)
    {read sized} (parser : Settings.ClaimFor m.invocation read sized)
    {files args p extra kept t l b} {x : LinkRoutes.Program i.types}
    (member : DriverGnuDomain.Domain files args)
    (fits : sized files args) (ran : read files args = some (options x.settings))
    (chosen : (driven driver).select files args = some x)
    (ready : Ready (driven driver) m files args p extra kept x t l)
    (written : (driven driver).write x t l = some b)
    {k g j n off₀} (start : Start (p.grown extra) k g j n off₀) :
    (driver).identify x.settings b = some b ∧
    (driven driver).finish x l b = some b ∧
    LinkRoutes.Stage.link driver files args = some b ∧ Shows p b ∧
    ∃ f a, File.open b (m.places t l).startup = .ok f ∧ f.bytes = b ∧
      (Case.mk (p.grown extra) (m.places t l) f).enters = true ∧
      (m.places t l).base[(g,n)]? = some a ∧
      Relr.Elf.number b 24 8 = a + off₀ ∧ f.view.start = a + off₀ := by
  obtain ⟨_,parsed,_,_,off⟩ := DriverBuildIdPair.interpreted member
  rw [← gnu] at parsed
  obtain ⟨_,identified,finished,result,right⟩ := DriverFinishTrace.link base options bytes
    fields owes parser parsed off fits ran chosen ready written
  obtain ⟨f,opened⟩ := DriverOpenStatic.opens fields.extent fields.headers
    _ _ _ _ _ _ _ _ _ ready written
  have same := File.open_bytes opened
  have layout := allStages owes .layout _ _ _ _ _ _ _ _ _ f ready written same opened
  let c := Case.mk (p.grown extra) (m.places t l) f
  have enters : c.enters = true :=
    layout ("entry point",c.enters) (List.mem_of_getElem? (i := 4) rfl) rfl
  have address := (decoded start (w := m.places t l) opened).mp enters
  cases h : (m.places t l).base[(g,n)]? with
  | none => rw [h] at address; contradiction
  | some a =>
    have num := (DriverEntryPair.placed start (w := m.places t l) opened h).mp enters
    exact ⟨identified,finished,result,right,f,a,opened,same,enters,rfl,num,
      (DriverEntrySymbol.opened opened).2.trans num⟩

#print axioms link
end DriverPairFinish
