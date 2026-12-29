import DriverFinishId
import DriverProductionRoot

/-! Stop at the command result of the eager front. No separate expansion,
openInputs or settings agreement for the selected program is required. -/
namespace DriverFinishId.Production
open LinkReference LinkReference.Equivalence DriverProductionRoot DriverGnuDomain
open DriverStaticOpenFinish DriverIdentifyCall DriverNoIdAtFinish DriverNoBuildId

variable {T : LinkRoutes.Types} (front : Front T) (tail : LinkRoutes.Calls T)
  (finish : T.Settings → LinkFinish.Options)
  (pack : LinkFinish.Options → T.Settings)
  (project : ∀ f, finish (pack f) = f)
  {fs : CoreLink.Files} {x : Program T}

local notation "base" => calls front tail
local notation "pcPaths" => ["a.o","b.o"]
local notation "args" => argv true pcPaths
def pcFinish := (DriverStripParity.state true pcPaths).job.finish
include project

/-- For BaldStage.Settings use the record update of projected true pcPaths
at finish for pack. Projection must work for every option, even a live ID.
This lemma also applies before specializing the caller's identify field. -/
theorem selected
    (cmd : front.command fs args = some (pack pcFinish,pcPaths))
    (chosen : (driven (i := between T) base).select fs args = some x) :
    (finish x.settings).strip = .all ∧ (finish x.settings).buildId = none ∧
    ∃ us, (base).openInputs fs args = some (pack pcFinish,us) := by
  cases batch : expand front fs (pack pcFinish) pcPaths with
  | none =>
    change LinkRoutes.Stage.inputs base fs args = some x at chosen
    unfold LinkRoutes.Stage.inputs at chosen
    rw [opened front tail cmd,batch] at chosen
    cases chosen
  | some us =>
    have first : (base).openInputs fs args = some (pack pcFinish,us) := by
      rw [opened front tail cmd,batch]; rfl
    rw [DriverFinishId.selected (i := between T) base (strip := true) (paths := pcPaths)
      first chosen,project]
    exact ⟨rfl,rfl,us,first⟩

variable (bytes : T.Settings → Nat → ByteArray)
local notation "driver" => install (i := between T) base (payload (widths finish) bytes)

/-- Independent of header validity and output meaning. Recover the extent
from the actual write, even on a disk with unrelated files or when the
digest recorder runs. No unstripped job or alternate writer is invoked. -/
theorem returned {t l b}
    (cmd : front.command fs args = some (pack pcFinish,pcPaths))
    (chosen : (driven driver).select fs args = some x)
    (scanned : (driven driver).scan x = some t)
    (placed : (driven driver).place x t = some l)
    (made : (driven driver).write x t l = some b)
    (table) (place : Nat → Fixed) {α : Type} (hash : ByteArray → α) :
    let info := metadata (widths finish x.settings) table place
    (finish x.settings).strip = .all ∧ (finish x.settings).buildId = none ∧
    LinkRoutes.Stage.extent tail (program x) l.1 l.2 = some b.size ∧
    info = none ∧ decision (some hash) info b = .whole (some (b.size.toUInt64,hash b)) ∧
    writer info b = some b ∧ (driven driver).finish x l b = some b ∧
    LinkRoutes.Stage.link driver fs args = some b := by
  obtain ⟨strip,off,_,first⟩ := selected front tail finish pack project cmd chosen
  obtain ⟨size,_,absent,_,_,whole,write,_,_,last⟩ :=
    DriverFinishId.written (i := between T) base finish bytes (strip := true) (paths := pcPaths)
      first (project pcFinish) chosen made table place (fun _ => true) (some hash)
  exact ⟨strip,off,size,absent,whole,write,last,
    (DriverFinishTrace.lastCall chosen scanned placed made).trans last⟩

/-- The same eager selection at the boundary of DriverBuildIdPair.link.
The identity decision needs no witness from the settings parser. -/
theorem link
    {m : Meanings (Program T) T.Slots (T.Sections × T.Addresses)}
    (gnu : m.invocation = inv) (fields : StaticWrite driver m) (owes : OutputOwes driver m)
    {p extra kept t l b} (member : Domain fs args)
    (cmd : front.command fs args = some (pack pcFinish,pcPaths))
    (chosen : (driven driver).select fs args = some x)
    (ready : Ready (driven driver) m fs args p extra kept x t l)
    (made : (driven driver).write x t l = some b)
    (table) (place : Nat → Fixed) :
    metadata (widths finish x.settings) table place = none ∧
    LinkRoutes.Stage.extent tail (program x) l.1 l.2 = some b.size ∧
    b.size.toUInt64.toNat = b.size ∧ (driven driver).finish x l b = some b ∧
    LinkRoutes.Stage.link driver fs args = some b ∧ SystemLink.Meaning.Means p b ∧ Shows p b := by
  obtain ⟨_,_,_,first⟩ := selected front tail finish pack project cmd chosen
  exact DriverFinishId.link (i := between T) base finish bytes gnu fields owes member first
    (project pcFinish) chosen ready made table place

#print axioms selected
#print axioms returned
#print axioms link
end DriverFinishId.Production
