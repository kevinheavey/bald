import DriverMapFinish
import DriverExtent

/-! The finish field of DriverProductionCommand.projected and
DriverPcToPlaced.options is (DriverStripParity.state strip paths).job.finish.
Start at openInputs returning those settings. Follow the very same setting
through Stage.inputs and the very same byte array through identification.
The opening and output obligations are only needed for meaning. -/
namespace DriverFinishId
open LinkReference LinkReference.Equivalence DriverGnuDomain SystemLink.Stages
open DriverIdentifyCall DriverNoBuildId DriverNoIdAtFinish DriverStaticOpenFinish

/-- Only the width is consumed by metadata and payload. In particular a
requested zero-length ID is still a request. -/
def widths {α : Type} (finish : α → LinkFinish.Options) (s : α) : Settings :=
  { buildId := (finish s).buildId.map LinkFinish.BuildId.size }

/-- At the missing descriptor exit of bald-output-build-id::write_build_id,
whole borrows the complete slice. Model the optional record_written arguments
with arbitrary digest computation. Keep the descriptor arm distinct. -/
inductive Action (α : Type) where
  | whole (recorded : Option (UInt64 × α))
  | descriptor (atByte : Nat) (bytes : ByteArray)

def decision {α : Type} (digest : Option (ByteArray → α)) (info : Option Fixed)
    (b : ByteArray) : Action α :=
  match request info with
  | some n => .descriptor n.descriptor n.payload
  | none => .whole (digest.map fun hash => (b.size.toUInt64,hash b))

/-- Only the descriptor arm owns a mutable slice. For every request,
including an out-of-range copy, this split has the existing writer's effect. -/
def Action.apply {α : Type} (b : ByteArray) : Action α → Option ByteArray
  | .whole _ => some b
  | .descriptor p bytes => write_build_id b (some (p,bytes))

theorem effect {α : Type} (digest : Option (ByteArray → α)) (info : Option Fixed)
    (b : ByteArray) : (decision digest info b).apply b = writer info b := by
  unfold decision writer
  cases request info <;> rfl

variable {i : Between} (base : LinkRoutes.Calls i.types) (finish : i.Settings → LinkFinish.Options)
  (bytes : i.Settings → Nat → ByteArray)
  {fs : CoreLink.Files} {strip : Bool} {paths : List String}
  {x : LinkRoutes.Program i.types} {s : i.Settings} {us : i.Inputs}

local notation "driver" => install base (payload (widths finish) bytes)
local notation "args" => argv strip paths

/-- No consistency assumption on the selected program. Its setting comes
from the successful open on this disk, before binding and liveness. -/
theorem selected (opened : base.openInputs fs args = some (s,us))
    (chosen : (driven base).select fs args = some x) : x.settings = s := by
  change LinkRoutes.Stage.inputs _ _ _ = _ at chosen
  unfold LinkRoutes.Stage.inputs at chosen
  rw [opened] at chosen
  obtain ⟨_,same,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  cases same
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp chosen
  cases chosen
  rfl

/-- Trace both filters, the note offset decision and the actual writer
on the returned image, even without a readable ELF file. The Linux
snapshot guard requires metadata independently of its size threshold. -/
theorem written {t l b}
    (opened : base.openInputs fs args = some (s,us))
    (config : finish s = (DriverStripParity.state strip paths).job.finish)
    (chosen : (driven driver).select fs args = some x)
    (made : (driven driver).write x t l = some b)
    (table) (place : Nat → Fixed) (eligible : Fixed → Bool)
    {α : Type} (digest : Option (ByteArray → α)) :
    let info := metadata (widths finish x.settings) table place
    LinkRoutes.Stage.extent base x l.1 l.2 = some b.size ∧
    (finish x.settings).buildId = none ∧ info = none ∧ info.any eligible = false ∧
    request info = none ∧
    decision digest info b = .whole (digest.map fun hash => (b.size.toUInt64,hash b)) ∧
    writer info b = some b ∧ Unchanged info b ∧
    (driver).identify x.settings b = writer info b ∧
    (driven driver).finish x l b = some b := by
  have off : (finish x.settings).buildId = none := by
    rw [selected base opened chosen,config]
    rfl
  have width : (widths finish x.settings).buildId = none := by
    simp only [widths,off,Option.map_none]
  have absent := (DriverNoIdAtFinish.absent _ table place).mpr (.inl width)
  have last : (driver).identify x.settings b = some b := by
    change call ((widths finish x.settings).buildId.map (bytes x.settings)) b = _
    rw [width]; rfl
  have whole : decision digest (metadata (widths finish x.settings) table place) b =
      .whole (digest.map fun hash => (b.size.toUInt64,hash b)) := by rw [absent]; rfl
  have preserved := (effect digest (metadata (widths finish x.settings) table place) b).symm
  rw [whole] at preserved
  dsimp only
  refine ⟨DriverExtent.written (t := t) made,off,absent,?_,?_,whole,preserved,?_,
    last.trans preserved.symm,last⟩
  all_goals rw [absent]
  · rfl
  · rfl
  · exact ⟨rfl,unchanged rfl b⟩

/-- The stripped PC32 instance is strip=true, paths=["a.o","b.o"].
No Settings.ClaimFor, read, sized, width agreement or finish success
premise. StaticWrite bounds the length passed to record_written. -/
theorem link
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : m.invocation = inv) (fields : StaticWrite driver m) (owes : OutputOwes driver m)
    {p extra kept t l b} (member : Domain fs args)
    (opened : base.openInputs fs args = some (s,us))
    (config : finish s = (DriverStripParity.state strip paths).job.finish)
    (chosen : (driven driver).select fs args = some x)
    (ready : Ready (driven driver) m fs args p extra kept x t l)
    (made : (driven driver).write x t l = some b)
    (table) (place : Nat → Fixed) :
    let info := metadata (widths finish x.settings) table place
    info = none ∧ LinkRoutes.Stage.extent base x l.1 l.2 = some b.size ∧
    b.size.toUInt64.toNat = b.size ∧ (driven driver).finish x l b = some b ∧
    LinkRoutes.Stage.link driver fs args = some b ∧ SystemLink.Meaning.Means p b ∧ Shows p b := by
  obtain ⟨extent,off,absent,_⟩ := written base finish bytes opened config chosen made
    table place (fun _ => true) (α := Unit) none
  have bound := fields.extent _ _ _ _ _ _ _ _ _ ready extent
  have small : b.size < 2^64 := by unfold Relr.Mapping.limit at bound; omega
  have exactSize : b.size.toUInt64.toNat = b.size := by
    change b.size % 2^64 = b.size
    exact Nat.mod_eq_of_lt small
  have asked := ready.chose.linked.2.1
  rw [gnu] at asked
  have same : (widths finish x.settings).buildId = p.options.buildId := by
    simp only [widths,off,Option.map_none]
    exact (DriverBuildIdPair.selected member asked []).symm
  obtain ⟨last,result,_,means,right⟩ := DriverMapFinish.link (widths finish) bytes
    (fun _ => rfl) gnu fields owes member same chosen ready made
  exact ⟨absent,extent,exactSize,last,result,means,right⟩

#print axioms effect
#print axioms selected
#print axioms written
#print axioms link
end DriverFinishId
