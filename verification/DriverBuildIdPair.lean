import DriverStripParity
import DriverFinishTrace

/-! No build-ID allocation on the raw static ld.bfd domain. Both strip
choices use the same proof. The file checks do not require a successful
link, and the finish argument does not inspect the writer's bytes. -/
namespace DriverBuildIdPair
open LinkReference LinkReference.Equivalence DriverGnuDomain
open CoreLink (Snapshot)
open SystemLink.Stages DriverIdentifyCall DriverNoBuildId

variable {fs : CoreLink.Files} {args : List String}

/-- Even before opening the inputs, the driver has a definite answer. -/
theorem interpreted (member : Domain fs args) :
    ∃ s : Command.State, (inv.interpret args : Snapshot _).run fs = .ok s ∧
      s.job.fixed = true ∧ s.job.kind = .executable ∧ s.job.finish.buildId = none := by
  obtain ⟨strip,paths,rfl,rest⟩ := member
  rw [DriverStripParity.parsed (disk := fs) (strip := strip) (paths := paths)
    ⟨strip,paths,rfl,rest⟩]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem disabledJob {j} (member : Domain fs args) (hands : HandsFor inv fs args j) :
    j.finish.buildId = none := by
  obtain ⟨s,ran,_,_,off⟩ := interpreted member
  obtain ⟨_,_,parsed,_,_,_,_⟩ := hands
  cases Except.ok.inj (parsed.symm.trans ran)
  exact off

/-- No settings contract is needed on the reference side. Follow the
actual opened job through name settlement and trimming, even if trim
gathers inputs again. Growing the selection changes only the atoms. -/
theorem selected {p} (member : Domain fs args) (asks : AsksSystemFor inv fs args p)
    (extra) : (p.grown extra).options.buildId = none := by
  obtain ⟨hands,opened,program,_,_⟩ := asks
  unfold System.program at program
  obtain ⟨⟨_,_,_⟩,again,program⟩ := System.snap_ok.mp program
  cases opened.symm.trans again
  obtain ⟨own,informed,program⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp program)
  obtain ⟨⟨fate,index⟩,ok,program⟩ := CoreLink.bind_ok.mp program
  obtain ⟨⟨last,atoms⟩,trim,program⟩ := CoreLink.bind_ok.mp program
  cases program
  obtain ⟨_,_,trimmed⟩ := SystemLink.trim_exact trim
  change last.options.buildId = none
  rw [trimmed.options,settled ok,parsed opened informed,disabledJob member hands]
  rfl

/-- Specialize the argument-stage interface at any successful opening.
The layout projection and the two writer models agree on the original
array without any hypothesis about a note, script, offset or directory. -/
theorem layoutFinish {j src o inputs own fate index read sized s}
    (member : Domain fs args) (parser : Settings.ClaimFor inv read sized)
    (fits : sized fs args) (hands : HandsFor inv fs args j) (ran : read fs args = some s)
    (opened : (System.opened j : Snapshot _).run fs = .ok (src,o,inputs))
    (informed : System.informed j o inputs = .ok own) (machine : own.machine = .x86)
    (ok : SystemLink.settleNames own inputs = .ok (fate,index))
    (place : Nat → Fixed) (b : ByteArray) :
    s.buildId = none ∧ fate.options.buildId = none ∧
    metadata s fate.table place = none ∧ writer (metadata s fate.table place) b = some b ∧
    Unchanged (metadata s fate.table place) b := by
  have off := disabledJob member hands
  have agree := (parser.sound fs args own _ s fits
    ⟨_,_,_,_,hands,opened,informed,rfl,machine⟩ ran).2
  have noWidth : own.buildId = none := by rw [parsed opened informed,off]; rfl
  have noLayout : fate.options.buildId = none := by rw [settled ok,noWidth]; rfl
  have same := fromParser parser fits hands ran opened informed machine ok place b (.inl off)
  exact ⟨(width agree).trans noWidth,noLayout,by rw [layout agree ok,noLayout]; rfl,
    (writer_eq ..).trans same.2.2.1,same⟩

open DriverNoIdAtFinish in
/-- Selection already suffices for finish. In particular this holds for
every Ready write, without asking for valid headers or a successful scan
to establish the identity of the last call. -/
theorem finish {i : Between}
    (base : LinkRoutes.Calls i.types) (options : i.Settings → Settings)
    (bytes : i.Settings → Nat → ByteArray)
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : m.invocation = inv)
    {read sized} (parser : Settings.ClaimFor inv read sized)
    {p extra kept} {x : LinkRoutes.Program i.types}
    (member : Domain fs args) (fits : sized fs args)
    (ran : read fs args = some (options x.settings))
    (chose : Chose m fs args p extra kept x)
    (l : i.Sections × i.Addresses) (b : ByteArray) (table) (place : Nat → Fixed) :
    let info := metadata (options x.settings) table place
    info = none ∧ Unchanged info b ∧
    (driven (install base (payload options bytes))).finish x l b = some b := by
  have asks := chose.linked.2.1
  rw [gnu] at asks
  have off : (options x.settings).buildId = none :=
    (DriverNoIdAtFinish.selected parser fits asks ran).1.trans (DriverBuildIdPair.selected member asks [])
  have absent := (DriverNoIdAtFinish.absent (options x.settings) table place).mpr (.inl off)
  refine ⟨absent,?_,?_⟩
  · rw [absent]
    exact ⟨rfl,unchanged rfl b⟩
  · change call ((options x.settings).buildId.map (bytes x.settings)) b = some b
    rw [off]; rfl

open DriverStaticOpenFinish DriverNoIdAtFinish in
/-- Discharge the parse and disabled-ID premises of the static suffix
from raw domain membership. Settings may still request IDs elsewhere. -/
theorem link {i : Between}
    (base : LinkRoutes.Calls i.types) (options : i.Settings → Settings)
    (bytes : i.Settings → Nat → ByteArray)
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : m.invocation = inv)
    (fields : StaticWrite (install base (payload options bytes)) m)
    (stages : OutputOwes (install base (payload options bytes)) m)
    {read sized} (parser : Settings.ClaimFor m.invocation read sized)
    {p extra kept t l b} {x : LinkRoutes.Program i.types}
    (member : Domain fs args) (fits : sized fs args)
    (ran : read fs args = some (options x.settings))
    (chosen : (driven (install base (payload options bytes))).select fs args = some x)
    (ready : Ready (driven (install base (payload options bytes))) m fs args p extra kept x t l)
    (written : (driven (install base (payload options bytes))).write x t l = some b)
    (table) (place : Nat → Fixed) :
    let c := install base (payload options bytes)
    metadata (options x.settings) table place = none ∧
    (driven c).finish x l b = some b ∧ LinkRoutes.Stage.link c fs args = some b ∧ Shows p b := by
  obtain ⟨s,parsed,_,_,off⟩ := interpreted member
  rw [← gnu] at parsed
  obtain ⟨absent,_,finish,result,right⟩ := DriverFinishTrace.link base options bytes
    fields stages parser parsed off fits ran chosen ready written
  exact ⟨(DriverNoIdAtFinish.absent ..).mpr (.inl absent),finish,result,right⟩

#print axioms interpreted
#print axioms selected
#print axioms layoutFinish
#print axioms finish
#print axioms link
end DriverBuildIdPair
