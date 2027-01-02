import DriverRefusalJobNative
import DriverQuietRequiredControls
import DriverRefusalJoinedControls
import Batteries.Tactic.OpenPrivate

/-! Exercise the same two-object diagnostic used by Joined, with the
no-GC route and the installed required-symbol policy. Mutate only the
stage view while the measured Rust objects stay fixed. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
namespace LinkReference.Equivalence.DriverRefusalJob.Controls
open DriverProductionRefusal DriverRefusalJoined.Controls
open private trial from DriverRefusalJoinedControls
open private elf from DriverQuietRequiredControls
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def sample := trial false false

private def route : DriverDiagnoseJoin.Path Unit where
  base := instCallsUnit_driverRefusalJoinedControls
  policy := DriverQuietRequired.Controls.policy
  elf := elf
  dsos := Slice.new _
  allocate := true
  print := false
  finish := ⟨id,id,id⟩
  sites := ⟨fun _ => some,fun _ => some,
    fun _ shared script r => match shared,script with
      | false,some none => some r
      | _,_ => none,
    fun _ => some,fun _ mask _ => if mask.isNone then some () else none⟩

private def site : Caller Unit :=
  ⟨route,sample.diagnostics,false,false,false,none,⟨sample.args.discarded⟩,
    sample.args.files,.Default,.Fail,Slice.new _,false,false,false,.Keep⟩

private theorem prior : Before site sample.res sample.res sample.res :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,fun _ g h => ⟨g,h,.inl rfl⟩⟩,fun _ => rfl,
    rfl,⟨rfl,rfl,fun _ g h => ⟨g,h,.inl rfl⟩⟩,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

local instance (priority := high) stageWorld : SharedTypes.Foreign Unit := SharedTypes.units Unit

private def parsed (o : bald_input_types.ObjectFile (σ := Unit)) : BaldStage.Parsed Unit := by
  refine ⟨?_,fun _ => []⟩
  constructor
  case data => exact o.data
  case first_global => exact o.first_global
  case e_machine => exact o.e_machine
  case symbols =>
    exact Slice.from (o.symbols.val.map fun s =>
      ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩) (by simp)
  case sections =>
    exact Slice.from (o.sections.val.map fun s =>
      ⟨s.sh_name,s.sh_type,s.sh_flags,s.sh_addr,s.sh_offset,s.sh_size,s.sh_link,s.sh_info,
        s.sh_addralign,s.sh_entsize⟩) (by simp)
  case comdat_offsets => exact o.comdat_offsets
  case origin => exact ⟨0#u32,0#u32,0#u32⟩
  case relas => exact ⟨Slice.new _,Slice.new _,false,Slice.new _⟩
  all_goals first
    | exact false
    | exact Slice.new _
    | exact none
    | exact ()
    | exact 0#u32
    | exact 0#u64
    | exact 0#usize

private def program : BaldStage.Program Unit :=
  let globals := sample.res.globals.val.map fun g =>
    (⟨(),g.strong,.WeakUndef,g.rank,g.undef_type,g.visibility,g.tls,.None,false,false,0#u8⟩ :
      SharedTypes.bald_resolve_types.Global (σ := Unit))
  ⟨⟨LinkReserved.ascii "_start",[],[],false,false,{},["a.o","b.o"]⟩,
   sample.args.files.val.map parsed,
   ⟨globals,[[0#u32,1#u32],[2#u32]],fun _ _ => false⟩,fun _ _ => true⟩

private def swapped := { program with files := program.files.reverse }
private def changed := { program with binding :=
  { program.binding with files := [[0#u32,2#u32],[2#u32]] } }

theorem picked : pick site sample.res program = some (site.job sample.res) := by
  have ran := (measured prior).2.2.2.2.2
  change site.measure false sample.res = _ at ran
  simp only [pick,show program.settings.gc = false from rfl,
    show site.enabled = false from rfl,ran]
  rfl

theorem rejected :
    pick site sample.res swapped = none ∧ pick site sample.res changed = none := by
  have ran := (measured prior).2.2.2.2.2
  change site.measure false sample.res = _ at ran
  constructor
  · simp only [pick,show swapped.settings.gc = false from rfl,show site.enabled = false from rfl,ran]
    rfl
  · simp only [pick,show changed.settings.gc = false from rfl,show site.enabled = false from rfl,ran]
    rfl

private def answer (p : BaldStage.Program Unit) : Option Bool := do
  let j ← pick site sample.res p
  match (@Job.call Unit _ route.installed j).match with
  | .ok (.Err _,_,_) => some true
  | .ok (.Ok _,_,_) => some false
  | _ => none

#guard answer program == some true
#guard answer swapped == none
#guard answer changed == none
-- Both the success and outside handlers return ok. Only the native
-- Rust Err arm can produce the observed error here.
#guard (match @diagnose Unit Unit Unit Unit _ route.installed (fun _ => site)
    (fun _ => sample.res) (fun _ _ _ => ()) (fun _ _ => .ok ()) () () with
  | .error () => true
  | _ => false)

#print axioms picked
#print axioms rejected
end LinkReference.Equivalence.DriverRefusalJob.Controls
