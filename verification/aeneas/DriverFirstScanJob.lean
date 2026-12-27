import DriverScanFlagSeedLive
import DriverScanJoinCaller
import FlagWitness
import Batteries.Tactic.OpenPrivate

/-! Control with a real caller in file slot one. Slot zero is a test
provider, with a strong FUNC at symbol one. The old flags are stale. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverFirstScanJob
open DriverScanJoinControls DriverScanFlagSeed DriverScanSeeds DriverGlobalFlagsExtract
open ScanHeardWitness (some_)
open GlobalFlags.Example (rest wanted)
open private symbol from DriverScanFlagSeedLive
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable (v : BaldStage.Parsed World)

def provider := {v.file with
  e_machine := 62#u16, elf32 := false, first_global := 1#usize
  symbols := some_ [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,
    ⟨1#u32,18#u8,0#u8,1#u16,0#u64,0#u64⟩] (by simp)}

def castSym (a : bald_elf_abi.Sym) : bald_reloc.bald_elf_abi.Sym :=
  ⟨a.st_name,a.st_info,a.st_other,a.st_shndx,a.st_value,a.st_size⟩

def copy (u : bald_input_types.ObjectFile (σ := World)) :
    bald_reloc.bald_input_types.ObjectFile (σ := GlobalFlags.Example.World) := by
  constructor
  case data => exact u.data
  case e_machine => exact u.e_machine
  case elf32 => exact u.elf32
  case first_global => exact u.first_global
  case symbols => exact Slice.from (u.symbols.val.map castSym) (by
    rw [List.length_map]; exact u.symbols.property)
  all_goals nothing

def zero := {wanted with «def» := .DeferredUndef}
def func (id : Std.U32) := {wanted with «def» := .Section ⟨id,1#u32⟩, rank := 3#u8}
def maps := alloc.vec.Vec.from [some_ [1#u32],globals] (by simp; scalar_tac)
def walk (id : Std.U32) : Walk GlobalFlags.Example.World where
  files := some_ [copy (provider v),copy v.file] (by simp)
  r := {rest with
    globals := alloc.vec.Vec.from [zero,func id] (by simp; scalar_tac)
    file_globals := maps}
  weak := none
  ahead := true
  dead := fun _ => false

def shared (d : bald_reloc.bald_resolve_types.Global) :
    bald_resolve_types.Global (σ := World) := by
  constructor
  case «def» => exact DriverProductionFlags.definition d.def
  case rank => exact d.rank
  all_goals nothing

def binding : BaldStage.Binding World :=
  ⟨[shared zero,shared (func 0#u32)],[[1#u32],globals.val],fun _ _ => false⟩

def template : Inputs World :=
  let p := inputs v 1#u8 6#u64
  {p with file := 1#u32, pie := true
          common := {p.common with resolution := {p.common.resolution with
            globals := alloc.vec.Vec.from binding.globals (by simp [binding]; scalar_tac)
            file_globals := maps}}
          options := {p.options with files := some_ [provider v,v.file] (by simp)}}

def pair : BaldStage.Program World :=
  {(program v) with files := [⟨provider v,fun _ => []⟩,v], binding := binding}

theorem fits (id) : Fits (walk v id).r.globals.val.length := by
  change Fits 2
  exact ⟨by decide,by scalar_tac⟩

theorem facts (wide : v.file.elf32 = false) :
    JobFacts (walk v 0#u32) binding (template v) := by
  refine ⟨?_,fits _ _,?_,rfl,fun _ _ => rfl,wide,rfl,rfl⟩
  · constructor
    · have eq : (copy v.file).symbols.val.map symbol = v.file.symbols.val := by
        simp only [copy,Slice.from_val]
        rw [List.map_map,show symbol ∘ castSym = id by funext a; rfl,List.map_id]
      simp only [walk,template,some_,Slice.from_val,List.map_cons,List.map_nil,eq]
      rfl
    all_goals rfl
  · simp [NoDSO,binding,shared,DriverProductionFlags.regular,DriverProductionFlags.definition,zero,func]

theorem wrongFile :
    ¬JobFacts (walk v 0#u32) binding {(template v) with file := 0#u32} := by
  intro h
  have bad := congrArg (Option.map Slice.val) h.globals
  change some [1#u32] = some [0#u32,1#u32] at bad
  contradiction

#print axioms facts
#print axioms wrongFile
end LinkReference.Equivalence.DriverFirstScanJob
