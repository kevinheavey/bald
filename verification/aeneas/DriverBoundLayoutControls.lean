import Batteries.Tactic.OpenPrivate
import DriverBoundLayoutPair
import DriverProductionRefusalControls

/-! Run the serial implementation with two different file-global
maps. Independently exercise a nonempty candidate that is dropped. -/
namespace LinkReference.Equivalence.DriverBoundLayout.Controls
open Aeneas Aeneas.Std Result bald_undefined_diagnose DriverProductionRefusal
open private DriverProductionRefusal.Controls.job from DriverProductionRefusalControls
open UndefinedCandidatesCases (object)
local instance : SharedTypes.Foreign Unit := SharedTypes.units Unit

private def names : Names Unit Unit := fun _ => ()
private def failure : Observation anyhow.Error → Unit := fun _ => ()

private def zero : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
private def sym := { zero with st_info := 16#u8, st_shndx := 1#u16 }
private def sh (kind : Std.U32) (flags size : Std.U64) : bald_elf_abi.Shdr :=
  ⟨0#u32,kind,flags,0#u64,0#u64,size,0#u32,0#u32,1#u64,0#u64⟩
private def emptyHeader := sh 0#u32 0#u64 0#u64
private def dataHeader := sh 1#u32 3#u64 1#u64
private def bssHeader := sh 8#u32 3#u64 0#u64
private def caller := { object with
  sections := Slice.from [emptyHeader,sh 1#u32 6#u64 8#u64,sh 4#u32 64#u64 24#u64,
    dataHeader,bssHeader] (by scalar_tac)
  symbols := Slice.from [zero,sym,{sym with st_shndx := 0#u16}] (by scalar_tac) }
private def provider := { object with
  sections := Slice.from [emptyHeader,sh 1#u32 6#u64 1#u64,dataHeader,bssHeader] (by scalar_tac)
  symbols := Slice.from [zero,sym] (by scalar_tac) }

private def home (f : Std.U32) :=
  { UndefinedCandidatesCases.global 3#u8 3#u32 with «def» := .Section ⟨f,1#u32⟩ }

private def pair (id : Std.U32) : Job Unit :=
  let seed := DriverProductionRefusal.Controls.job false false
  { seed with
    args := { seed.args with gc_sections := false
                             discarded := Slice.from [none,none] (by scalar_tac)
                             files := Slice.from [caller,provider] (by scalar_tac) }
    res := { seed.res with
      globals := alloc.vec.Vec.from [home 1#u32,home 0#u32] (by scalar_tac)
      file_globals := alloc.vec.Vec.from
        [Slice.from [1#u32,id] (by scalar_tac),Slice.from [0#u32] (by scalar_tac)] (by scalar_tac) } }

private def good := pair 0#u32
private def staleRow := pair 1#u32

theorem runs : handoff failure [0,1] good = .ok (good,[0,1]) :=
  ready failure _ ⟨fun _ _ _ _ => rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem selected :
    owner (project names good) 0 1 = some (.Section ⟨1#u32,1#u32⟩) ∧
    owner (project names good) 0 1 ≠ some (.Section ⟨0#u32,1#u32⟩) := by
  obtain ⟨_,_,f,_,wrong⟩ := owners names runs (entry := 1#u32) (target := 0#u32)
    (a := home 0#u32) (b := home 1#u32) rfl rfl rfl rfl rfl
  exact ⟨f,wrong⟩

theorem rejects :
    handoff failure [0,1] good ≠ .ok (staleRow,[0,1]) ∧
    handoff failure [0,1] good ≠ .ok (good,[1,0]) := by
  constructor
  · apply stale (f := 0) (s := 1)
    change some (1#u32) ≠ some (0#u32)
    decide
  · intro replaced
    have eq := (fields names replaced).2.1
    change [1,0] = [0,1] at eq
    contradiction

/-- An actual write, not just the empty-candidate shortcut. A discarded
reference adds global zero to the dynamic list without replacing its row. -/
private def changed : Bool :=
  let j := DriverProductionRefusal.Controls.job true false
  match j.call.match with
  | .ok (.Ok (),after,back) =>
    decide (j.res.strong_dynamic_references.val = [] ∧
      after.strong_dynamic_references.val = [0#u32] ∧
      (project names {j with res := after}).files = [[0#u32]] ∧
      (back staleRow.res).file_globals.val.map (·.val) = [[1#u32,1#u32],[0#u32]])
  | _ => false

#guard changed
#print axioms runs
#print axioms selected
#print axioms rejects
end LinkReference.Equivalence.DriverBoundLayout.Controls
