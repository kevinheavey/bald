import Batteries.Tactic.OpenPrivate
import DriverDiagClosedGate
import DriverProductionRefusalControls
import SymbolStepCases

/-! Run the one-name shard and project its output into the serial caller.
The two inputs have the same nonlocal symbol index and spelling. Only
the caller has a relocation. The foreign reader supplies a decoded RELA. -/
namespace LinkReference.Equivalence.DriverDiagClosed.Controls
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal UndefinedCandidatesCases
open bald_undefined_collect.candidates (undefined_candidates)

private def list {α} (xs : List α) (h : xs.length ≤ 100 := by simp) :=
  SymbolStepCases.list xs h

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def pc : bald_elf_abi.Rela := ⟨4#u64,0x100000002#u64,(-4)#i64⟩
private def records := list [pc]

local instance : Calls Unit := { (inferInstance : Calls Unit) with
  function27 := fun r => ok ⟨BitVec.ofNat 32 (r.r_info.val / 2^32)⟩
  function40 := fun _ _ => ok DriverDiagLive.textName
  function43 := fun o s => ok (.Ok (.Full
    (if o.alloc_rela_count.val = 1 ∧ s.val = 1 then records else Slice.new _))) }

private def file (caller defined_ weak : Bool) :=
  let sym := { SymbolStepCases.symbol (if weak then 0x20#u8 else 0x10#u8) with
    st_shndx := if defined_ then 1#u16 else 0#u16 }
  { SymbolStepCases.file 0#u32 sym with
    origin := ⟨0#u32,0#u32,0#u32⟩
    first_global := 1#usize
    symbols := list [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,sym]
    strtab := list [0#u8,102#u8,0#u8]
    sections := list [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
      ⟨0#u32,1#u32,6#u64,0#u64,0#u64,32#u64,0#u32,0#u32,16#u64,0#u64⟩]
    alloc_rela_count := if caller then 1#usize else 0#usize }

private def obj (f : bald_resolve_walk.bald_input_types.ObjectFile (σ := Unit)) :=
  { object with
    first_global := f.first_global, strtab := f.strtab, alloc_rela_count := f.alloc_rela_count
    symbols := Slice.from (f.symbols.val.map fun (s : bald_resolve_walk.bald_elf_abi.Sym) =>
      ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩) (by scalar_tac)
    sections := Slice.from (f.sections.val.map fun (s : bald_resolve_walk.bald_elf_abi.Shdr) =>
      ⟨s.sh_name,s.sh_type,s.sh_flags,s.sh_addr,s.sh_offset,s.sh_size,s.sh_link,s.sh_info,
        s.sh_addralign,s.sh_entsize⟩) (by scalar_tac) }

private abbrev G := bald_resolve_types.Global (σ := Unit)
open private resolution from DriverProductionRefusalControls in
private def job (provider weak dead : Bool) (g : G) : Job Unit :=
  let names := list [0#u32]
  let mask (drop : Bool) := some (alloc.vec.Vec.from [false,drop] (by scalar_tac))
  ⟨(),{ resolution false with
    globals := alloc.vec.Vec.from [g] (by scalar_tac)
    file_globals := alloc.vec.Vec.from [names,names] (by scalar_tac) },
    ⟨true,false,false,none,list [mask dead,mask false],
      list [obj (file true false weak),obj (file false provider (!provider))],
      .Default,.Fail,Slice.new _,Slice.new _,false,false,false,.Keep⟩⟩

private def home : G := { global 3#u8 3#u32 with «def» := .Section ⟨1#u32,1#u32⟩ }

/-- The actual successful job has a kept text relocation, symbol 1 in
each file maps to global 0, and its provider is in the second file. -/
theorem site :
    let j := job true false false home
    let caller := obj (file true false false)
    let provider := obj (file false true false)
    j.args.files.val = [caller,provider] ∧
    j.args.discarded.val[0]?.join.map (fun m => m.val[1]?) = some (some false) ∧
    caller.sections.val[1]?.map (·.sh_flags) = some 6#u64 ∧
    bald_input_types.ObjectFile.relas_for caller 1#usize = ok (.Ok (.Full records)) ∧
    pc.r_info.val = 2^32 + 2 ∧ pc.r_addend.val = -4 ∧
    caller.first_global = 1#usize ∧ provider.first_global = 1#usize ∧
    caller.symbols.val[1]?.map (·.st_shndx) = some 0#u16 ∧
    provider.symbols.val[1]?.map (·.st_shndx) = some 1#u16 ∧
    j.res.file_globals.val.map (·.val) = [[0#u32],[0#u32]] ∧
    j.res.globals.val[0]?.map (·.def) = some (.Section ⟨1#u32,1#u32⟩) := by
  exact ⟨rfl,rfl,rfl,rfl,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem live : Success (job true false false home) :=
  success ⟨fun _ _ _ _ => rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem weakOnly : Success (job false true false (global 0#u8 0#u32)) :=
  success ⟨fun _ _ _ _ => rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem missing : ¬ Success (job false false false (global 0#u8 3#u32)) := by
  intro h
  let j := job false false false (global 0#u8 3#u32)
  have test := (DriverPositiveDiag.exactTest j.res (by change 1 < 2^32; decide)
    rfl (fun _ mem => nomatch mem)).mpr h.candidates
  exact absurd test (by decide)

/-- The second input either defines f or merely mentions it weakly.
Require a successful walk without duplicate reports. -/
private def walk (provider weak : Bool) : Option G :=
  let files := list [file true false weak,file false provider (!provider)]
  let table := { SymbolStepCases.table with number := fun s _ _ => ok (⟨1#usize,0#u32,false⟩,s) }
  match (bald_resolve_walk.walk_shard table SymbolStepCases.reports
      ⟨files,list [none,none],⟨false,false⟩⟩ none (list [])
      ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ []).match with
  | .ok (some g,_,_,[]) =>
    let row := global g.rank g.strong
    match g.def with
    | .Section s => some { row with «def» := .Section ⟨s.file,s.sym⟩ }
    | .WeakUndef => some row
    | _ => none
  | _ => none

private def runPair (provider weak dead : Bool) : Option (Nat × Nat × Option (Nat × Nat) × Nat × Bool) := do
  let g ← walk provider weak
  let j := job provider weak dead g
  let src := match g.def with
    | .Section s => some ((show Std.U32 from s.file).val,(show Std.U32 from s.sym).val)
    | _ => none
  let n ← match (undefined_candidates j.res.globals.deref
      (j.res.undefined.deref,j.res.undefined_tail) j.res.start_stop_defined.deref
      ⟨false,false,false,false⟩).match with
    | .ok cs => some cs.val.length
    | _ => none
  let yes ← match route (if !provider && !weak && !dead then some () else none) (observe (some j)) with
    | .ok _ => some true
    | .error (some _) => some false
    | _ => none
  return (g.rank.val,g.strong.val,src,n,yes)

#guard runPair true false false == some (3,3,some (1,1),0,true)
#guard runPair false false false == some (0,3,none,1,false)
#guard runPair false true false == some (0,0,none,0,true)
#guard runPair false false true == some (0,3,none,1,true)

#print axioms missing
#print axioms site
#print axioms live
#print axioms weakOnly
end LinkReference.Equivalence.DriverDiagClosed.Controls
