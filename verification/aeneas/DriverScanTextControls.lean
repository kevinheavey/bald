import DriverScanTextJoin
import DriverReadJoinSnapshots

/-! The caller has a PC32 in .text and no relocations in .data.
Mutating only the type byte to GOTPCREL takes it outside the subset. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverScanText.Controls
open DriverPositiveExample DriverReadJoin
open Relr.Elf.Objects (readInfoAs FileInfo)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def observe (b : ByteArray) (i : Nat) : Option (Nat × Nat × List Nat) := do
  let f ← (readInfoAs 8 1 b).toOption
  let s ← f.sections[i]?
  let rs ← Edited.rowsFor b f s
  some (s.flags &&& 2, s.kind, rs.map (·.code))

theorem pc : observe PC.first 1 = some (2,1,[2]) := by decide +kernel
theorem empty : observe PC.first 3 = some (2,1,[]) := by decide +kernel

def changed := PC.first.set! 176 9
theorem got : observe changed 1 = some (2,1,[9]) := by decide +kernel

private theorem decode {b : ByteArray} {f : FileInfo} {i : Nat} {cs : List Nat}
    (read : readInfoAs 8 1 b = .ok f) (seen : observe b i = some (2,1,cs)) :
    ∃ s rs, f.sections[i]? = some s ∧ s.flags &&& 2 = 2 ∧ s.kind = 1 ∧
      Edited.rowsFor b f s = some rs ∧ rs.map (·.code) = cs := by
  cases at_ : f.sections[i]? with
  | none => simp [observe,Except.toOption,read,at_] at seen
  | some s =>
    cases rows : Edited.rowsFor b f s with
    | none => simp [observe,Except.toOption,read,at_,rows] at seen
    | some rs =>
      simp [observe,Except.toOption,read,at_,rows] at seen
      exact ⟨s,rs,rfl,seen.1,seen.2.1,rows,seen.2.2⟩

private theorem accepted {b : ByteArray} {f : FileInfo} {i : Nat} {cs : List Nat}
    (read : readInfoAs 8 1 b = .ok f) (seen : observe b i = some (2,1,cs))
    (pc32 : ∀ n ∈ cs, n = 2) :
    ∃ s, f.sections[i]? = some s ∧ s.flags &&& 2 ≠ 0 ∧ Codes b f s := by
  obtain ⟨s,rs,at_,flags,kind,rows,is⟩ := decode read seen
  refine ⟨s,at_,by omega,rs,rows,fun r mem => Or.inl (pc32 _ ?_),by omega⟩
  rw [← is]
  exact List.mem_map_of_mem mem

#print axioms pc
#print axioms empty
#print axioms got

abbrev World := bald_input_parse.DriverProductionCarry.Kept bald_input_parse.Sample.World

local instance (priority := high) scanForeign : Foreign World :=
  {bald_input_parse.DriverProductionCarry.keptForeign bald_input_parse.Sample.World with
    type0 := Unit, type1 := Unit, type2 := Unit, type3 := Unit,
    type4 := Unit, type5 := Unit, type6 := Unit}

/-- Supply the parser's actual target accessor. Even failing every
other foreign scan call cannot affect either read. -/
local instance (priority := high) scanCalls : Calls World := by
  constructor
  case function26 =>
    exact bald_input_parse.bald_input_relocations.lazy.LazyRelocations.impl.target (σ := bald_input_parse.Sample.World)
  all_goals intros; exact fail .panic

open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
open bald_reloc_scan

private def names : bald_resolve_types.Resolution (σ := World) := by
  constructor
  case shards => exact ⟨alloc.vec.Vec.new _,none⟩
  case active_script_provides => exact .Inactive
  all_goals first
    | exact false
    | exact alloc.vec.Vec.new _
    | exact none
    | exact 0#usize
    | exact ()
    | exact ⟨[]⟩

private def inputs (u : BaldStage.Parsed World) : DriverScanSeeds.Inputs World where
  common := by
    constructor
    case resolution => exact names
    case preemptible => exact .Dense (Slice.new _)
    all_goals first | exact false | exact Slice.new _ | exact none
  options := by constructor <;> first | exact none | exact false | exact Slice.new _
  places := ()
  obj := u.file
  file := 0#u32
  globals := Slice.new _
  hasIfunc := fun _ => false
  emitSymtab := true
  pie := false

open DriverProductionRoot.Bald (stamp)

theorem both (wide : System.Platform.numBits = 64) (par origin) :
    let reader := sampleReader par origin
    ∃ f u s d, Eligible "a.o" PC.first f ∧ parse reader "a.o" PC.first = some u ∧
      f.sections[1]? = some s ∧ f.sections[3]? = some d ∧
      let v := stamp origin 0 u
      Scan.Reads.Beside v ∧ Text (inputs v) 1#usize PC.first f s ∧
        Text (inputs v) 3#usize PC.first f d := by
  have := bald_input_parse.Sample.quiet
  have := bald_input_parse.Sample.quiet_tables
  have := bald_input_parse.Sample.quiet_classes
  have keys : Targets (sampleReader par origin).views :=
    fun _ => rfl
  obtain ⟨f,good⟩ := checked (path := "a.o") (by rw [Std.U32.max_eq]; decide +kernel) caller
  obtain ⟨u,ran,_,side,_,all⟩ :=
    direct_text (sampleReader par origin) (contracts wide par origin) keys 0 good
  obtain ⟨s,hs,alloc,one⟩ := accepted good.2.1 pc (by simp)
  obtain ⟨d,hd,data,no⟩ := accepted good.2.1 empty (by simp)
  exact ⟨f,u,s,d,good,ran,hs,hd,side,all (inputs _) rfl _ s hs alloc one,
    all (inputs _) rfl _ d hd data no⟩

theorem changed_ok : DriverReadJoin.check changed = true := by decide +kernel

/-- A GOTPCREL is accepted by the reader but its actual table cannot
serve as a Direct witness. -/
theorem rejected (wide : System.Platform.numBits = 64) (par origin) :
    ∃ u r, parse (sampleReader par origin) "a.o" changed = some u ∧
      bald_input_types.ObjectFile.relas_for (stamp origin 0 u).file 1#usize = ok (.Ok r) ∧
      ¬ DriverScanSeeds.Direct r := by
  have := bald_input_parse.Sample.quiet
  have := bald_input_parse.Sample.quiet_tables
  have := bald_input_parse.Sample.quiet_classes
  obtain ⟨f,good⟩ := checked (path := "a.o") (by rw [Std.U32.max_eq]; decide +kernel) changed_ok
  obtain ⟨u,ran,del,side,_⟩ :=
    direct_text (sampleReader par origin) (contracts wide par origin) (fun _ => rfl) 0 good
  obtain ⟨s,rs,at_,flags,_,rows,is⟩ := decode good.2.1 got
  have mem : s ∈ f.sections.toList :=
    List.mem_of_getElem? (i := 1) (by rw [Array.getElem?_toList]; exact at_)
  have clear := List.all_eq_true.mp (DriverScanText.plain good) s mem
  simp only [Bool.and_eq_true,beq_iff_eq] at clear
  obtain ⟨_,r,_,_,relas,len,each⟩ :=
    relocations del.1 side 1#usize at_ (by omega) clear.1.1 rows
  refine ⟨u,r,ran,relas,fun direct => ?_⟩
  have one : rs.length = 1 := by simpa using congrArg List.length is
  obtain ⟨y,found,_⟩ := Scan.Static.read r 0#usize (by rw [len,one]; decide)
  have first := each 0#usize
  simp only [found,bind_ok,Option.map_some] at first
  have head : rs[0]? = some (BaldStage.record y) := ParseRun.same first.symm
  have code : (BaldStage.record y).code = 9 := by
    have h := congrArg (fun cs : List Nat => cs[0]?) is
    simpa [List.getElem?_map,head] using h
  have pc32 : (BaldStage.record y).code = 2 ∨ (BaldStage.record y).code = 0 := direct _ _ found
  omega

#print axioms changed_ok
#print axioms rejected
#print axioms both
end LinkReference.Equivalence.DriverScanText.Controls
