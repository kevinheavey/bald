import DriverScanJoinFile
import DriverScanTargetsControls
import DriverReadJoinSnapshots

/-! Run the eight-header ELF caller through the parser and the placed
file scan. Both section positions refer to the same stamped object. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanJoinControls
open DriverPositiveExample DriverReadJoin DriverScanJoin DriverScanSeeds DriverProductionSlots
open DriverScanTargets (Rows Access Output)
open DriverScanTargetsDispatch (Picks above)
open ScanHeardWitness (some_)
open bald_layout_placement bald_reloc_records
open Relr.Elf.Objects (readInfoAs FileInfo)
open DriverProductionRoot.Bald (stamp)
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

abbrev World := bald_input_parse.DriverProductionCarry.Kept bald_input_parse.Sample.World
scoped instance (priority := high) scanForeign : Foreign World :=
  {bald_input_parse.DriverProductionCarry.keptForeign bald_input_parse.Sample.World with
    type0 := Unit, type1 := Unit, type2 := Unit, type3 := Unit,
    type4 := Unit, type5 := Unit, type6 := Rows}

scoped instance (priority := high) scanCalls : Calls World := by
  constructor
  case function26 =>
    exact bald_input_parse.bald_input_relocations.lazy.LazyRelocations.impl.target (σ := bald_input_parse.Sample.World)
  case function29 => exact DriverScanTargets.range
  case function30 => exact DriverScanTargets.read
  all_goals intros; exact fail .panic

def access : Access World := ⟨id,fun _ => rfl,fun _ => rfl⟩

def first := 4294967295#u32
def rows (tag : Std.U32) : Rows :=
  some_ [⟨0#u32,0#u64⟩,⟨tag,7#u64⟩,⟨0#u32,0#u64⟩,⟨4294967294#u32,5#u64⟩,
    ⟨2#u32,0#u64⟩,⟨0#u32,0#u64⟩,⟨0#u32,0#u64⟩,⟨0#u32,0#u64⟩] (by simp)

def stage (flags : Std.U64) : BaldStage.Sections :=
  ⟨[{DriverScanTargetsControls.output with flags},{DriverScanTargetsControls.output with flags := 3#u64}],
    fun _ j => (rows first).val[j]?,[],fun _ => [],[],[],none,[]⟩

def globals := some_ [0#u32,1#u32]
private def names : bald_resolve_types.Resolution (σ := World) := by
  constructor
  case shards => exact ⟨alloc.vec.Vec.new _,none⟩
  case file_globals => exact alloc.vec.Vec.from [globals] (by simp; scalar_tac)
  case active_script_provides => exact .Inactive
  all_goals first
    | exact false
    | exact alloc.vec.Vec.new _
    | exact none
    | exact 0#usize
    | exact ()
    | exact ⟨[]⟩

def inputs (u : BaldStage.Parsed World) (flag : Std.U8) (flags : Std.U64) : DriverScanSeeds.Inputs World where
  common := by
    constructor
    case resolution => exact names
    case section_flags => exact some_ [flags,3#u64] (by simp)
    case global_flags => exact some_ [6#u8,flag] (by simp)
    case preemptible => exact .Dense (Slice.new _)
    all_goals first | exact false | exact none
  options := by
    constructor
    case files => exact some_ [u.file] (by simp)
    all_goals first | exact none | exact false
  places := rows first
  obj := u.file
  file := 0#u32
  globals := globals
  hasIfunc := fun _ => false
  emitSymtab := true
  pie := false

def program (v : BaldStage.Parsed World) : BaldStage.Program World :=
  ⟨⟨[],[],[],false,false,{},[]⟩,[v],⟨[],[globals.val],fun _ _ => false⟩,fun _ _ => true⟩

theorem placed (flags : Std.U64) : DriverScanTargets.Placed (stage flags) 0 := by
  intro j r atRow
  have mem : r ∈ (rows first).val := List.mem_of_getElem? atRow
  simp only [rows,some_,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .drop rfl
  · exact .whole 0#u32 (by change _ < 2; decide) (by decide) (by decide)
  · exact .drop rfl
  · exact .whole 1#u32 (by change _ < 2; decide) (by decide) (by decide)
  · exact .merge rfl
  all_goals exact .drop rfl

theorem selected {v flags k} (pick : Picks (program v) (stage flags) 0 k) : k = 1 ∨ k = 3 := by
  obtain ⟨_,r,_,_,_,_,atRow,which,_⟩ := pick
  have lt : k < 8 := (List.getElem?_eq_some_iff.mp atRow).1
  have high := above which
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | (cases atRow; exact absurd high (by decide))

theorem reserved (v : BaldStage.Parsed World) :
    ¬ Reads {(inputs v 6#u8 6#u64) with places := rows 1#u32} 1#usize := by
  rintro ⟨t,hit,more⟩
  rw [DriverScanTargets.get access] at hit
  have eq : ok (some 1#u32) = ok (some t) := hit
  have same : t = 1#u32 := by simpa using eq.symm
  subst t
  exact (more (by decide) (by decide)).1 rfl

def shape (f : FileInfo) : Option (Nat × Nat × Nat × Nat × List (Nat × Nat) × Nat × Bool × Nat × Nat) := do
  let a ← f.sections[1]?
  let d ← f.sections[3]?
  let rs ← Edited.rowsFor PC.first f a
  let ds ← Edited.rowsFor PC.first f d
  let x ← f.symbols[0]?
  let y ← f.symbols[1]?
  some (f.sections.size, a.flags, a.kind, d.flags, rs.map (fun (r : LinkCrel.Record) => (r.code,r.symbol)), ds.length,
    LinkObjects.orderedBindings f, x.binding, y.binding)

set_option synthInstance.maxSize 1024 in
theorem sample : ((readInfoAs 8 1 PC.first).toOption.bind shape) =
    some (8,6,1,3,[(2,2)],0,true,0,1) := by decide +kernel

#print axioms placed
#print axioms selected
#print axioms reserved
#print axioms sample
end LinkReference.Equivalence.DriverScanJoinControls
