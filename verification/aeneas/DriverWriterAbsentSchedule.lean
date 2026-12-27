import DriverWriterAbsentReaders
import DriverProductionSlots
import DriverRouteEvidenceArgs

/-! Two complete placement views, with one slot per section, in the
order of the two original files. Symbol classification and the caller's
allocation of placements are external to these scan calls. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
namespace LinkReference.Equivalence.DriverWriterAbsent.Sample
open DriverScanSeeds DriverProductionSlots bald_layout_placement bald_reloc_records
open ScanHeardWitness (Toy some_ resolved)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def flags : Slice Std.U8 := some_ [6#u8,6#u8]
def gs (i : Nat) : Slice Std.U32 := if i = 0 then some_ [0#u32,1#u32] else some_ [1#u32]
def global := [resolved (.Section ⟨0#u32,1#u32⟩),resolved (.Section ⟨1#u32,1#u32⟩)]

def job (fs : Slice Std.U64) (i : Nat) : Inputs Toy :=
  let file := if i = 0 then 0#u32 else 1#u32
  { DriverScanSeeds.Controls.input with
    common := {ScanHeardWitness.common with
      global_flags := flags, section_flags := fs
      resolution := {ScanHeardWitness.names with
        globals := .from global (by simp [global]; scalar_tac)
        file_globals := .from [gs 0,gs 1] (by simp; scalar_tac)}}
    options := {ScanHeardWitness.options with files := some_ [caller,callee]}
    places := file, file, globals := gs i, emitSymtab := false
    obj := if i = 0 then caller else callee }

def program (s : BaldStage.Settings) : BaldStage.Program Toy :=
  ⟨{s with words := DriverRouteEvidence.Witness.args, index := false},
    [⟨caller,fun i => if i = 1 then [pc] else []⟩,⟨callee,fun _ => []⟩],
    ⟨global,[(gs 0).val,(gs 1).val],fun _ _ => false⟩,
    fun f i => if f = 0 then i == 1 || i == 3 || i == 4 else i == 1 || i == 2 || i == 3⟩

def extent (f : Nat) : Std.Usize := if f = 0 then 8#usize else 6#usize

/-- Only the two opaque placement operations are changed. -/
abbrev readers (s : BaldStage.Sections) : Calls Toy :=
  { (inferInstance : Calls Toy) with
    function29 := fun f => ok ⟨0#usize,extent f.val⟩
    function30 := fun f j => ok ((s.placements f.val j.val).map (·.out_sec)) }

theorem two {i : Nat} (lt : i < 2) : i = 0 ∨ i = 1 := by omega

theorem staticJob (fs : Slice Std.U64) (f : Nat) (lt : f < 2) : DriverScanSeeds.Static (job fs f) := by
  rcases two lt with rfl | rfl <;>
    refine ⟨rfl,rfl,rfl,?_,fun _ _ => rfl,rfl,rfl⟩ <;>
    change ∀ v ∈ [6#u8,6#u8], v &&& 1#u8 = 0#u8 <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] <;>
    rintro _ rfl <;> rfl

theorem decode (i : Std.U32) (small : i.val < 6) :
    ~~~i ≠ 1#u32 ∧ ∃ k, PlacementTarget.output_index (~~~i) = ok k ∧ k.val = i.val := by
  have facts : 2#u32 < ~~~i ∧ ~~~(~~~i) = i := by
    have six : i = 0#u32 ∨ i = 1#u32 ∨ i = 2#u32 ∨ i = 3#u32 ∨ i = 4#u32 ∨ i = 5#u32 := by
      scalar_tac
    rcases six with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨high,back⟩ := facts
  have found : PlacementTarget.output_section (~~~i) = ok (some i) := by
    unfold PlacementTarget.output_section
    simp only [PlacementTarget.MERGE,high,ite_true,lift,bind_ok,back,
      bald_layout_merge_types.OutputSectionId.from_u32]
  have yes : massert (core.option.Option.is_some (some i)) = ok () := Straight.holds _ rfl
  refine ⟨by scalar_tac,UScalar.cast .Usize i,?_,by simp⟩
  unfold PlacementTarget.output_index
  simp only [*,lift,bind_ok]

variable (stage : BaldStage.Sections) (fs : Slice Std.U64)

theorem readable (f : Nat) (lt : f < 2) (i : Std.Usize) :
    letI := readers stage
    Readable (job fs f) i := by
  let _ := readers stage
  rcases two lt with rfl | rfl
  · by_cases k : i = 1#usize
    · subst i; exact pcBytes _ rfl
    by_cases z : i = 0#usize
    · subst i
      have no : core.slice.Slice.is_empty caller.lazy_relas = ok true := rfl
      have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32)
        caller.relas.slots 0#usize = ok (some 0#u32) := rfl
      refine ⟨empty,⟨.new _,false,false⟩,?_,?_,direct.2⟩
      · change bald_input_types.ObjectFile.relas_for caller 0#usize = _
        unfold bald_input_types.ObjectFile.relas_for bald_input_types.ObjectFile.lazy_relas_for
          bald_input_relocations.RelaTables.get
        simp only [no,ite_true,bind_ok,get,lift,bne_self_eq_false,Bool.false_eq_true,ite_false]; rfl
      · intro x
        have nil : Relocations.is_empty empty = ok true := by
          unfold Relocations.is_empty
          have len : Relocations.len empty = ok 0#usize := rfl
          simp only [len,bind_ok]; rfl
        unfold X86.Insts.Bald_reloc_scan_loopRelocScanU8.section
        simp only [nil,bind_ok,ite_true,lift]; rfl
    apply other _ _ _ rfl
    have h : i.val ≠ 1 := fun e => k (UScalar.eq_of_val_eq e)
    have g : i.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
    exact List.getElem?_eq_none (by change 2 ≤ i.val; omega)
  · exact other _ _ (by simp [job,callee]) rfl

def Inside (stage : BaldStage.Sections) (fs : Slice Std.U64) :=
  ∀ f, f < 2 → ∀ i, i < (extent f).val →
    ∃ row, stage.placements f i = some row ∧
      (row.out_sec = 0#u32 ∨ ∃ id : Std.U32,
        row.out_sec = ~~~id ∧ id.val < 6 ∧ id.val < fs.val.length)

theorem schedule (s : BaldStage.Settings) (good : Inside stage fs) :
    letI := readers stage
    Scheduled (program s) (job fs) flags false := by
  let _ := readers stage
  constructor
  · intro f lt
    change f < 2 at lt
    have file : (job fs f).places.val = f := by rcases two lt with rfl | rfl <;> rfl
    have n : (job fs f).obj.sections.val.length = (extent f).val := by
      rcases two lt with rfl | rfl <;> rfl
    refine ⟨staticJob fs f lt,0#usize,extent f,?_,Nat.zero_le _,?_⟩
    · change ok (α := core.ops.range.Range Std.Usize) ⟨0#usize,extent (job fs f).places.val⟩ = _
      rw [file]
    intro i _ hi
    obtain ⟨row,eq,kind⟩ := good f lt i.val hi
    refine ⟨row.out_sec,?_,fun live _ => ?_⟩
    · change ok ((stage.placements (job fs f).places.val i.val).map (·.out_sec)) = _
      rw [file,eq]; rfl
    obtain ⟨id,at_,small,bound⟩ := kind.resolve_left live
    obtain ⟨ne,k,run,is⟩ := decode id small
    rw [at_]
    have fit : i.val < (job fs f).obj.sections.val.length := by rw [n]; exact hi
    exact ⟨ne,k,fs.val[id.val],_,run,by rw [is]; exact List.getElem?_eq_getElem bound,
      List.getElem?_eq_getElem fit,fun _ => readable stage fs f lt i⟩
  · intro f lt
    rcases two lt with rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms staticJob
#print axioms decode
#print axioms readable
#print axioms schedule
end LinkReference.Equivalence.DriverWriterAbsent.Sample
