import HandedTablesExample
import GraphEdges

/-! The graph for the two files of `AssembledTablesExample`, if the global that both name is defined in section 1 of file 0. Section 0 of file 1 refers to section 1 of its file and
to the global. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_pre bald_par
open bald_input_types (InputSectionId)
open RunForward AssembledTablesExample ScanSection FileScan GcExpand
namespace GraphExamples

def global : InputSectionId := ⟨0#u32,1#u32⟩
def table : Slice GcTarget := .from [(2#u64 : Std.U64)] (by simp; scalar_tac)
theorem names_global : sectionOf (2#u64 : Std.U64) = some global := by
  unfold sectionOf global
  simp
  constructor <;> rfl
def tables : Slice (Slice GcTarget) := .from [table,table] (by simp; scalar_tac)

theorem facts : bald_gc_section_scan.section_facts (object 81#u8) 0#usize = ok (true,false,false) := by
  set_option maxRecDepth 100000 in
  forward [object,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.GC_NAMED,
    bald_section_class.SectionClass.SFRAME,bald_section_class.SectionClass.EH_FRAME]

theorem read_ : bald_section_class.SectionClass.gc_source 49#u8 = ok true := by
  set_option maxRecDepth 100000 in
  forward [bald_section_class.SectionClass.ALLOC]

theorem referenced_bits {words : List Std.U64} (is : words = [8#u64]) {n : Nat} (h : DenseRank.bit words n = true) : n = 3 := by
  have low := PreparedScan.bit_low h
  rw [is] at low h
  revert h; revert n
  decide

/-- **Section 0 of file 1 leads to section 1 of its file and to the global's section**, by the edges of the graph. -/
theorem leads_on : ∃ graph : GcGraphView, (⟨1#u32,1#u32⟩ : InputSectionId) ∈ (edgesOf graph ⟨1#u32,0#u32⟩).filterMap (goal 1#u32 (targetsOf graph ⟨1#u32,0#u32⟩)) ∧
    global ∈ (edgesOf graph ⟨1#u32,0#u32⟩).filterMap (goal 1#u32 (targetsOf graph ⟨1#u32,0#u32⟩)) := by
  obtain ⟨pre,run,_,_,_,refs⟩ := ran
  have files_ : files.val = [object 17#u8,object 81#u8] := by simp [files]
  obtain ⟨_,_,each_⟩ := HandedTables.handed HandedTablesExample.casts (by rw [files_]; decide) (of_both sound)
    (AssembledTables.precomputed (by rw [files_]; decide) (of_both fine) run)
  obtain ⟨w,g,words,records,row,made,same,_,held,_⟩ := each_ 1 (object 81#u8) (by rw [files_]; rfl)
  have words_ : words.val = [8#u64] := by
    have := congrArg (·[1]?) refs
    simpa [(held tables table (by simp [tables])).bits] using this
  subst same
  obtain ⟨c,rows,f,_,prepared⟩ := PreparedScan.prepared made (targets := table) (goes := fun n => if n = 3 then some global else none) (fun n h => by
    obtain rfl := referenced_bits words_ h
    refine ⟨2#u64,?_,by rw [names_global]; rfl⟩
    rw [words_,show DenseRank.before [8#u64] 3 = 0 by decide]
    simp [table])
  let graph : GcGraphView := ⟨pre.per_file.deref,tables,.new _⟩
  have edges := GraphEdges.edges_lead (graph := graph) (s := ⟨1#u32,0#u32⟩) (by simpa [graph,alloc.vec.Vec.deref] using row) (by simp [graph,tables]) prepared
    (by simp [object]) (fun n mem high => by
      obtain ⟨k,named⟩ := PreparedScan.from_symbol (stop := Slice.len (object 81#u8).sections) (si := 0#usize) (by simpa using prepared.scanned) (by simp [object]) mem
      exact GraphEdges.word_known (sound _) named high)
  have row_ := GraphEdges.ordinary_row prepared.scanned 0#usize (by simp [object]) (k := ⟨true,false,false⟩) facts rfl
  rw [ite_eq_left ⟨.inl ⟨49#u8,by simp [object],read_⟩,rfl⟩] at row_
  obtain ⟨table_,rs,load,reads,is⟩ := row_
  have load := core.result.Result.Ok.inj (ok_injective (show ok _ = ok _ from load))
  subst load
  have rs_ : rs = [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,12884901889#u64,0#i64⟩] := by
    have reads : List.Forall₂ (fun x r => (ok x : Result bald_elf_abi.Rela) = ok r) _ rs := reads
    have reads := List.forall₂_eq_eq_eq ▸ (reads.imp fun _ _ h => ok_injective h)
    rw [← reads]; simp
  subst rs_
  have local_ : SymbolEdge.target (object 81#u8) 1 = some 1 := by
    unfold SymbolEdge.target SymbolEdge.homeOf
    rw [symbols_are]
    simp [object,symbol,SymbolEdge.home]
  have global_ : SymbolEdge.target (object 81#u8) 3 = some (2^31+3) := by
    unfold SymbolEdge.target
    rw [symbols_are]
    simp [object]
  have in_row {n} (h : n = 1 ∨ n = 2^31+3) : n ∈ GraphEdges.rowOf rows f 0 := by
    rw [show GraphEdges.rowOf rows f 0 = _ from is]
    rcases h with rfl | rfl
    · exact ⟨_,List.mem_cons_self,by rw [← local_]; rfl⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by rw [← global_]; rfl⟩
  refine ⟨graph,(edges _).mpr ⟨1,in_row (.inl rfl),?_⟩,(edges _).mpr ⟨2^31+3,in_row (.inr rfl),?_⟩⟩
  · simp [GraphEdges.Word]
  · simp [GraphEdges.Word]

#print axioms leads_on
end GraphExamples
