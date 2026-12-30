import HandedTablesExample
import GraphEdges
import MarkerUses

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

/-- Symbol 3 is the global. -/
def goes (n : Nat) : Option InputSectionId := if n = 3 then some global else none

/-- The tables of file 1. -/
theorem second : ∃ (pre : GcPre) (g : bald_gc_edges.GcFileEdges) (c : bald_gc_section_scan.Chunk) (rows : List (Set Nat)) (f : Findings), pre.per_file.val[1]? = some g ∧
    GraphEdges.Prepared (object 81#u8) [8#u64] c g table goes rows f ∧ g.edges.val = [1#u32,2147483648#u32] ∧ g.offsets.val = [0#u32,2#u32,2#u32] := by
  obtain ⟨pre,run,_,_,_,refs,tabs⟩ := ran
  have files_ : files.val = [object 17#u8,object 81#u8] := by simp [files]
  obtain ⟨_,_,each_⟩ := HandedTables.handed HandedTablesExample.casts (by rw [files_]; decide) (of_both sound)
    (AssembledTables.precomputed (by rw [files_]; decide) (of_both fine) run)
  obtain ⟨w,g,words,records,row,made,same,_,held,_⟩ := each_ 1 (object 81#u8) (by rw [files_]; rfl)
  have words_ : words.val = [8#u64] := by
    have := congrArg (·[1]?) refs
    simpa [(held tables table (by simp [tables])).bits] using this
  subst same
  obtain ⟨c,rows,f,_,prepared⟩ := PreparedScan.prepared made (targets := table) (goes := goes) (fun n h => by
    obtain rfl := referenced_bits words_ h
    refine ⟨2#u64,?_,by rw [names_global]; rfl⟩
    rw [words_,show DenseRank.before [8#u64] 3 = 0 by decide]
    simp [table])
  have both := congrArg (·[1]?) tabs
  simp only [List.getElem?_map,row,Option.map_some] at both
  have both := Prod.mk.inj (Option.some.inj both)
  rw [words_] at prepared
  exact ⟨pre,g,c,rows,f,row,prepared,both.1,both.2⟩

theorem global_word {c g rows f words t} (prepared : GraphEdges.Prepared (object 81#u8) words c g t goes rows f) {si n : Nat} (low : si < 2) (mem : n ∈ GraphEdges.rowOf rows f si)
    (high : 2^31 ≤ n) : (object 81#u8).first_global.val ≤ n - 2^31 ∧ SymbolEdge.target (object 81#u8) (n - 2^31) = some n := by
  have small : si < 2^UScalarTy.Usize.numBits := below_two (by omega)
  have scanned : Scanned (object 81#u8) (Slice.len (object 81#u8).sections).val 0 ([],ChunkTables.none_) (rows,f) := by simpa using prepared.scanned
  obtain ⟨k,named⟩ := PreparedScan.from_symbol (n := n) scanned (si := UScalar.ofNatCore (ty := .Usize) si small) (by simpa [object] using low) (by simpa using mem)
  exact GraphEdges.word_known (sound _) named high

/-- What section 0 names, by the scan of file 1. -/
theorem in_row {c g rows f words t} (prepared : GraphEdges.Prepared (object 81#u8) words c g t goes rows f) {n} (h : n = 1 ∨ n = 2^31+3) : n ∈ GraphEdges.rowOf rows f 0 := by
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
  rw [show GraphEdges.rowOf rows f 0 = _ from is]
  rcases h with rfl | rfl
  · exact ⟨_,List.mem_cons_self,by rw [← local_]; rfl⟩
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by rw [← global_]; rfl⟩

/-- **Section 0 of file 1 leads to section 1 of its file and to the global's section**, by the edges of the graph. -/
theorem leads_on : ∃ graph : GcGraphView, (⟨1#u32,1#u32⟩ : InputSectionId) ∈ (edgesOf graph ⟨1#u32,0#u32⟩).filterMap (goal 1#u32 (targetsOf graph ⟨1#u32,0#u32⟩)) ∧
    global ∈ (edgesOf graph ⟨1#u32,0#u32⟩).filterMap (goal 1#u32 (targetsOf graph ⟨1#u32,0#u32⟩)) := by
  obtain ⟨pre,g,c,rows,f,row,prepared,_,_⟩ := second
  let graph : GcGraphView := ⟨pre.per_file.deref,tables,.new _⟩
  have edges := GraphEdges.edges_lead (graph := graph) (s := ⟨1#u32,0#u32⟩) (by simpa [graph,alloc.vec.Vec.deref] using row) (by simp [graph,tables]) prepared
    (by simp [object]) (fun n mem high => global_word prepared (si := 0) (by decide) mem high)
  refine ⟨graph,(edges _).mpr ⟨1,in_row prepared (.inl rfl),?_⟩,(edges _).mpr ⟨2^31+3,in_row prepared (.inr rfl),?_⟩⟩
  · simp [GraphEdges.Word]
  · simp [GraphEdges.Word,goes]

/-! ### Markers -/

/-- If the global is marker 5, the search finds that section 0 refers to it. -/
theorem refers : ∃ found, markers.referring_sections (.from [1#u32,2147483648#u32] (by simp; scalar_tac)) (.from [0#u32,2#u32,2#u32] (by simp; scalar_tac))
    (.from [(0#usize,0#u32,5#u32)] (by simp; scalar_tac)) 0#usize 2#usize = ok found ∧ (0,5) ∈ found.val.map (fun r => (r.1.val,r.2.val)) := by
  have run : ∃ found, markers.referring_sections (.from [1#u32,2147483648#u32] (by simp; scalar_tac)) (.from [0#u32,2#u32,2#u32] (by simp; scalar_tac))
      (.from [(0#usize,0#u32,5#u32)] (by simp; scalar_tac)) 0#usize 2#usize = ok found := by
    refine ⟨?_,?_⟩
    rotate_left
    · set_option maxRecDepth 100000 in
      forward [PreparedFileExample.divide,PreparedFileExample.top]
      rfl
  obtain ⟨found,run⟩ := run
  obtain ⟨pre,g,c,rows,f,row,prepared,edges_,offsets_⟩ := second
  let graph : GcGraphView := ⟨pre.per_file.deref,tables,.new _⟩
  refine ⟨found,run,(MarkerUses.uses_exact (graph := graph) (file := 1#u32) (by simpa [graph,alloc.vec.Vec.deref] using row) prepared (by simp [object])
    (fun si low n mem high => global_word prepared (by simpa [object] using low) mem high) (fun s => if s = 3 then some 5 else none) _ _ _ (by simp [edges_]) (by simp [offsets_]) ?_ _ _ (by simp [object])
    run 0 5).mpr ⟨by decide,2^31+3,in_row prepared (.inr rfl),by decide,by simp⟩⟩
  rw [Slice.from_val,MarkerUses.slotsOf,show TargetBits.rows 0 [8#u64] = [3] from (TargetBits.bits_exact _).trans (by decide)]
  decide

/-! ### A section that GC does not read -/

open PreparedFileExample (zeros32 zeros64 zerosEdge divide remainder shifted doubled ones) in
theorem quiet : ∃ f, file_pre (σ := Unit) .alone () () (object 0#u8) = ok (.Ok f) := by
  refine ⟨?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [before,record_groups.FDE_GROUP,FdeGroup.new,bald_gc_pre.FdeId.from_usize_unchecked,PreparedFileExample.top,PreparedFileExample.words,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,files,object,symbol,header,frames,highest,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl

/-- The class of section 1 says that it isn't loaded and that GC doesn't read it, so it has no edges. -/
theorem unread : ∃ rows f, Scanned (object 0#u8) 2 0 ([],ChunkTables.none_) (rows,f) ∧ GraphEdges.rowOf rows f 1 = ∅ := by
  obtain ⟨f,run⟩ := quiet
  obtain ⟨w,made⟩ := PreparedFile.file_made (cold _) (sound _) (fun si _ => under _ si) run
  obtain ⟨rows,f,scanned,_⟩ := made.made.scanned
  have scanned : Scanned (object 0#u8) 2 0 ([],ChunkTables.none_) (rows,f) := by simpa [object] using scanned
  refine ⟨rows,f,scanned,GraphEdges.unread_row scanned 1#usize (by decide) ?_⟩
  have silent : bald_section_class.SectionClass.gc_source 0#u8 = ok false := by
    set_option maxRecDepth 100000 in
    forward [bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.GC_NAMED]
  rintro (⟨c,at_,reads⟩ | ⟨no,_⟩)
  · have : c = 0#u8 := by simpa [object] using at_.symm
    rw [this,silent] at reads
    cases ok_injective reads
  · simp [object] at no

#print axioms leads_on
#print axioms unread
#print axioms refers
end GraphExamples
