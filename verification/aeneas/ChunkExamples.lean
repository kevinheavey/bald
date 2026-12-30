import PreparedFileExample

/-! The object of `ReplayWitness`, scanned in two chunks and in one go. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_pre bald_gc_section_scan RunForward
open PreparedFileExample (divide zeros32 zeros64 zerosEdge remainder shifted doubled ones)
open ScanSection FileScan WriterTables ReplayTables ReplayWitness
namespace ChunkExamples

theorem first_chunk : ∃ c r, scan_chunk (σ := Unit) file ⟨0#usize,1#usize⟩ = ok (.Ok c) ∧ replay c empty = ok r ∧
    ∃ c' r', scan_chunk (σ := Unit) file ⟨1#usize,2#usize⟩ = ok (.Ok c') ∧ replay c' r.1 = ok r' := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  rotate_left 2
  · set_option maxRecDepth 100000 in
    forward [PreparedFileExample.top,PreparedFileExample.words,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,ReplayWitness.file,ReplayWitness.symbol,ReplayWitness.header,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl
  · set_option maxRecDepth 100000 in
    forward [empty,PreparedFileExample.top,PreparedFileExample.words,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,ReplayWitness.file,ReplayWitness.symbol,ReplayWitness.header,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl
  rotate_left 2
  · set_option maxRecDepth 100000 in
    forward [PreparedFileExample.top,PreparedFileExample.words,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,ReplayWitness.file,ReplayWitness.symbol,ReplayWitness.header,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl
  · set_option maxRecDepth 100000 in
    forward [empty,PreparedFileExample.top,PreparedFileExample.words,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,ReplayWitness.file,ReplayWitness.symbol,ReplayWitness.header,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl

/-- The tables of both chunks hold what a scan finds. -/
theorem replayed : ∃ w rows f, Scanned file 2 0 ([],ChunkTables.none_) (rows,f) ∧ Fills w (rows,f) := by
  obtain ⟨c,⟨w,b⟩,one,two,c',⟨w',b'⟩,three,four⟩ := first_chunk
  obtain ⟨rows,f,scanned,fills,_⟩ := replay_holds (.step (by decide) one two (.step (by decide) three four .done))
  exact ⟨w',rows,f,scanned,fills⟩

/-- A sink that only listens. -/
def deaf : Sink Unit := ⟨fun _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok (),fun _ _ => ok ()⟩
/-- A scan of the first section and then of no other. -/
theorem stepped : scan_sections deaf file ⟨0#usize,1#usize⟩ () = ok (.Ok (),()) := by
  refine PreparedScan.serial_step (j := 1#usize) (s1 := ()) (s2 := ()) (by decide) rfl rfl ?_ PreparedScan.serial_end
  set_option maxRecDepth 100000 in
  forward [deaf,PreparedFileExample.top,PreparedFileExample.words,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,ReplayWitness.file,ReplayWitness.symbol,ReplayWitness.header,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]

#print axioms replayed
#print axioms stepped
end ChunkExamples
