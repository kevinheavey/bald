import PipelinedTables
import AssembledTablesExample

/-! A thread has scanned the first of the two files of `AssembledTablesExample`, which is input 1. The second is input 0. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_pre bald_par RunForward
namespace PipelinedTablesExample
open AssembledTablesExample

def indices : Slice Std.Usize := .from [1#usize,0#usize] (by simp; scalar_tac)
/-- What the threads left: nothing for input 0, and `f` for input 1. -/
def slots (f : FilePre) : GcPipeline := ⟨.from [⟨none⟩,⟨some (some f)⟩] (by simp; scalar_tac)⟩

open PreparedFileExample (zeros32 zeros64 zerosEdge divide remainder shifted doubled ones) in
theorem ran : ∃ f pre, file_pre (σ := Unit) .alone () () (object 17#u8) = ok (.Ok f) ∧
    precompute_pipelined (σ := Unit) .alone () () ⟨files,indices⟩ (slots f) = ok (.Ok pre) ∧ pre.pinned.val.length = 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  rotate_left 2
  · set_option maxRecDepth 100000 in
    forward [before,record_groups.FDE_GROUP,FdeGroup.new,bald_gc_pre.FdeId.from_usize_unchecked,PreparedFileExample.top,PreparedFileExample.words,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,files,object,symbol,header,frames,highest,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl
  · set_option maxRecDepth 100000 in
    forward [before,record_groups.FDE_GROUP,FdeGroup.new,bald_gc_pre.FdeId.from_usize_unchecked,PreparedFileExample.top,PreparedFileExample.words,Items.all,Items.of,Runs.items,Cut.runs,Par.cut,Par.child,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,indices,slots,files,object,symbol,header,frames,highest,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl
  · simp [vec_val]

/-- **Only the second file is scanned here**, and section GC knows the same about both. -/
theorem same_known : ∃ f pre, precompute_pipelined (σ := Unit) .alone () () ⟨files,indices⟩ (slots f) = ok (.Ok pre) ∧ AssembledTables.Kept pre files.val ∧
    pre.pinned.val.length = 2 := by
  obtain ⟨f,pre,scan,run,pins⟩ := ran
  have files_ : files.val = [object 17#u8,object 81#u8] := by simp [files]
  have indices_ : indices.val = [1#usize,0#usize] := by simp [indices]
  refine ⟨f,pre,run,PipelinedTables.pipelined (by rw [files_]; decide) (by rw [files_,indices_]; rfl) (of_both fine) ?_ run,pins⟩
  intro i obj input g ho hi here
  rw [files_] at ho
  rw [indices_] at hi
  rcases i with _ | _ | i
  · cases ho; cases hi
    have : f = g := by simpa [PipelinedTables.left_,slots] using here
    exact ⟨_,this ▸ scan⟩
  · cases ho; cases hi
    simp [PipelinedTables.left_,slots] at here
  · simp at ho

#print axioms same_known
end PipelinedTablesExample
