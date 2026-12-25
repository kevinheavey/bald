import GcDriven

/-! What `GcDriven` asks can hold together. Here is a link of one object, for which all of it is proved. Section `a` has the entry point. It refers to
`b` by a local symbol and to itself by a global one. Nothing refers to `c`, so the sweep drops it. -/
namespace DrivenWitness
set_option linter.unusedSimpArgs false
open BaldStage LinkObjects LinkReference Relr.Elf Relr.Elf.Objects

private def le (n k : Nat) : List Nat := (List.range k).map fun i => n / 256^i % 256

/-- A section header: name, type, flags, place, size, link, info and size of an entry. -/
private def row (text kind flags start size link info stride : Nat) : List Nat :=
  le text 4 ++ le kind 4 ++ le flags 8 ++ le 0 8 ++ le start 8 ++ le size 8 ++ le link 4 ++ le info 4 ++ le 1 8 ++ le stride 8

private def entry (text info sect : Nat) : List Nat := le text 4 ++ [info,0] ++ le sect 2 ++ le 0 16

private def relocation (at_ sym : Nat) : List Nat := le at_ 8 ++ le (sym*2^32+1) 8 ++ le 0 8

/-- The names `a`, `b`, `c` and `_start`. -/
private def strings : List Nat := [0,97,0,98,0,99,0,95,115,116,97,114,116,0,0,0]

/-- Three sections of 16 bytes from 64 on, two relocations at 112, three symbols at 160, the names at 232 and the headers at 248. -/
private def octets : List Nat :=
  [127,69,76,70,2,1,1,0] ++ le 0 8 ++ le 1 2 ++ le 62 2 ++ le 1 4 ++ le 0 8 ++ le 0 8 ++ le 248 8 ++ le 0 4 ++ le 64 2 ++ le 0 2 ++ le 0 2 ++ le 64 2 ++
    le 7 2 ++ le 6 2 ++ List.replicate 48 0 ++ relocation 0 1 ++ relocation 8 2 ++ entry 0 0 0 ++ entry 0 3 2 ++ entry 7 16 1 ++ strings ++
    row 0 0 0 0 0 0 0 0 ++ row 1 1 6 64 16 0 0 0 ++ row 3 1 3 80 16 0 0 0 ++ row 5 1 2 96 16 0 0 0 ++ row 0 4 0 112 48 5 1 24 ++
    row 0 2 0 160 72 6 2 24 ++ row 0 3 0 232 16 0 0 0

def object : ByteArray := ⟨(octets.map fun n => n.toUInt8).toArray⟩

private def info : FileInfo :=
  ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,64,16,0,0,0⟩,⟨2,1,3,80,16,0,0,0⟩,⟨3,1,2,96,16,0,0,0⟩,⟨4,4,0,112,48,5,1,24⟩,⟨5,2,0,160,72,6,2,24⟩,⟨6,3,0,232,16,0,0,0⟩],
    5,#[⟨[],0,0,0,0,0⟩,⟨[],2,3,0,0,0⟩,⟨[95,115,116,97,114,116],1,16,0,0,0⟩]⟩

deriving instance DecidableEq for Objects.Section, Objects.Symbol, FileInfo

private theorem read : readInfoAs 8 1 object = .ok info := by
  have same : (match readInfoAs 8 1 object with | .ok f => decide (f = info) | .error _ => false) = true := by decide +kernel
  split at same
  · rename_i f is; rw [is,of_decide_eq_true same]
  · cases same

private theorem tidied : tidy object info = true := by decide +kernel

private theorem called : info.sections.toList.map (Edited.called object info) = [some [],some [97],some [98],some [99],some [],some [],some []] := by decide +kernel
private theorem uses : Edited.symbolsOf object ⟨4,4,0,112,48,5,1,24⟩ = [1,2] := by decide +kernel

open Aeneas Aeneas.Std Result

/-- What a section header has besides its type and flags. -/
private structure Rest where
  (named link info : Std.U32)
  (start size align stride : Std.U64)

private def shdr (kind : Std.U32) (flags : Std.U64) (r : Rest) : bald_section_class.bald_elf_abi.Shdr :=
  ⟨r.named,kind,flags,0#u64,r.start,r.size,r.link,r.info,r.align,r.stride⟩
private def shdr' (kind : Std.U32) (flags : Std.U64) (r : Rest) : bald_gc_closure.bald_elf_abi.Shdr :=
  ⟨r.named,kind,flags,0#u64,r.start,r.size,r.link,r.info,r.align,r.stride⟩

private theorem bitAlloc : bald_gc_closure.bald_elf_types.SHF_ALLOC = ok 2#u64 := by rw [bald_gc_closure.bald_elf_types.SHF_ALLOC,Straight.shl _ _ (by decide)]; rfl
private theorem bitMerge : bald_gc_closure.bald_elf_types.SHF_MERGE = ok 16#u64 := by rw [bald_gc_closure.bald_elf_types.SHF_MERGE,Straight.shl _ _ (by decide)]; rfl
private theorem bitRetain : bald_gc_closure.bald_section_class.SHF_GNU_RETAIN = ok 2097152#u64 := by
  rw [bald_gc_closure.bald_section_class.SHF_GNU_RETAIN,bald_gc_closure.bald_elf_types.SHF_GNU_RETAIN,Straight.shl _ _ (by decide)]; rfl
open bald_gc_closure.bald_section_class in
private theorem of_loaded (r : Rest) : ∀ f ∈ [2#u64,3#u64,6#u64], SectionClass.of (shdr' 1#u32 f r) = ok 7#u8 := by
  intro f mf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
  rcases mf with rfl | rfl | rfl
  all_goals
    simp +decide only [SectionClass.of,bitAlloc,bitMerge,bitRetain,lift,bind_ok,shdr',ite_false,ite_true,SectionClass.ALLOC,SectionClass.MERGE,
      SectionClass.COPIED,SectionClass.NAMED,SectionClass.GC_PINNED,bald_gc_closure.bald_elf_types.SHT_PROGBITS,bald_gc_closure.bald_elf_types.SHT_NOTE]
    rfl
open bald_gc_closure.bald_section_class in
private theorem of_table (r : Rest) : ∀ k ∈ [0#u32,2#u32,3#u32,4#u32], SectionClass.of (shdr' k 0#u64 r) = ok 0#u8 := by
  intro f mf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
  rcases mf with rfl | rfl | rfl | rfl
  all_goals
    simp +decide only [SectionClass.of,bitAlloc,bitMerge,bitRetain,lift,bind_ok,shdr',ite_false,ite_true,SectionClass.ALLOC,SectionClass.MERGE,
      SectionClass.COPIED,SectionClass.NAMED,SectionClass.GC_PINNED,bald_gc_closure.bald_elf_types.SHT_PROGBITS,bald_gc_closure.bald_elf_types.SHT_NOTE]
    refine Eq.trans (congrArg (Bind.bind · _) (show _ = ok true from rfl)) ?_
    simp +decide

/-- The name of a section. -/
private def text (n : Std.U8) : Slice Std.U8 := .from [n] (by simp; scalar_tac)

private theorem letters (n : Std.U8) : (text n).val.head? = some n := by simp [text]

private abbrev differs (n : Std.U8) := core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU8)) (some n) (some 46#u8)
private theorem dots : differs 97#u8 = ok true ∧ differs 98#u8 = ok true ∧ differs 99#u8 = ok true := by
  and_intros <;> simp +decide [differs,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq]

local macro "unpinned" : tactic => `(tactic| (
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  and_intros
  all_goals
    simp +decide only [bald_section_class.is_pinned,bald_section_class.SHF_GNU_RETAIN,bald_section_class.bald_elf_types.SHF_GNU_RETAIN,
      bald_gc_closure.bald_section_class.is_pinned,bitRetain,Straight.shl,lift,shdr,shdr',bind_ok,ite_true,ite_false,core.slice.Slice.first,letters,dots]
    simp +decide [bald_section_class.unlinked_patchable_entries,bald_section_class.bald_elf_types.SHF_LINK_ORDER,
      bald_gc_closure.bald_section_class.unlinked_patchable_entries,bald_gc_closure.bald_elf_types.SHF_LINK_ORDER,Straight.shl,lift,text,
      core.array.equality.SliceArray.eq]))

/-- None of them is pinned, in both translations. -/
private theorem free (r : Rest) : ∀ f ∈ [2#u64,3#u64,6#u64], ∀ n ∈ [97#u8,98#u8,99#u8], bald_section_class.is_pinned (text n) (shdr 1#u32 f r) = ok false := by
  unpinned
private theorem free' (r : Rest) : ∀ f ∈ [2#u64,3#u64,6#u64], ∀ n ∈ [97#u8,98#u8,99#u8], bald_gc_closure.bald_section_class.is_pinned (text n) (shdr' 1#u32 f r) = ok false := by
  unpinned

open bald_gc_closure.bald_section_class in
private theorem plain_name : SectionClass.with_plain_gc_name 7#u8 = ok 23#u8 := by
  unfold SectionClass.with_plain_gc_name
  simp +decide [ClassFacts.alloc_is,massert,lift,SectionClass.GC_NAMED,ClassFacts.has]

open bald_gc_closure.bald_section_class in
private theorem unread (r : Rest) : ∀ k ∈ [0#u32,2#u32,3#u32,4#u32], SectionClass.gc_candidate 0#u8 (shdr' k 0#u64 r) = ok false := by
  intro f mf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
  unfold SectionClass.gc_candidate
  rw [ClassFacts.alloc_is]
  rcases mf with rfl | rfl | rfl | rfl
  all_goals
    simp +decide [bald_gc_closure.bald_section_class.gc_source_header,ClassFacts.has,bitAlloc,bitRetain,bald_gc_closure.bald_elf_types.SHF_LINK_ORDER,
      Straight.shl,lift,shdr',bald_gc_closure.bald_elf_types.SHT_NOTE]

/-! Bald's tables for it. -/

instance : bald_output_apply_types.Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,fun _ => ok (.new _)⟩
private instance : bald_gc_closure.Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
private instance : bald_gc_start_stop.Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
private instance : bald_gc_start_stop.Calls Unit := ⟨fun _ => ok (.new _),fun s _ => ok s⟩

/-- The headers of the seven sections, for each translation. -/
private def headers {α : Type} (make : Std.U32 → Std.U64 → Rest → α) : List α :=
  [make 0#u32 0#u64 ⟨0#u32,0#u32,0#u32,0#u64,0#u64,1#u64,0#u64⟩,make 1#u32 6#u64 ⟨1#u32,0#u32,0#u32,64#u64,16#u64,1#u64,0#u64⟩,
    make 1#u32 3#u64 ⟨3#u32,0#u32,0#u32,80#u64,16#u64,1#u64,0#u64⟩,make 1#u32 2#u64 ⟨5#u32,0#u32,0#u32,96#u64,16#u64,1#u64,0#u64⟩,
    make 4#u32 0#u64 ⟨0#u32,5#u32,1#u32,112#u64,48#u64,1#u64,24#u64⟩,make 2#u32 0#u64 ⟨0#u32,6#u32,2#u32,160#u64,72#u64,1#u64,24#u64⟩,
    make 3#u32 0#u64 ⟨0#u32,0#u32,0#u32,232#u64,16#u64,1#u64,0#u64⟩]

private def names : Slice Std.U8 := .from [0#u8,97#u8,0#u8,98#u8,0#u8,99#u8,0#u8,95#u8,115#u8,116#u8,97#u8,114#u8,116#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)

private def data : Slice Std.U8 := .from (object.data.toList.map fun c => (⟨c.toBitVec⟩ : Std.U8)) (by
  simp only [List.length_map]
  exact Nat.le_trans (show _ ≤ 4096 by decide +kernel) (by scalar_tac))

private def parsed : Parsed Unit where
  file := ⟨toStr "",none,data,62#u16,false,false,0#u32,⟨0#u32,0#u32,0#u32⟩,(),(),none,false,none,
    .from (headers fun k f r => ⟨r.named,k,f,0#u64,r.start,r.size,r.link,r.info,r.align,r.stride⟩) (by simp [headers]; scalar_tac),names,
    .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,2#u16,0#u64,0#u64⟩,⟨7#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩] (by simp; scalar_tac),names,
    .new _,2#usize,⟨.new _,.new _,false⟩,.new _,(),0#usize,.new _,.new _,Array.repeat 17#usize 0#u32,.new _,
    .from [⟨6#u32,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac),.new _,.new _,0#u64,(),0#u64,false,(),false,false,false,false,.new _,.new _,.new _,none⟩
  rows n := if n = 1 then [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,8589934593#u64,0#i64⟩] else []

private def obj : GcFile Unit :=
  ⟨toStr "",none,data,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,.from (headers shdr') (by simp [headers]; scalar_tac),names,
    .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,2#u16,0#u64,0#u64⟩,⟨7#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩] (by simp; scalar_tac),names,
    .new _,2#usize,(),.new _,(),0#usize,.new _,.new _,Array.repeat 17#usize 0#u32,.new _,
    .from [⟨6#u32,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac),.new _,.from [(0#u8 : Std.U8),23#u8,23#u8,23#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac),
    0#u64,(),0#u64,false,(),false,false,false,false,.new _,.new _,.new _,none⟩

/-- The tables of relocations. The other functions that this translation leaves out are not needed. -/
private instance : bald_gc_closure.Calls Unit where
  function0 := ok
  function1 _ _ _ _ := ok (.Ok ())
  function2 _ t _ := ok (t,(0#u32,0#u64))
  function3 _ i := ok (.Ok (.Full (if i = 1#usize then .from [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,8589934593#u64,0#i64⟩] (by simp; scalar_tac) else .new _)))
  function4 _ := ok true
  function5 _ _ := fail .undef
  function6 _ _ := fail .undef
  function7 s _ := ok s
  function8 _ _ := ok none
  function9 _ _ _ := ok ()

private def bound : Binding Unit where
  globals := [⟨(),0#u32,.Section ⟨0#u32,2#u32⟩,0#u8,0#u8,0#u8,0#u8,.None,false,false,default⟩]
  files := [[0#u32]]
  dropped _ _ := false

private def sec (n : Std.U32) : GcSection := ⟨0#u32,n⟩

private def goes (sym : Nat) : Option GcSection := if sym = 2 then some (sec 1#u32) else none

private def graph (ring : bald_gc_closure.bald_gc_state.GroupRing) : bald_gc_closure.GcGraphView where
  files := .from [⟨.from [(2#u32 : Std.U32),2147483648#u32] (by simp; scalar_tac),
    .from [0#u32,0#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32] (by simp; scalar_tac)⟩] (by simp; scalar_tac)
  targets := .from [.from [(2#u64 : Std.U64)] (by simp; scalar_tac)] (by simp; scalar_tac)
  rings := .from [ring] (by simp; scalar_tac)

private def chunk : bald_gc_closure.bald_gc_section_scan.Chunk where
  starts := .from [0#u32,0#u32,2#u32,2#u32,2#u32,2#u32,2#u32] (by simp; scalar_tac)
  edges := .from [(2#u32 : Std.U32),2147483650#u32] (by simp; scalar_tac)
  referenced := .from [2#u32] (by simp; scalar_tac)
  collectable := .from [1#u32,2#u32,3#u32] (by simp; scalar_tac)
  pinned := .new _
  fdes := .new _
  personalities := .new _

open bald_gc_closure.bald_section_class in
private theorem noted_loaded {f : Std.U64} (mf : f ∈ [2#u64,3#u64,6#u64]) {n : Std.U8} (mn : n ∈ [97#u8,98#u8,99#u8]) (r : Rest) :
    ClassFacts.Noted (shdr' 1#u32 f r) (text n) 23#u8 := by
  refine .common ?_ (of_loaded r f mf) plain_name (free' r f mf n mn) ?_ ?_
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
    rcases mf with rfl | rfl | rfl <;> simp [ClassFacts.flagged,shdr']
  · simp [ClassFacts.framed,text,List.isPrefixOf]
  · simp [ClassFacts.straced,text]

private theorem noted_table {k : Std.U32} (mk : k ∈ [0#u32,2#u32,3#u32,4#u32]) (r : Rest) (n : Slice Std.U8) : ClassFacts.Noted (shdr' k 0#u64 r) n 0#u8 :=
  .other (of_table r k mk) (unread r k mk)

private theorem sections_are : obj.sections.val = headers shdr' := by simp [obj]
private theorem classes_are : obj.sec_class.val = [(0#u8 : Std.U8),23#u8,23#u8,23#u8,0#u8,0#u8,0#u8] := by simp [obj]
private theorem symbols_are : obj.symbols.val.map (·.st_shndx.val) = [0,2,1] := by simp [obj]

private theorem infos : info.sections.toList = [⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,64,16,0,0,0⟩,⟨2,1,3,80,16,0,0,0⟩,⟨3,1,2,96,16,0,0,0⟩,⟨4,4,0,112,48,5,1,24⟩,⟨5,2,0,160,72,6,2,24⟩,
    ⟨6,3,0,232,16,0,0,0⟩] := rfl

private theorem classed : Classed obj object info where
  rows si s at_ := by
    have name_ := congrArg (·[si]?) called
    rw [List.getElem?_map,Array.getElem?_toList,at_] at name_
    rw [← Array.getElem?_toList,infos] at at_
    rw [sections_are,classes_are]
    rcases si with _ | _ | _ | _ | _ | _ | _ | si
    all_goals simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,Option.some.injEq,reduceCtorEq,Option.map_some] at at_ name_
    · subst at_; exact ⟨_,.new _,_,rfl,rfl,rfl,by simpa using name_,rfl,noted_table (by simp) _ _⟩
    · subst at_; exact ⟨_,text 97#u8,_,rfl,rfl,rfl,by simpa [text] using name_,rfl,noted_loaded (by simp) (by simp) _⟩
    · subst at_; exact ⟨_,text 98#u8,_,rfl,rfl,rfl,by simpa [text] using name_,rfl,noted_loaded (by simp) (by simp) _⟩
    · subst at_; exact ⟨_,text 99#u8,_,rfl,rfl,rfl,by simpa [text] using name_,rfl,noted_loaded (by simp) (by simp) _⟩
    · subst at_; exact ⟨_,.new _,_,rfl,rfl,rfl,by simpa using name_,rfl,noted_table (by simp) _ _⟩
    · subst at_; exact ⟨_,.new _,_,rfl,rfl,rfl,by simpa using name_,rfl,noted_table (by simp) _ _⟩
    · subst at_; exact ⟨_,.new _,_,rfl,rfl,rfl,by simpa using name_,rfl,noted_table (by simp) _ _⟩
  asks := by
    rintro ⟨s,ms,on⟩
    rw [infos] at ms
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ms
    rcases ms with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd rfl on

private theorem homes (sym n : Nat) : SymbolEdge.homeOf obj sym = some n ↔ sym = 1 ∧ n = 2 ∨ sym = 2 ∧ n = 1 := by
  unfold SymbolEdge.homeOf
  rcases sym with _ | _ | _ | sym <;> simp [obj,SymbolEdge.home]

private theorem targets (sym n : Nat) : SymbolEdge.target obj sym = some n ↔ sym = 1 ∧ n = 2 ∨ sym = 2 ∧ n = 2^31 + 2 := by
  have homes := homes sym n
  unfold SymbolEdge.target
  rw [show obj.symbols.val.length = 3 by simp [obj],show obj.first_global.val = 2 by simp [obj]]
  rcases sym with _ | _ | _ | sym
  · simp [homes]
  · simp [homes]
  · simp
  · simp

private theorem sound : ScanRows.Sound obj where
  few := by simp [obj]
  row i s at_ far := by
    have := congrArg (·[i]?) symbols_are
    simp only [List.getElem?_map,at_,Option.map_some,far] at this
    rcases i with _ | _ | _ | i <;> simp at this
  sections i n mem := by have := (homes i n).mp mem; omega

open bald_gc_closure
open ScanRows ScanSection FileScan ChunkTables SymbolEdge

private def pairs : List bald_elf_abi.Rela := [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,8589934593#u64,0#i64⟩]
private def rowsAt (n : Nat) : List bald_elf_abi.Rela := if n = 1 then pairs else []

private theorem table (si : Std.Usize) {t : bald_reloc_records.Relocations} {rs} (load : bald_input_types.ObjectFile.relas_for obj si = ok (.Ok t))
    (reads : ScanSection.Reads t rs) : rs = rowsAt si.val := by
  have load := core.result.Result.Ok.inj (ok_injective (show ok _ = ok _ from load))
  subst load
  have : List.Forall₂ (fun x r => (ok x : Result bald_elf_abi.Rela) = ok r) _ rs := reads
  have same := List.forall₂_eq_eq_eq ▸ (this.imp fun _ _ h => ok_injective h : List.Forall₂ Eq _ rs)
  rw [← same]
  unfold rowsAt pairs
  by_cases one : si = 1#usize
  · subst one; simp
  · rw [ite_eq_right one,ite_eq_right fun h => one (UScalar.eq_of_val_eq (by simpa using h))]; simp

private theorem has_table (si : Std.Usize) : ∃ t, bald_input_types.ObjectFile.relas_for obj si = ok (.Ok t) ∧ ScanSection.Reads t (rowsAt si.val) := by
  refine ⟨_,rfl,?_⟩
  show List.Forall₂ (fun x r => (ok x : Result bald_elf_abi.Rela) = ok r) _ _
  unfold rowsAt pairs
  by_cases one : si = 1#usize
  · subst one; simp
  · rw [ite_eq_right one,ite_eq_right fun h => one (UScalar.eq_of_val_eq (by simpa using h))]; simp

private theorem named_by (n : Nat) : (rowsAt n).map symbolOf = if n = 1 then [1,2] else [] := by
  unfold rowsAt pairs
  split <;> simp [symbolOf]

/-- The words of a section's edges. -/
private def words (n : Nat) : Set Nat := {e | n = 1 ∧ (e = 2 ∨ e = 2^31 + 2)}

/-- What the scan has noted after `n` sections. -/
private def after (n : Nat) : Findings := ⟨if n = 0 then ∅ else words (n-1),{k | 2 ≤ n ∧ k = 2},{k | 1 ≤ k ∧ k ≤ 3 ∧ k < n},∅,[]⟩

private theorem step (si : Std.Usize) (low : si.val < 7) : Section obj si {after si.val with edges := ∅} (after (si.val+1)) := by
  have class_ : obj.sec_class.val[si.val]? = some (if 1 ≤ si.val ∧ si.val ≤ 3 then 23#u8 else 0#u8 : Std.U8) := by
    rw [classes_are]
    generalize si.val = n at low ⊢
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega
  have quiet : bald_section_class.features.NameFlags.binary_root obj.name_flags = ok false := by
    simp +decide [obj,bald_section_class.features.NameFlags.binary_root,lift]
  by_cases on : 1 ≤ si.val ∧ si.val ≤ 3
  case neg =>
    rw [ite_eq_right on] at class_
    refine ⟨_,_,_,_,class_,ClassFacts.source_is _,ClassFacts.alloc_is _,quiet,fun h => absurd h ?_,fun _ => ?_⟩
    · simp [ClassFacts.has,obj]
    · unfold after
      have : words si.val = ∅ := by ext e; simp [words]; omega
      simp only [Nat.add_sub_cancel,this,Nat.succ_ne_zero,ite_false,Findings.mk.injEq,true_and,and_true]
      constructor <;> ext k <;> simp <;> omega
  case pos =>
    rw [ite_eq_left on] at class_
    refine ⟨_,_,_,_,class_,ClassFacts.source_is _,ClassFacts.alloc_is _,quiet,fun _ => ⟨⟨false,false,false⟩,?_,?_⟩,fun h => absurd ?_ h⟩
    · unfold bald_gc_section_scan.section_facts
      rw [show Slice.index_usize obj.sec_class si = ok (23#u8 : Std.U8) by unfold Slice.index_usize; rw [show obj.sec_class[si]? = some _ from class_]]
      simp only [bind_ok,ClassFacts.name_is]
      simp +decide [ClassFacts.has]
    · obtain ⟨t,load,reads⟩ := has_table si
      refine ⟨t,_,(after (si.val+1)).seen,load,reads,?_⟩
      have made : ({n | ∃ r ∈ rowsAt si.val, wanted obj r = some n} : Set Nat) = words si.val := by
        ext n
        have : (∃ r ∈ rowsAt si.val, wanted obj r = some n) ↔ ∃ k ∈ (rowsAt si.val).map symbolOf, target obj k = some n := by simp [wanted]
        rw [Set.mem_ofPred_eq,this,named_by]
        simp only [targets,words,Set.mem_ofPred_eq]
        split <;> simp_all
      rw [made]
      unfold after
      simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false,Findings.mk.injEq,true_and,and_true,Set.empty_union,Bool.false_eq_true,false_and,or_false,
        not_false_eq_true]
      ext k; simp +decide [ClassFacts.has]; omega
    · simp +decide [ClassFacts.has]

private def rows : List (Set Nat) := [∅,words 0,words 1,words 2,words 3,words 4,words 5]

private theorem scanned : Scanned obj 7 0 ([],none_) (rows,after 7) := by
  have use (si : Std.Usize) (low : si.val < 7) {r fin} (rest : Scanned obj 7 (si.val+1) (r ++ [(after si.val).edges],after (si.val+1)) fin) :
      Scanned obj 7 si.val (r,after si.val) fin := .step low (step si low) rest
  have first : none_ = after 0 := by simp [none_,after]
  rw [first]
  exact use 0#usize (by decide) (use 1#usize (by decide) (use 2#usize (by decide) (use 3#usize (by decide) (use 4#usize (by decide)
    (use 5#usize (by decide) (use 6#usize (by decide) (.done (Nat.le_refl _))))))))

private theorem no_words {n : Nat} (h : n ≠ 1) : words n = ∅ := by ext e; simp [words,h]

private theorem row_is (n : Nat) (low : n < 7) : GraphEdges.rowOf rows (after 7) n = words n := by
  unfold GraphEdges.rowOf rows after
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega

private theorem before_two : DenseRank.before [4#u64] 2 = 0 := by decide

private theorem prepared : GraphEdges.Prepared obj [4#u64] chunk
    ⟨.from [(2#u32 : Std.U32),2147483648#u32] (by simp; scalar_tac),.from [0#u32,0#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32] (by simp; scalar_tac)⟩
    (.from [(2#u64 : Std.U64)] (by simp; scalar_tac)) goes rows (after 7) where
  scanned := by rw [show obj.sections.val.length = 7 by simp [sections_are,headers]]; exact scanned
  holds := by
    refine ⟨⟨[[],[],[2,2147483650],[],[],[],[],[]],by simp [chunk,GcEdgeWord.Edge.raw],?_,by simp [chunk],?_⟩,?_,?_,?_,by simp [after,chunk]⟩
    · have one : words 1 = ChunkTables.members [2,2147483650] := by ext e; simp [words]
      have none_ : (∅ : Set Nat) = ChunkTables.members [] := by simp [ChunkTables.members]
      simp only [rows,after,List.map_cons,List.map_nil,← one,← none_,List.cons_append,List.nil_append]
      simp [no_words]
    · intro k n at_
      simp only [chunk,Slice.from_val] at at_
      rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp at at_ <;> subst at_ <;> simp
    · ext k; simp [after,chunk]
    · ext k; simp [after,chunk]; omega
    · ext k; simp [after,chunk]
  covered E _ k n _ way mem := by
    rcases (targets k n).mp way with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp_all [obj,after]
  small := by simp [chunk]
  edges := by simp [chunk,DenseRank.Renumbered,GcEdgeWord.Edge.raw,before_two]
  offsets := by simp [chunk]
  slots n seen := by
    obtain rfl : n = 2 := by simpa [after] using seen
    exact ⟨by decide,(2#u64 : Std.U64),by simp [before_two],by simp [GcExpand.sectionOf,goes,sec]; exact ⟨rfl,rfl⟩⟩

private theorem holds {file : Nat} {old : ByteArray} {f : FileInfo} (h : BaldStage.Holds [object] file old f) : file = 0 ∧ old = object ∧ f = info := by
  rcases file with _ | file
  · obtain rfl := Option.some.inj h.1
    exact ⟨rfl,rfl,Except.ok.inj (h.2.symm.trans read)⟩
  · cases h.1

private theorem held : BaldStage.Holds [object] 0 object info := ⟨rfl,read⟩

private theorem no_group {s : Objects.Section} (ms : s ∈ info.sections.toList) : s.kind ≠ 17 ∧ s.flags &&& 0x80 = 0 := by
  rw [infos] at ms
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ms
  rcases ms with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem listed : BaldStage.Listed obj object info where
  headers := by rw [sections_are,infos]; simp [headers,shdr']
  groups := by
    rw [List.filter_eq_nil_iff.mpr fun s ms => by simp [(no_group ms).1]]
    simp [obj]
  machine := by simp [obj]
  ordered i := by
    constructor
    · rintro ⟨n,mn,_⟩; simp [obj] at mn
    · rintro ⟨s,at_,on⟩; exact absurd (no_group (by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_)).2 on
  asks := by simp [obj]
  links s ms on := absurd (no_group ms).2 on
  few := by simp [obj]

private theorem tidy_ : BaldStage.Tidy object info where
  single := by decide +kernel
  inside s ms kind := absurd kind (no_group ms).1

private theorem twin : BaldStage.Twin parsed.file obj where
  sections := by rw [sections_are]; simp [parsed,headers,shdr']
  symbols := by simp [parsed,obj]
  extended := by simp [parsed,obj]
  first := by simp [parsed,obj]
  groups := by simp [parsed,obj]

private theorem indexed : BaldStage.Indexed ⟨fun _ => 0,fun _ => 0⟩ parsed object info where
  shards _ := by show 0 < 16; decide
  metas := by
    rw [show info.symbols.toList.drop parsed.file.first_global.val = [⟨[95,115,116,97,114,116],1,16,0,0,0⟩] by simp [parsed]; rfl]
    simp [parsed]
  groups := by
    rw [List.filter_eq_nil_iff.mpr fun s ms => by simp [(no_group ms).1]]
    simp [parsed]
  order sh low := by
    refine ⟨0#u32,0#u32,?_,?_,?_⟩
    · interval_cases sh <;> rfl
    · interval_cases sh <;> rfl
    · simp [parsed]

private def start : List Nat := LinkReserved.ascii "_start"

private def defined (word : List Nat) : Option GcSection := if word = start then some (sec 1#u32) else none

private def reached (ring : bald_gc_state.GroupRing) : Set GcSection :=
  LateMarks.Least (fun s t => ChaseWaiting.Kept [] s t ∨ t ∈ GcExpand.leads (graph ring) s) (fun m => {t | ∃ s ∈ m, False})
    ({s | s ∈ ([] : List GcSection)} ∪ {s | s ∈ ([] : List GcSection) ∧ False} ∪ {s | s ∈ [sec 1#u32]} ∪ {s | s ∈ rootsOf defined (fun _ => []) [start]})

/-- The names that the link defines itself: none. -/
private def resolution : bald_gc_start_stop.bald_resolve_types.Resolution (σ := Unit) :=
  ⟨.new _,.new _,.new _,(),.new _,.new _,.new _,⟨.new _,none⟩,.new _,.new _,.new _,.new _,false,false,.new _,0#usize,.new _,.new _,.new _,.new _,.new _,
    .new _,.new _,.new _,.Resolved,⟨[]⟩,none,⟨[]⟩,⟨[]⟩,none,none,.new _,.new _,none,none,.new _⟩

private def mask : List Bool := [false,false,false,true,false,false,false]

private def work (ring : bald_gc_state.GroupRing) : GcWork Unit Unit where
  objs := [obj]
  graph := graph ring
  frames := []
  orders := []
  marker := none
  metadata _ _ := False
  resolution := resolution
  names := ⟨.new _,⟨[]⟩⟩
  markers := ⟨.new _,0#u64⟩
  wanted := ⟨bald_gc_start_stop.Names.Insts.Bald_gc_start_stopSelectionWanted.number,fun _ _ => ok ()⟩
  referrers := []
  targets := []
  pinned := []
  kept _ := False
  asked := [start]
  defined := defined
  selected _ := []
  entry := [sec 1#u32]
  marks := reached ring
  collectable n := n.1 = 0 ∧ 1 ≤ n.2 ∧ n.2 ≤ 3
  before _ := mask
  after _ := mask

private def live (file n : Nat) : Bool := !(file == 0 && n == 3)

/-- The ring of a file without groups leads nowhere. -/
private theorem alone {ring : bald_gc_state.GroupRing} (ran : bald_gc_state.group_ring obj = ok ring) (s : GcSection) : GcExpand.sibling (graph ring) s = none := by
  have ringed : Ringed Unit [object] (graph ring) := by
    intro file ring' at_
    have zero : file.val = 0 := by
      have := (List.getElem?_eq_some_iff.mp at_).choose
      simpa [graph] using this
    rw [zero] at at_ ⊢
    obtain rfl : ring = ring' := by simpa [graph] using at_
    exact ⟨object,info,held,obj,listed,tidy_,ran⟩
  cases at_ : GcExpand.sibling (graph ring) s with
  | none => rfl
  | some t =>
    obtain ⟨old,f,g,holds',mg,kind,_⟩ := ringed.sibling at_
    obtain ⟨_,rfl,rfl⟩ := holds holds'
    exact absurd kind (no_group mg).1

private theorem leads_are {ring : bald_gc_state.GroupRing} (ran : bald_gc_state.group_ring obj = ok ring) (n : Std.U32) (low : n.val < 7) (t : GcSection) :
    t ∈ GcExpand.leads (graph ring) (sec n) ↔ n.val = 1 ∧ (t = sec 2#u32 ∨ t = sec 1#u32) := by
  unfold GcExpand.leads
  rw [alone ran]
  simp only [Option.toList_none,List.append_nil]
  have row : GraphEdges.rowOf rows (after 7) (sec n).section.val = words n.val := row_is n.val low
  rw [GraphEdges.edges_lead (s := sec n) (by simp [graph,sec]) (by simp [graph,sec]) prepared
    (by rw [sections_are]; simpa [headers,sec] using low) (by
      rw [row]
      rintro e ⟨_,rfl | rfl⟩ high
      · omega
      · exact ⟨by simp [obj],(targets _ _).mpr (.inr ⟨rfl,rfl⟩)⟩),row]
  constructor
  · rintro ⟨e,⟨one,rfl | rfl⟩,word⟩ <;> refine ⟨one,?_⟩
    · unfold GraphEdges.Word at word
      rw [ite_eq_right (by decide)] at word
      exact .inl (spot_inj (by rw [spot,word.1,word.2]; rfl))
    · unfold GraphEdges.Word at word
      rw [ite_eq_left (by decide)] at word
      exact .inr (by simpa [goes] using word.symm)
  · rintro ⟨one,rfl | rfl⟩
    · refine ⟨2,⟨one,.inl rfl⟩,?_⟩
      unfold GraphEdges.Word
      rw [ite_eq_right (by decide)]
      exact ⟨rfl,rfl⟩
    · refine ⟨2^31+2,⟨one,.inr rfl⟩,?_⟩
      unfold GraphEdges.Word
      rw [ite_eq_left (by decide)]
      rfl

/-- The marks: `a`, where the program starts, and `b`, which it refers to. -/
private theorem marks_are {ring : bald_gc_state.GroupRing} (ran : bald_gc_state.group_ring obj = ok ring) (s : GcSection) :
    s ∈ reached ring ↔ s = sec 1#u32 ∨ s = sec 2#u32 := by
  unfold reached
  rw [LateMarks.least_reached fun _ _ => False]
  have next {n : Std.U32} (low : n.val < 7) {t : GcSection} : ((ChaseWaiting.Kept [] (sec n) t ∨ t ∈ GcExpand.leads (graph ring) (sec n)) ∨ False) ↔
      n.val = 1 ∧ (t = sec 2#u32 ∨ t = sec 1#u32) := by
    rw [leads_are ran n low]
    simp [ChaseWaiting.Kept]
  constructor
  · rintro ⟨r,root,way⟩
    have root : r = sec 1#u32 := by
      rcases root with ((h | h) | h) | h
      · cases h
      · cases h.1
      · simpa using h
      · simpa [rootsOf,defined] using h
    subst root
    induction way with
    | refl => exact .inl rfl
    | tail _ step ih =>
      rcases ih with rfl | rfl
      · exact ((next (by decide)).mp step).2.symm
      · cases ((next (by decide)).mp step).1
  · intro h
    refine ⟨sec 1#u32,.inl (.inr (by simp)),?_⟩
    rcases h with rfl | rfl
    · exact .refl
    · exact .single ((next (by decide)).mpr ⟨rfl,.inl rfl⟩)

private theorem loaded {n : Nat} {s : Objects.Section} (at_ : info.sections[n]? = some s) : s.flags &&& 2 ≠ 0 ↔ 1 ≤ n ∧ n ≤ 3 := by
  rw [← Array.getElem?_toList,infos] at at_
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  all_goals simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,Option.some.injEq,reduceCtorEq] at at_
  all_goals subst at_; decide

private theorem masks (n : Nat) : LinkOrderSweep.Has mask n ↔ n = 3 := by
  unfold LinkOrderSweep.Has mask
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp

private theorem goes_to {file : GcFileId} (zero : file.val = 0) : GoesTo [obj] [parsed] bound file.val goes := by
  intro sym t
  have of : bound.of [parsed] file.val sym = if sym = 2 then some bound.globals[0] else none := by
    rw [zero]
    unfold Binding.of
    rcases sym with _ | _ | _ | sym <;> simp [parsed,bound]
  rw [of]
  unfold goes
  by_cases two : sym = 2
  · simp only [two,ite_true,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨_,⟨0#u32,2#u32⟩,obj,rfl,rfl,rfl,rfl,(homes _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
    · rintro ⟨g,s,o,rfl,def_,there,file_,home⟩
      obtain rfl : (⟨0#u32,2#u32⟩ : bald_output_apply_types.bald_input_types.InputSymbolId) = s := by simpa [bound] using def_
      obtain rfl : obj = o := by simpa using there
      rcases (homes _ _).mp home with ⟨no,_⟩ | ⟨_,one⟩
      · cases no
      · exact spot_inj (Prod.ext file_.symm one.symm)
  · simp [two]

private theorem file_driven {ring : bald_gc_state.GroupRing} (ran : bald_gc_state.group_ring obj = ok ring) (file : GcFileId) (zero : file.val = 0) :
    GcFileDriven (work ring) [parsed] bound file object info obj where
  classed := classed
  sound := sound
  inside sym n h := by
    rw [sections_are]
    rcases (homes _ _).mp h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [headers]
  first := by
    cases h : target obj 0 with
    | none => rfl
    | some n => rcases (targets _ _).mp h with ⟨no,_⟩ | ⟨no,_⟩ <;> cases no
  rows si t rs load reads sym some_ := by
    rw [table si load reads]
    have left : (∃ r ∈ rowsAt si.val, symbolOf r = sym) ↔ sym ∈ (rowsAt si.val).map symbolOf := by simp
    have right : (∃ q ∈ info.sections.toList, q.relocations = true ∧ q.info = si.val ∧ sym ∈ Edited.symbolsOf object q) ↔ si.val = 1 ∧ sym ∈ [1,2] := by
      constructor
      · rintro ⟨q,mq,rel,is,used⟩
        rw [infos] at mq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mq
        rcases mq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rel (by decide) | exact ⟨is.symm,by rw [← uses]; exact used⟩
      · rintro ⟨one,h⟩
        exact ⟨⟨4,4,0,112,48,5,1,24⟩,by rw [infos]; simp,rfl,one.symm,by rw [uses]; exact h⟩
    rw [left,right,named_by]
    split <;> simp_all
  machine := listed.machine
  ordered := listed.ordered
  asks := listed.asks
  few := listed.few
  members s ms kind := absurd kind (no_group ms).1
  owners s ms _ on := absurd (no_group ms).2 on
  ring ring' at_ := by
    rw [zero] at at_
    obtain rfl : ring = ring' := by simpa [work,graph] using at_
    exact ran
  scan := by
    refine ⟨goes,rows,after 7,⟨_,_,_,_,by rw [zero]; simp [work,graph],by rw [zero]; simp [work,graph],prepared⟩,goes_to zero,?_,
      [0#u32],[0#u32],by rw [zero]; rfl,rfl,?_⟩
    · intro si s at_ frame
      have ms : s ∈ info.sections.toList := by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_
      exfalso
      have none_ : (info.sections.toList.any fun s => Edited.unwinds object info s ||
          (Edited.called object info s).any fun w => (LinkReserved.ascii ".eh_frame.").isPrefixOf w) = false := by decide +kernel
      have := (List.any_eq_false.mp none_) s ms
      rcases frame with yes | ⟨w,is,yes⟩
      · simp [yes] at this
      · simp [is,yes] at this
    · intro a k _
      constructor
      · intro no; cases no
      · rintro ⟨_,e,_,_,no⟩
        simp [MarkerRefs.markOf,MarkerRefs.lookup,MarkerRefs.rowsOf,work] at no
  masked := by
    refine ⟨fun n ⟨s,at_,on⟩ => ?_,fun n => ?_⟩
    · have low := (loaded at_).mp on
      show LinkOrderSweep.Has mask n ↔ _
      rw [masks]
      have marked : (∃ s ∈ (work ring).marks, spot s = (file.val,n)) ↔ n = 1 ∨ n = 2 := by
        constructor
        · rintro ⟨s,ms,is⟩
          rcases (marks_are ran s).mp ms with rfl | rfl
          · exact .inl (congrArg Prod.snd is).symm
          · exact .inr (congrArg Prod.snd is).symm
        · rintro (rfl | rfl)
          · exact ⟨_,(marks_are ran _).mpr (.inl rfl),by rw [zero]; rfl⟩
          · exact ⟨_,(marks_are ran _).mpr (.inr rfl),by rw [zero]; rfl⟩
      rw [marked]
      simp only [bound,Bool.false_eq_true,false_or,work,zero,true_and]
      omega
    · show LinkOrderSweep.Has mask n ↔ LinkOrderSweep.Goes _ (LinkOrderSweep.Has mask) n
      constructor
      · exact .first
      · rintro (h | @⟨_,o,own,_⟩)
        · exact h
        · exfalso
          unfold LinkOrderSweep.owner at own
          obtain ⟨h,at_,own⟩ := Option.bind_eq_some_iff.mp own
          rw [sections_are] at at_
          rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [headers] at at_ <;> subst at_ <;> simp [shdr'] at own

private theorem named_start : ∀ sym y, info.symbols[sym]? = some y → y.binding ≠ 0 → sym = 2 ∧ y.name = start := by
  intro sym y at_ global
  rcases sym with _ | _ | _ | sym
  · obtain rfl := Option.some.inj at_; exact absurd rfl global
  · obtain rfl := Option.some.inj at_; exact absurd rfl global
  · obtain rfl := Option.some.inj at_; exact ⟨rfl,by decide⟩
  · cases at_

private theorem leads_start {file sym : Nat} {n : Place} (zero : file = 0) (two : sym = 2) : Leads [parsed] bound file sym n ↔ n = (0,1) := by
  subst zero two
  have made : Leads [parsed] bound 0 2 (0,1) :=
    .global (g := bound.globals[0]) (s := ⟨0#u32,2#u32⟩) (u := parsed) (x := ⟨7#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩) (v := 2#usize) (k := 1#u32)
      (by simp [Binding.of,parsed,bound]) rfl rfl (by simp [parsed]) rfl
      (by simp +decide [bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx,parsed,Slice.index_usize,bald_output_apply_types.bald_elf_types.SHN_XINDEX])
  refine ⟨fun h => ?_,fun h => h ▸ made⟩
  cases h with
  | own here low => obtain rfl := Option.some.inj here; exact absurd low (by simp [parsed])
  | global of_ def_ here row v_ ran =>
    generalize ((0 : Nat),1) = p at made
    cases made with
    | own here low => obtain rfl := Option.some.inj here; exact absurd low (by simp [parsed])
    | global of' def' here' row' v' ran' =>
      obtain rfl := Option.some.inj (of_.symm.trans of')
      obtain rfl := bald_output_apply_types.bald_resolve_types.Definition.Section.inj (def_.symm.trans def')
      obtain rfl := Option.some.inj (here.symm.trans here')
      obtain rfl := Option.some.inj (row.symm.trans row')
      obtain rfl := UScalar.eq_of_val_eq (v_.trans v'.symm)
      obtain rfl := ok_injective (ran.symm.trans ran')
      rfl

private theorem shown {n : Place} {old f s name_} (shows : Shows [object] n old f s name_) : n.1 = 0 ∧ old = object ∧ f = info ∧ 1 ≤ n.2 ∧ n.2 ≤ 3 ∧
    info.sections[n.2]? = some s := by
  obtain ⟨zero,rfl,rfl⟩ := holds shows.holds
  have at_ := (BaldStage.numbered read shows.here).2.1
  rw [shows.index] at at_
  have low := (loaded at_).mp shows.loaded
  exact ⟨zero,rfl,rfl,low.1,low.2,at_⟩

private theorem pins : Pinned [object] (fun n => bound.dropped n.1 n.2 = true) [] fun _ => False where
  noted n old f s name_ shows := by
    obtain ⟨_,rfl,rfl,low,high,at_⟩ := shown shows
    have is := shows.named
    have name' := congrArg (·[n.2]?) called
    rw [List.getElem?_map,Array.getElem?_toList,at_,Option.map_some,is] at name'
    rw [← Array.getElem?_toList,infos] at at_
    rcases n with ⟨a,n⟩
    dsimp only at low high at_ name'
    have rest : Rest := ⟨0#u32,0#u32,0#u32,0#u64,0#u64,0#u64,0#u64⟩
    have three : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases three with rfl | rfl | rfl
    all_goals simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at at_ name'
    all_goals subst at_ name'
    · exact ⟨text 97#u8,shdr 1#u32 6#u64 rest,⟨by simp [SectionPins.bytes,text],rfl,rfl⟩,fun yes => by rw [free rest _ (by simp) _ (by simp)] at yes; exact Bool.noConfusion (ok_injective yes)⟩
    · exact ⟨text 98#u8,shdr 1#u32 3#u64 rest,⟨by simp [SectionPins.bytes,text],rfl,rfl⟩,fun yes => by rw [free rest _ (by simp) _ (by simp)] at yes; exact Bool.noConfusion (ok_injective yes)⟩
    · exact ⟨text 99#u8,shdr 1#u32 2#u64 rest,⟨by simp [SectionPins.bytes,text],rfl,rfl⟩,fun yes => by rw [free rest _ (by simp) _ (by simp)] at yes; exact Bool.noConfusion (ok_injective yes)⟩
  answer _ mem := by cases mem
  named _ mem := by cases mem

private theorem worded : Worded [object] [parsed] bound [start] defined fun _ => [] where
  finds file old f sym y n w hold row global mw _ leads _ _ := by
    obtain ⟨zero,rfl,rfl⟩ := holds hold
    obtain ⟨two,_⟩ := named_start sym y row global
    obtain rfl := (leads_start zero two).mp leads
    obtain rfl : w = start := by simpa using mw
    exact ⟨sec 1#u32,by simp [defined],rfl⟩
  found w _ t is := by
    unfold defined at is
    split at is
    case isFalse => cases is
    rename_i same
    subst same
    obtain rfl := Option.some.inj is
    exact ⟨0,object,info,2,_,held,rfl,by decide,by decide +kernel,(leads_start rfl rfl).mpr rfl,object,info,⟨1,1,6,64,16,0,0,0⟩,held,by rw [infos]; simp,rfl,by decide⟩
  picks _ _ _ mem := by cases mem

private theorem started : Started (σ := Unit) resolution ⟨.new _,⟨[]⟩⟩ ⟨.new _,0#u64⟩ [object] [parsed] bound where
  numbered q k := by simp
  good := ⟨by simp [MarkerRefs.rowsOf],by simp [MarkerRefs.rowsOf]⟩
  listed := ⟨[],⟨by simp,by simp [resolution]⟩,by simp [MarkerRefs.rowsOf]⟩
  ordinary _ mem := by simp [resolution] at mem
  same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at_ := by simp [resolution] at at_
  made _ _ _ _ _ _ _ id g _ _ _ _ _ _ _ _ at_ open_ := by
    exfalso
    have mem := List.mem_of_getElem? at_
    simp only [bound,List.mem_cons,List.not_mem_nil,or_false] at mem
    subst mem
    simp [Open] at open_

/-- **All that `GcDriven` asks holds for this link**: `a` and `b` stay, and `c` goes. -/
theorem driven : ∃ (ring : bald_gc_state.GroupRing), GcDriven (work ring) [object] [parsed] bound [start] live := by
  obtain ⟨ring,ran,_⟩ := listed.ring tidy_
  refine ⟨ring,?_⟩
  have sole {file : Nat} {o : GcFile Unit} (at_ : [obj][file]? = some o) : file = 0 ∧ o = obj := by
    rcases file with _ | file
    · exact ⟨rfl,(Option.some.inj at_).symm⟩
    · cases at_
  exact {
    twins := .cons twin .nil
    indexed := ⟨⟨fun _ => 0,fun _ => 0⟩,fun file u old f here hold => by
      obtain ⟨rfl,rfl,rfl⟩ := holds hold
      obtain rfl := Option.some.inj here
      exact indexed⟩
    count := by simp [work,graph]
    few := ⟨by decide,by simp [parsed,headers]⟩
    short := fun file sym g of_ => by
      unfold Binding.of at of_
      obtain ⟨u,here,_⟩ := Option.bind_eq_some_iff.mp of_
      refine ⟨u,here,?_⟩
      rcases file with _ | file
      · obtain rfl := Option.some.inj here
        rcases sym with _ | _ | _ | sym <;> simp [parsed,bound] at of_ ⊢
      · cases here
    files := fun file old f o hold at_ => by
      obtain ⟨zero,rfl,rfl⟩ := holds hold
      obtain ⟨_,rfl⟩ := sole at_
      exact file_driven ran file zero
    silent := by simp [work]
    orders := fun G => by
      refine ⟨fun mem => (List.not_mem_nil mem).elim,?_⟩
      rintro ⟨fi,o,at_,made⟩
      obtain ⟨_,rfl⟩ := sole at_
      simp +decide [bald_gc_unwind.link_order_group,obj,bald_elf_types.EM_ARM] at made
    marker := by simp [work]
    metadata := fun _ _ no => no.elim
    started := started
    asks := rfl
    selected := fun some_ => absurd (by simp [work,spelled]) some_
    refer := by simp [work]
    picked := by simp [work]
    plain := by simp [work,spelled]
    pins := pins
    worded := worded
    all := by simp [work]
    only_ := by simp [work]
    entry := by simp [work,rootsOf,defined]
    marks := rfl
    collects := fun n old f s name_ shows _ _ => by
      obtain ⟨zero,_,_,low,high,_⟩ := shown shows
      exact ⟨zero,low,high⟩
    live := fun file n => by
      show live file n = true ↔ ¬(Real [parsed] (file,n) ∧ LinkOrderSweep.Has mask n)
      rw [masks]
      have real : Real [parsed] (file,n) ↔ file = 0 ∧ n < 7 := by
        unfold Real
        rcases file with _ | file <;> simp [parsed,headers]
      rw [real]
      simp [live]
      omega }

#print axioms driven
end DrivenWitness
