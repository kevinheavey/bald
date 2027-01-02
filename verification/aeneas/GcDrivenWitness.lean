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

private def shdr (kind : Std.U32) (flags : Std.U64) (r : Rest) : bald_gc_mark.bald_elf_abi.Shdr :=
  ⟨r.named,kind,flags,0#u64,r.start,r.size,r.link,r.info,r.align,r.stride⟩

private theorem bitAlloc : bald_gc_mark.bald_elf_types.SHF_ALLOC = ok 2#u64 := by rw [bald_gc_mark.bald_elf_types.SHF_ALLOC,Straight.shl _ _ (by decide)]; rfl
private theorem bitMerge : bald_gc_mark.bald_elf_types.SHF_MERGE = ok 16#u64 := by rw [bald_gc_mark.bald_elf_types.SHF_MERGE,Straight.shl _ _ (by decide)]; rfl
private theorem bitRetain : bald_gc_mark.bald_section_class.SHF_GNU_RETAIN = ok 2097152#u64 := by
  rw [bald_gc_mark.bald_section_class.SHF_GNU_RETAIN,bald_gc_mark.bald_elf_types.SHF_GNU_RETAIN,Straight.shl _ _ (by decide)]; rfl
open bald_gc_mark.bald_section_class in
private theorem of_loaded (r : Rest) : ∀ f ∈ [2#u64,3#u64,6#u64], SectionClass.of (shdr 1#u32 f r) = ok 7#u8 := by
  intro f mf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
  rcases mf with rfl | rfl | rfl
  all_goals
    simp +decide only [SectionClass.of,bitAlloc,bitMerge,bitRetain,lift,bind_ok,shdr,ite_false,ite_true,SectionClass.ALLOC,SectionClass.MERGE,
      SectionClass.COPIED,SectionClass.NAMED,SectionClass.GC_PINNED,bald_gc_mark.bald_elf_types.SHT_PROGBITS,bald_gc_mark.bald_elf_types.SHT_NOTE]
    rfl
open bald_gc_mark.bald_section_class in
private theorem of_table (r : Rest) : ∀ k ∈ [0#u32,2#u32,3#u32,4#u32], SectionClass.of (shdr k 0#u64 r) = ok 0#u8 := by
  intro f mf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
  rcases mf with rfl | rfl | rfl | rfl
  all_goals
    simp +decide only [SectionClass.of,bitAlloc,bitMerge,bitRetain,lift,bind_ok,shdr,ite_false,ite_true,SectionClass.ALLOC,SectionClass.MERGE,
      SectionClass.COPIED,SectionClass.NAMED,SectionClass.GC_PINNED,bald_gc_mark.bald_elf_types.SHT_PROGBITS,bald_gc_mark.bald_elf_types.SHT_NOTE]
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
    simp +decide only [bald_gc_mark.bald_section_class.is_pinned,bitRetain,Straight.shl,lift,shdr,bind_ok,ite_true,ite_false,core.slice.Slice.first,letters,dots]
    simp +decide [bald_gc_mark.bald_section_class.unlinked_patchable_entries,bald_gc_mark.bald_elf_types.SHF_LINK_ORDER,Straight.shl,lift,text,
      core.array.equality.SliceArray.eq]))

/-- None of them is pinned. -/
private theorem free (r : Rest) : ∀ f ∈ [2#u64,3#u64,6#u64], ∀ n ∈ [97#u8,98#u8,99#u8], bald_gc_mark.bald_section_class.is_pinned (text n) (shdr 1#u32 f r) = ok false := by
  unpinned

open bald_gc_mark.bald_section_class in
private theorem plain_name : SectionClass.with_plain_gc_name 7#u8 = ok 23#u8 := by
  unfold SectionClass.with_plain_gc_name
  simp +decide [ClassFacts.alloc_is,massert,lift,SectionClass.GC_NAMED,ClassFacts.has]

open bald_gc_mark.bald_section_class in
private theorem unread (r : Rest) : ∀ k ∈ [0#u32,2#u32,3#u32,4#u32], SectionClass.gc_candidate 0#u8 (shdr k 0#u64 r) = ok false := by
  intro f mf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
  unfold SectionClass.gc_candidate
  rw [ClassFacts.alloc_is]
  rcases mf with rfl | rfl | rfl | rfl
  all_goals
    simp +decide [bald_gc_mark.bald_section_class.gc_source_header,ClassFacts.has,bitAlloc,bitRetain,bald_gc_mark.bald_elf_types.SHF_LINK_ORDER,
      Straight.shl,lift,shdr,bald_gc_mark.bald_elf_types.SHT_NOTE]

/-! Bald's tables for it. -/

instance : bald_output_apply_types.Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,fun _ => ok (.new _)⟩
private instance : bald_gc_mark.Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
private instance : bald_gc_start_stop.Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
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
    .new _,2#usize,none,⟨.new _,.new _,false,.new _⟩,.new _,(),0#usize,.new _,.new _,Array.repeat 17#usize 0#u32,.new _,
    .from [⟨6#u32,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac),.new _,.new _,0#u64,(),0#u64,false,(),false,false,false,false,.new _,.new _,.new _,none⟩
  rows n := if n = 1 then [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,8589934593#u64,0#i64⟩] else []

private def obj : GcFile Unit :=
  ⟨toStr "",none,data,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,.from (headers shdr) (by simp [headers]; scalar_tac),names,
    .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,2#u16,0#u64,0#u64⟩,⟨7#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩] (by simp; scalar_tac),names,
    .new _,2#usize,none,(),.new _,(),0#usize,.new _,.new _,Array.repeat 17#usize 0#u32,.new _,
    .from [⟨6#u32,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac),.new _,.from [(0#u8 : Std.U8),23#u8,23#u8,23#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac),
    0#u64,(),0#u64,false,(),false,false,false,false,.new _,.new _,.new _,none⟩

/-- The tables of relocations. The other functions that this translation leaves out are not needed. -/
private instance : bald_gc_mark.Calls Unit where
  function0 := by intros; exact fail .undef -- size_of
  function1 := by intros; exact fail .undef -- align_of
  function2 := by intros; exact fail .undef -- needs_drop
  function3 := by intros; exact fail .undef -- fmt
  function4 := by intros; exact fail .undef -- fmt
  function5 := by intros; exact fail .undef -- new
  function6 := by intros; exact fail .undef -- into_inner
  function7 := by intros; exact fail .undef -- store
  function8 := by intros; exact fail .undef -- ext_context
  function9 := by intros; exact fail .undef -- ext_context
  function10 := by intros; exact fail .undef -- decode_for
  function11 := by intros; exact fail .undef -- get
  function12 _ _ _ _ := ok (.new _) -- drain_pre
  function13 _ _ _ _ := ok ()
  function14 _ _ := ok none
  function15 _ _ _ := ok ()
  function16 := by intros; exact fail .undef -- cast_slice
  function17 := fail .undef -- has_popcnt
  function18 _ := ok false -- LinkStorage.lld_input_validation
  function19 := by intros; exact fail .undef -- section_name
  function20 := ok
  function21 _ _ _ _ := ok (.Ok ())
  function22 _ t _ := ok (t,(0#u32,0#u64))
  function23 _ := ok true
  function24 := fail .undef -- current_num_threads
  function25 _ i := ok (.Ok (.Full (if i = 1#usize then .from [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,8589934593#u64,0#i64⟩] (by simp; scalar_tac) else .new _)))
  function26 _ _ := fail .undef
  function27 _ _ _ _ := ok none -- frame_run
  function28 _ _ := fail .undef
  function29 s _ := ok s
  function30 := by intros; exact fail .undef -- record_gcpre
  function31 := by intros; exact fail .undef -- gcpre
  function32 := by intros; exact fail .undef -- read

private def bound : Binding Unit where
  globals := [⟨(),0#u32,.Section ⟨0#u32,2#u32⟩,0#u8,0#u8,0#u8,0#u8,.None,false,false,default⟩]
  files := [[0#u32]]
  dropped _ _ := false

private def sec (n : Std.U32) : GcSection := ⟨0#u32,n⟩

private def goes (sym : Nat) : Option GcSection := if sym = 2 then some (sec 1#u32) else none

private def graph (ring : bald_gc_mark.bald_gc_state.GroupRing) : bald_gc_mark.bald_gc_closure.GcGraphView where
  files := .from [⟨.from [(2#u32 : Std.U32),2147483648#u32] (by simp; scalar_tac),
    .from [0#u32,0#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32] (by simp; scalar_tac),.new _⟩] (by simp; scalar_tac)
  targets := .from [.from [(2#u64 : Std.U64)] (by simp; scalar_tac)] (by simp; scalar_tac)
  rings := .from [ring] (by simp; scalar_tac)

private def chunk : bald_gc_mark.bald_gc_section_scan.Chunk where
  starts := .from [0#u32,0#u32,2#u32,2#u32,2#u32,2#u32,2#u32] (by simp; scalar_tac)
  edges := .from [(2#u32 : Std.U32),2147483650#u32] (by simp; scalar_tac)
  referenced := .from [2#u32] (by simp; scalar_tac)
  collectable := .from [1#u32,2#u32,3#u32] (by simp; scalar_tac)
  pinned := .new _
  fdes := .new _
  personalities := .new _

open bald_gc_mark.bald_section_class in
private theorem noted_loaded {f : Std.U64} (mf : f ∈ [2#u64,3#u64,6#u64]) {n : Std.U8} (mn : n ∈ [97#u8,98#u8,99#u8]) (r : Rest) :
    ClassFacts.Noted (shdr 1#u32 f r) (text n) 23#u8 := by
  refine .common ?_ (of_loaded r f mf) plain_name (free r f mf n mn) ?_ ?_
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
    rcases mf with rfl | rfl | rfl <;> simp [ClassFacts.flagged,shdr]
  · simp [ClassFacts.framed,text,List.isPrefixOf]
  · simp [ClassFacts.straced,text]

private theorem noted_table {k : Std.U32} (mk : k ∈ [0#u32,2#u32,3#u32,4#u32]) (r : Rest) (n : Slice Std.U8) : ClassFacts.Noted (shdr k 0#u64 r) n 0#u8 :=
  .other (of_table r k mk) (unread r k mk)

private theorem sections_are : obj.sections.val = headers shdr := by simp [obj]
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

open bald_gc_mark bald_gc_mark.bald_gc_closure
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

private theorem before_two : DenseRank.before [4#u64] 2 = 0 := by decide

open bald_gc_mark.bald_gc_pre (Writers)
open bald_gc_mark.bald_gc_section_scan
open WriterTables PreparedScan
/-- The rest of the rows of a section, from here. -/
private abbrev rowsFrom {S σ : Type} [Foreign σ] (sink : Sink S) (o : bald_input_types.ObjectFile (σ := σ)) (iter : core.slice.iter.Iter bald_elf_abi.Rela) (s : S)
    (f : EdgeFilter) (m : Std.U32 × Std.U64) :=
  scan_rows_loop bald_elf_abi.Rela.Insts.Bald_gc_section_scanRow sink o iter o.cache_record o.e_machine o.elf32 o.big_endian o.e_flags o.origin o.name_flags
    o.section_features o.common_storage o.has_deplibs o.attributes_section o.first_global o.local_frames o.relas o.alloc_rela_count o.copied_bytes o.section_sizes o.merge_bytes
    o.versioned_globals o.symbol_features o.has_merge_symbol o.may_have_link_order o.unknown_alloc_type o.nonalloc_relocations o.decompressed s f m

private theorem row_step {S σ : Type} [Foreign σ] {sink : Sink S} {o : bald_input_types.ObjectFile (σ := σ)} {rows : Slice bald_elf_abi.Rela} {i : Nat} {r s s' f f' m m' t}
    (at_ : rows.val[i]? = some r) (scan : scan_row sink o r f s = ok (f',s')) (wide : widen m r = ok m') (rest : rowsFrom sink o ⟨rows,i+1⟩ s' f' m' = ok t) :
    rowsFrom sink o ⟨rows,i⟩ s f m = ok t := by
  obtain ⟨low,is⟩ := List.getElem?_eq_some_iff.mp at_
  unfold rowsFrom scan_rows_loop at rest ⊢
  have next : core.slice.iter.IteratorSliceIter.next ⟨rows,i⟩ = ok (some r,⟨rows,i+1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next,low]
    exact is
  rw [LoopRounds.more (y := (⟨rows,i+1⟩,s',f',m'))]
  · exact rest
  · simp only [scan_rows_loop.body,next,bald_elf_abi.Rela.Insts.Bald_gc_section_scanRow.rela,bind_ok]
    refine Eq.trans (congrArg (Bind.bind · _) scan) ?_
    exact Eq.trans (Straight.pass rfl _) (Straight.pass wide _)

private theorem row_end {S σ : Type} [Foreign σ] {sink : Sink S} {o : bald_input_types.ObjectFile (σ := σ)} {rows : Slice bald_elf_abi.Rela} {i : Nat} {s f m}
    (past : rows.val.length ≤ i) : rowsFrom sink o ⟨rows,i⟩ s f m = ok (m,s) := by
  unfold rowsFrom scan_rows_loop
  rw [loop]
  simp [scan_rows_loop.body,core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr past]

private def empty : Writers :=
  ⟨⟨.from (List.replicate 8 0#u32) (by simp; scalar_tac),0#usize⟩,⟨.from [(0#u32 : Std.U32),0#u32] (by simp; scalar_tac),0#usize⟩,
    ⟨.from [0#u64] (by simp; scalar_tac),3#usize⟩,⟨.from [0#u64] (by simp; scalar_tac),7#usize⟩,.new _,.new _,.new _⟩

private theorem class_at (si : Std.Usize) (c : Std.U8) (h : obj.sec_class.val[si.val]? = some c) : Slice.index_usize obj.sec_class si = ok c := by
  unfold Slice.index_usize; rw [show obj.sec_class[si]? = some c from h]
private theorem header_at (si : Std.Usize) (c) (h : obj.sections.val[si.val]? = some c) : Slice.index_usize obj.sections si = ok c := by
  unfold Slice.index_usize; rw [show obj.sections[si]? = some c from h]

/-- A section that GC does not read. -/
private theorem skipped (si : Std.Usize) (w : Writers) (low : si.val < 7) (off : ¬(1 ≤ si.val ∧ si.val ≤ 3)) :
    scan_section writers obj si w = ok (.Ok (),w) := by
  have class_ : obj.sec_class.val[si.val]? = some 0#u8 := by
    rw [classes_are]
    generalize si.val = n at low off ⊢
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> first | rfl | omega
  obtain ⟨h,at_,flags⟩ : ∃ h, obj.sections.val[si.val]? = some h ∧ h.sh_flags = 0#u64 := by
    rw [sections_are]
    generalize si.val = n at low off ⊢
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> first | exact ⟨_,rfl,rfl⟩ | omega
  have start : start_section writers obj si w = ok (.Nothing,w) := by
    unfold start_section
    rw [class_at si _ class_]
    simp +decide only [bind_ok,ClassFacts.source_is,ClassFacts.has]
    simp [obj]
  unfold scan_section scan_section_walk
  rw [start]
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,header_at si h at_]
  simp only [show bald_input_relocations.RelaTables.deferred_checks obj.relas = ok true from rfl,bind_ok,ite_true,bitAlloc,lift,flags]
  simp +decide

/-- One of the three loaded sections. -/
private theorem begun (si : Std.Usize) (w w' : Writers) (on : 1 ≤ si.val ∧ si.val ≤ 3) (free : writers.collectable w si = ok w') :
    start_section writers obj si w = ok (.Rows,w') := by
  have class_ : obj.sec_class.val[si.val]? = some 23#u8 := by
    rw [classes_are]
    generalize si.val = n at on ⊢
    rcases n with _ | _ | _ | _ | n <;> first | rfl | omega
  have facts : section_facts obj si = ok (false,false,false) := by
    unfold section_facts
    rw [class_at si _ class_]
    simp only [bind_ok,ClassFacts.name_is]
    simp +decide [ClassFacts.has]
  unfold start_section
  rw [class_at si _ class_]
  simp +decide only [bind_ok,ClassFacts.source_is,ClassFacts.alloc_is,ClassFacts.has,ite_true,facts,uncurry,
    show bald_section_class.features.NameFlags.binary_root obj.name_flags = ok false by simp +decide [obj,bald_section_class.features.NameFlags.binary_root,lift],
    free]
  simp only [Bool.false_eq_true,ite_false,bind_ok]
  rw [free,bind_ok]

private theorem table_at (si : Std.Usize) : bald_input_types.ObjectFile.relas_for obj si = ok (.Ok (.Full
    (if si = 1#usize then .from [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,8589934593#u64,0#i64⟩] (by simp; scalar_tac) else .new _))) := rfl

/-- One of those without relocations. -/
private theorem quiet_ (si : Std.Usize) (w w' : Writers) (on : si.val = 2 ∨ si.val = 3) (free : writers.collectable w si = ok w') :
    scan_section writers obj si w = ok (.Ok (),w') := by
  obtain ⟨h,at_⟩ : ∃ h, obj.sections.val[si.val]? = some h := ⟨_,List.getElem?_eq_getElem (by simp [sections_are,headers]; omega)⟩
  have other : si ≠ 1#usize := by rintro rfl; simp at on
  have none_ : bald_input_types.ObjectFile.relas_for obj si = ok (.Ok (.Full (.new _))) := by rw [table_at,ite_eq_right other]
  unfold scan_section scan_section_walk
  rw [begun si w w' (by omega) free]
  simp only [bind_ok,uncurry,none_,core.result.Result.Insts.CoreOpsTry.branch]
  rw [ite_eq_left (UScalar.eq_of_val_eq (by simp) : Slice.len (.new bald_elf_abi.Rela) = 0#usize)]
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,header_at si h at_,bitAlloc,lift,
    show bald_input_relocations.RelaTables.deferred_checks obj.relas = ok true from rfl,ite_true,
    bald_reloc_records.Relocations.is_empty,bald_reloc_records.Relocations.len]
  rw [show Slice.len (.new bald_elf_abi.Rela) = 0#usize from UScalar.eq_of_val_eq (by simp)]
  split <;> simp

/-- The contents of the tables. -/
private structure Shape (w : Writers) (offsets : List Std.U32) (next : Nat) (edges : List bald_gc_edges.GcEdge) (initialized : Nat) (used : Std.U64) : Prop where
  offsets : w.offsets.offsets.val = offsets
  next : w.offsets.next.val = next
  edges : w.edges.edges.val = edges
  initialized : w.edges.initialized.val = initialized
  used : w.referenced.words.val = [used]
  room : w.referenced.bit_count.val = 3 ∧ w.collectable.bit_count.val = 7
  free : ∃ x, w.collectable.words.val = [x]
  others : w.pinned.val = [] ∧ w.fdes.val = []

private theorem marks {b : bald_gc_pre.PackedBitmapMut} {n : Std.Usize} {x : Std.U64} (one : b.words.val = [x]) (low : n.val < b.bit_count.val) (few : b.bit_count.val ≤ 64) :
    ∃ b' back, bald_gc_pre.PackedBitmapMut.mark b n = ok (b',back) ∧ b'.words.val = [⟨x.bv ||| 1#64 <<< n.val⟩] ∧ b'.bit_count = b.bit_count := by
  obtain ⟨i,div_,i_⟩ := Straight.result (Std.Usize.div_spec n (y := 64#usize) (by simp))
  obtain ⟨j,rem_,j_⟩ := Straight.result (Std.Usize.rem_spec n (y := 64#usize) (by simp))
  have i_ : i.val = 0 := by simp at i_; omega
  have j_ : j.val = n.val := by simp at j_; omega
  have up : (1#u64 <<< j : Result Std.U64) = ok ⟨1#64 <<< n.val⟩ := by
    change UScalar.shiftLeft 1#u64 _ = _
    simp only [UScalar.shiftLeft,j_,UScalarTy.numBits,show n.val < 64 by omega,ite_true]
    rfl
  have up_wraps : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 j) = ⟨1#64 <<< n.val⟩ := by
    have same : (UScalar.cast .U32 j : Std.U32).val = n.val := by
      rw [UScalar.cast_val_eq,j_]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    rw [Straight.shlU64By _ _ (by rw [same]; omega),same]
    rfl
  obtain ⟨⟨word,back⟩,taken,is,sets⟩ := Straight.result (Slice.index_mut_usize_spec b.words i (by rw [show b.words.length = 1 from congrArg List.length one]; omega))
  have first : word = x := by
    have : word = b.words.val[i.val]'(by rw [one,i_]; simp) := is
    simpa [one,i_] using this
  subst first sets
  unfold bald_gc_pre.PackedBitmapMut.mark
  simp only [div_,rem_,up,up_wraps,lift,bind_ok,taken,uncurry,massert,show (n < b.bit_count) = True from eq_true low,ite_true]
  exact ⟨_,_,rfl,by simp [one,i_]; rfl,rfl⟩

private theorem Shape.collect {w : Writers} {o n e k u} (h : Shape w o n e k u) (si : Std.Usize) (low : si.val < 7) :
    ∃ w', writers.collectable w si = ok w' ∧ Shape w' o n e k u := by
  obtain ⟨x,one⟩ := h.free
  obtain ⟨b,back,run,words_,count⟩ := marks one (n := si) (by rw [h.room.2]; exact low) (by rw [h.room.2]; decide)
  refine ⟨{w with collectable := b},?_,h.offsets,h.next,h.edges,h.initialized,h.used,⟨h.room.1,by show b.bit_count.val = 7; rw [count,h.room.2]⟩,⟨_,words_⟩,h.others⟩
  simp only [writers,drop,bald_gc_pre.Writers.Insts.Bald_gc_section_scanSink.collectable,run,bind_ok,uncurry]

private theorem Shape.refer {w : Writers} {o n e k u} (h : Shape w o n e k u) (sym : Std.Usize) (low : sym.val < 3) :
    ∃ w', writers.referenced w sym = ok w' ∧ Shape w' o n e k ⟨u.bv ||| 1#64 <<< sym.val⟩ := by
  obtain ⟨b,back,run,words_,count⟩ := marks h.used (n := sym) (by rw [h.room.1]; exact low) (by rw [h.room.1]; decide)
  refine ⟨{w with referenced := b},?_,h.offsets,h.next,h.edges,h.initialized,words_,⟨by show b.bit_count.val = 3; rw [count,h.room.1],h.room.2⟩,h.free,h.others⟩
  simp only [writers,drop,bald_gc_pre.Writers.Insts.Bald_gc_section_scanSink.referenced,run,bind_ok,uncurry]

private theorem one_up (n : Std.Usize) (low : n.val < 100) : ∃ m : Std.Usize, (n + 1#usize : Result Std.Usize) = ok m ∧ Std.Usize.wrapping_add n 1#usize = m ∧ m.val = n.val + 1 := by
  obtain ⟨z,add,wadd,is⟩ := Straight.plusSize n 1#usize (by simp; scalar_tac)
  exact ⟨z,add,wadd,by simpa using is⟩

private theorem Shape.row {w : Writers} {o n e k u} (h : Shape w o n e k u) (low : n + 1 < o.length) (few : o.length < 100) :
    ∃ w', writers.begin w = ok w' ∧ Shape w' (o.set n ⟨BitVec.ofNat 32 k⟩) (n+1) e k u := by
  obtain ⟨m,add,wadd,up⟩ := one_up w.offsets.next (by rw [h.next]; omega)
  obtain ⟨s,store,is⟩ := Straight.result (Slice.update_spec w.offsets.offsets w.offsets.next (UScalar.cast .U32 w.edges.initialized)
    (by rw [show w.offsets.offsets.length = o.length from congrArg List.length h.offsets,h.next]; omega))
  have room : (m < Slice.len w.offsets.offsets) = True := eq_true (by
    show m.val < (Slice.len w.offsets.offsets).val
    rw [up,h.next,show (Slice.len w.offsets.offsets).val = o.length by simp [h.offsets]]; exact low)
  refine ⟨{w with offsets := ⟨s,m⟩},?_,by
    show s.val = _
    rw [is,show (UScalar.cast .U32 w.edges.initialized : Std.U32) = ⟨BitVec.ofNat 32 k⟩ from UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,h.initialized]; rfl)]
    simp [h.offsets,h.next],by show m.val = _; rw [up,h.next],h.edges,h.initialized,h.used,h.room,h.free,h.others⟩
  simp only [writers,drop,bald_gc_pre.Writers.Insts.Bald_gc_section_scanSink.begin,bald_gc_pre.directory.EdgeWriter.len,
    bald_gc_pre.directory.OffsetWriter.begin_section,add,wadd,store,bind_ok,uncurry,lift,massert,room,ite_true]

private theorem Shape.push {w : Writers} {o n e k u} (h : Shape w o n e k u) (x : bald_gc_edges.GcEdge) (low : k < e.length) (few : e.length < 100) :
    ∃ w', writers.edge w x = ok w' ∧ Shape w' o n (e.set k x) (k+1) u := by
  obtain ⟨m,add,wadd,up⟩ := one_up w.edges.initialized (by rw [h.initialized]; omega)
  obtain ⟨s,store,is⟩ := Straight.result (Slice.update_spec w.edges.edges w.edges.initialized x
    (by rw [show w.edges.edges.length = e.length from congrArg List.length h.edges,h.initialized]; exact low))
  refine ⟨{w with edges := ⟨s,m⟩},?_,h.offsets,h.next,by show s.val = _; rw [is]; simp [h.edges,h.initialized],by show m.val = _; rw [up,h.initialized],h.used,h.room,h.free,h.others⟩
  simp only [writers,drop,bald_gc_pre.Writers.Insts.Bald_gc_section_scanSink.edge,bald_gc_pre.directory.EdgeWriter.push,add,wadd,store,bind_ok,uncurry,lift]

private theorem sym_of (r : bald_elf_abi.Rela) (n : Std.U32) (h : ScanRows.symbolOf r = n.val) : bald_elf_abi.Rela.sym r = ok n := by
  obtain ⟨s,run,is⟩ := ScanRows.sym_exact r
  rw [run,UScalar.eq_of_val_eq (is.trans h)]

private theorem edge_of (sym : Std.U32) (e : bald_gc_edges.GcEdge) (h : SymbolEdge.target obj sym.val = some (GcEdgeWord.Edge.raw e)) : symbol_edge obj sym = ok (some e) := by
  obtain ⟨o,run,is⟩ := SymbolEdge.edge_exact obj sym sound.few (sound.row sym.val) (sound.sections sym.val)
  rw [h] at is
  obtain ⟨e',rfl,same⟩ : ∃ e', o = some e' ∧ GcEdgeWord.Edge.raw e' = GcEdgeWord.Edge.raw e := Option.map_eq_some_iff.mp is
  rw [run,show e' = e from UScalar.eq_of_val_eq same]

private theorem local_row (w w' : Writers) (put : writers.edge w (2#u32 : Std.U32) = ok w') :
    scan_row writers obj ⟨0#u64,4294967297#u64,0#i64⟩ (.Pair none) w = ok (.Pair (some (2#u32 : Std.U32)),w') := by
  unfold scan_row
  rw [sym_of _ 1#u32 (by simp [ScanRows.symbolOf]),bind_ok,edge_of 1#u32 (2#u32 : Std.U32) ((targets _ _).mpr (.inl ⟨rfl,rfl⟩)),bind_ok]
  simp +decide [EdgeFilter.insert,core.option.Option.replace,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,lift,obj,put]

private theorem global_row (w w1 w' : Writers) (used : writers.referenced w 2#usize = ok w1) (put : writers.edge w1 (2147483650#u32 : Std.U32) = ok w') :
    scan_row writers obj ⟨8#u64,8589934593#u64,0#i64⟩ (.Pair (some (2#u32 : Std.U32))) w = ok (.Pair (some (2147483650#u32 : Std.U32)),w') := by
  have number : (UScalar.cast .Usize 2#u32 : Std.Usize) = 2#usize := UScalar.eq_of_val_eq (by simp)
  unfold scan_row
  rw [sym_of _ 2#u32 (by simp [ScanRows.symbolOf]),bind_ok,edge_of 2#u32 (2147483650#u32 : Std.U32) ((targets _ _).mpr (.inr ⟨rfl,rfl⟩)),bind_ok]
  simp +decide [EdgeFilter.insert,core.option.Option.replace,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,bald_gc_edges.GcEdge.Insts.CoreCmpPartialEqGcEdge,
    bald_gc_edges.GcEdge.Insts.CoreCmpPartialEqGcEdge.eq,lift,number,used,put,obj]

/-- The section with both relocations. -/
private theorem referring {w : Writers} (h : Shape w o n [0#u32,0#u32] 0 0#u64) :
    ∃ w', scan_section writers obj 1#usize w = ok (.Ok (),w') ∧ Shape w' o n [2#u32,2147483650#u32] 2 4#u64 := by
  obtain ⟨w1,r1,h1⟩ := h.collect 1#usize (by decide)
  obtain ⟨w2,r2,h2⟩ := h1.push (2#u32 : Std.U32) (by decide) (by decide)
  obtain ⟨w3,r3,h3⟩ := h2.refer 2#usize (by decide)
  obtain ⟨w4,r4,h4⟩ := h3.push (2147483650#u32 : Std.U32) (by decide) (by decide)
  refine ⟨w4,?_,h4⟩
  have sum : ∀ m r, ∃ m', widen m r = ok m' := by
    intro m r
    obtain ⟨n,run,_⟩ := ScanRows.sym_exact r
    exact ⟨_,by simp only [widen,run,bind_ok,lift]; rfl⟩
  obtain ⟨m1,sum1⟩ := sum (0#u32,0#u64) ⟨0#u64,4294967297#u64,0#i64⟩
  obtain ⟨m2,sum2⟩ := sum m1 ⟨8#u64,8589934593#u64,0#i64⟩
  have pair : ∀ h, scan_rows bald_elf_abi.Rela.Insts.Bald_gc_section_scanRow writers obj
      (.from [⟨0#u64,4294967297#u64,0#i64⟩,⟨8#u64,8589934593#u64,0#i64⟩] h) w1 = ok (m2,w4) := by
    intro h
    have short : (Slice.len (.from [(⟨0#u64,4294967297#u64,0#i64⟩ : bald_elf_abi.Rela),⟨8#u64,8589934593#u64,0#i64⟩] h) ≤ 2#usize) = True :=
      eq_true (by show (Slice.len _).val ≤ (2#usize : Std.Usize).val; simp)
    simp only [scan_rows,EdgeFilter.new,short,ite_true,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    exact row_step (by simp) (local_row _ _ r2) sum1 (row_step (by simp) (global_row _ _ _ r3 r4) sum2 (row_end (by simp)))
  unfold scan_section scan_section_walk
  rw [begun 1#usize w w1 (by decide) r1]
  simp only [bind_ok,uncurry,table_at,core.result.Result.Insts.CoreOpsTry.branch,ite_true]
  rw [ite_eq_right (fun no => by have := congrArg UScalar.val no; simp at this)]
  rw [pair]
  obtain ⟨h,at_⟩ : ∃ h, obj.sections.val[(1#usize : Std.Usize).val]? = some h := ⟨_,List.getElem?_eq_getElem (by simp [sections_are,headers])⟩
  simp only [bind_ok,uncurry,bald_reloc_records.bounds.Walked.scanned,core.result.Result.Insts.CoreOpsTry.branch,header_at 1#usize h at_,bitAlloc,lift,
    show bald_input_relocations.RelaTables.deferred_checks obj.relas = ok true from rfl,ite_true]
  split <;> simp [show ∀ (w : bald_reloc_records.bounds.Walked) (n : Str) (c : Std.Usize) (z : Std.U64),
    bald_reloc_records.bounds.Walked.check_deferred (σ := Unit) w n c z = ok (.Ok ()) from fun _ _ _ _ => rfl]
  exact Straight.pass rfl _

/-- The scan of the whole file. -/
private theorem scans : ∃ w, scan_sections writers obj ⟨0#usize,7#usize⟩ empty = ok (.Ok (),w) ∧
    Shape w [0#u32,0#u32,2#u32,2#u32,2#u32,2#u32,2#u32,0#u32] 7 [2#u32,2147483650#u32] 2 4#u64 := by
  have h0 : Shape empty (List.replicate 8 0#u32) 0 [0#u32,0#u32] 0 0#u64 :=
    ⟨by simp [empty],by simp [empty],by simp [empty],by simp [empty],by simp [empty],by simp [empty],⟨0#u64,by simp [empty]⟩,by simp [empty]⟩
  obtain ⟨w0,b0,h0⟩ := h0.row (by simp) (by simp)
  obtain ⟨w1,b1,h1⟩ := h0.row (by simp) (by simp)
  obtain ⟨w1',s1,h1⟩ := referring h1
  obtain ⟨w2,b2,h2⟩ := h1.row (by simp) (by simp)
  obtain ⟨w2',c2,h2⟩ := h2.collect 2#usize (by decide)
  obtain ⟨w3,b3,h3⟩ := h2.row (by simp) (by simp)
  obtain ⟨w3',c3,h3⟩ := h3.collect 3#usize (by decide)
  obtain ⟨w4,b4,h4⟩ := h3.row (by simp) (by simp)
  obtain ⟨w5,b5,h5⟩ := h4.row (by simp) (by simp)
  obtain ⟨w6,b6,h6⟩ := h5.row (by simp) (by simp)
  refine ⟨w6,?_,?_⟩
  · exact serial_step (j := 1#usize) (by decide) rfl b0 (skipped 0#usize _ (by decide) (by decide))
      (serial_step (j := 2#usize) (by decide) rfl b1 s1
      (serial_step (j := 3#usize) (by decide) rfl b2 (quiet_ 2#usize _ _ (.inl rfl) c2)
      (serial_step (j := 4#usize) (by decide) rfl b3 (quiet_ 3#usize _ _ (.inr rfl) c3)
      (serial_step (j := 5#usize) (by decide) rfl b4 (skipped 4#usize _ (by decide) (by decide))
      (serial_step (j := 6#usize) (by decide) rfl b5 (skipped 5#usize _ (by decide) (by decide))
      (serial_step (j := 7#usize) (by decide) rfl b6 (skipped 6#usize _ (by decide) (by decide)) serial_end))))))
  · exact h6

private def edges : bald_gc_edges.GcFileEdges :=
  ⟨.from [(2#u32 : Std.U32),2147483648#u32] (by simp; scalar_tac),.from [0#u32,0#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32] (by simp; scalar_tac),.new _⟩

private theorem under (si : Std.Usize) : ScanSection.Under (σ := Unit) obj si where
  few t rs load reads := by rw [table si load reads]; unfold rowsAt pairs; split <;> simp
  sorts t t' v v' rs run := by
    rw [show bald_reloc_records.Relocations.in_offset_order (σ := Unit) t v = fail .undef from rfl] at run; simp at run
  cached data table run found := by
    simp [bald_input_types.ObjectFile.frame_run,Calls.function27] at found
  reader data _ run := by
    rw [show bald_input_types.ObjectFile.section_bytes (σ := Unit) obj si = fail .undef from rfl] at run; simp at run

/-- The calls of `file_pre` for this file. -/
private theorem made : ∃ w, PreparedScan.Made obj w edges ∧ w.referenced.words.val = [4#u64] ∧ w.pinned.val = [] := by
  obtain ⟨w,run,h⟩ := scans
  refine ⟨w,?_,h.used,h.others.1⟩
  have length : obj.sections.val.length = 7 := by simp [sections_are,headers]
  have prefix_ : (([(2#u32 : Std.U32),2147483650#u32] : List bald_gc_edges.GcEdge)).length ≤ Std.Usize.max := by simp; scalar_tac
  have zeros : ([0#u32,0#u32] : List Std.U32).length ≤ Std.Usize.max := by simp; scalar_tac
  obtain ⟨rank,made,call,_,new⟩ := DenseRank.renumber_exact w.referenced.words (.from [0#u32,0#u32] zeros) (.from [(2#u32 : Std.U32),2147483650#u32] prefix_)
    (by simp [h.used]) ⟨by simp [h.used],by simp [h.used,GcEdgeWord.Edge.raw]⟩
  have same : made = edges.edges := by
    rw [h.used,Slice.from_val,List.forall₂_cons_left_iff] at new
    obtain ⟨a,l,one,rest,is⟩ := new
    rw [List.forall₂_cons_left_iff] at rest
    obtain ⟨b,l,two,rest,rfl⟩ := rest
    cases rest
    have one : a = (2#u32 : Std.U32) := by simpa [DenseRank.Renumbered,GcEdgeWord.Edge.raw] using one
    have two : b = (2147483648#u32 : Std.U32) := UScalar.eq_of_val_eq (by simpa [DenseRank.Renumbered,GcEdgeWord.Edge.raw,before_two] using two)
    refine Slice.ext _ _ (is.trans ?_)
    rw [one,two]
    simp [edges]
  exact
    { sound := sound
      scan := ⟨0#usize,7#usize,empty,rfl,length.symm,⟨by simp [empty],by simp [empty],by simp [empty],by simp [empty],by simp [empty],by simp [empty]⟩,.inl run⟩
      few := by rw [length]; decide
      under := fun si _ => under si
      small := by rw [h.initialized]; decide
      whole := by rw [h.next,h.offsets]; rfl
      offsets := by rw [h.next,h.offsets,h.initialized]; simp [edges]
      renumber := ⟨.from _ prefix_,.from _ zeros,rank,by simp [h.edges,h.initialized],by simp [h.used],by rw [← same]; exact call⟩
      bits := by obtain ⟨x,one⟩ := h.free; simp [h.used,one] }

/-! The table of targets of the file. -/

open targets (Referenced)

private theorem a_slot : (0#usize : Std.Usize) ≠ targets.NO_SLOT := by
  intro no
  have no := congrArg UScalar.val no
  simp [targets.NO_SLOT] at no
  have max : 2^32 ≤ Std.Usize.max + 1 := by scalar_tac
  omega

/-- The lookup of a symbol. Only `_start` has a global. -/
private def finder : targets.Definitions Unit := ⟨fun _ _ i => ok (if i.val = 2 then some 0#usize else none),fun _ _ => ok (.Section ⟨0#u32,2#u32⟩)⟩
private def cache : targets.TargetCache := Slice.new _
private def whole : Slice (GcFile Unit) := .from [obj] (by simp; scalar_tac)

private theorem no_more {s : Slice Std.U64} (one : s.val.length = 1) : Referenced.next ⟨s,0#usize,0#u64⟩ = ok (none,⟨s,0#usize,0#u64⟩) := by
  obtain ⟨m,add,wadd,up⟩ := one_up 0#usize (by decide)
  have past : (Slice.len s).val ≤ m.val := by simp [one,up]
  unfold Referenced.next Referenced.next_loop
  rw [LoopRounds.last (y := (none,0#usize,0#u64)) (by
    simp only [Referenced.next_loop.body,ite_true,add,wadd,lift,bind_ok,ge_iff_le,UScalar.le_equiv,past])]
  exact Straight.pass rfl _

private theorem one_more {s : Slice Std.U64} : Referenced.next ⟨s,0#usize,4#u64⟩ = ok (some 2#usize,⟨s,0#usize,0#u64⟩) := by
  have zeros : core.num.U64.trailing_zeros 4#u64 = 2#u32 := UScalar.eq_of_val_eq (by decide +kernel)
  obtain ⟨a,sub,wsub,a_⟩ := Straight.minus64 4#u64 1#u64 (by decide)
  obtain rfl : a = 3#u64 := UScalar.eq_of_val_eq (by simpa using a_)
  obtain ⟨b,mul,wmul,b_⟩ := Straight.timesSize 0#usize 64#usize (by simp)
  obtain rfl : b = 0#usize := UScalar.eq_of_val_eq (by simpa using b_)
  obtain ⟨c,add,wadd,c_⟩ := Straight.plusSize 0#usize 2#usize (by simp; scalar_tac)
  obtain rfl : c = 2#usize := UScalar.eq_of_val_eq (by simpa using c_)
  have number : (UScalar.cast .Usize 2#u32 : Std.Usize) = 2#usize := UScalar.eq_of_val_eq (by simp)
  have cut : (4#u64 &&& 3#u64 : Std.U64) = 0#u64 := by decide
  unfold Referenced.next Referenced.next_loop
  rw [LoopRounds.last (y := (some 2#usize,0#usize,0#u64)) (by
    simp only [Referenced.next_loop.body,show ¬(4#u64 = 0#u64) by decide,ite_false,zeros,sub,wsub,mul,wmul,add,wadd,lift,bind_ok,number,cut])]
  exact Straight.pass rfl _

private theorem later {s : Slice Std.U64} (one : s.val.length = 1) :
    targets.next_slot finder ⟨s,0#usize,0#u64⟩ 0#u32 3#usize () cache = ok (targets.NO_SLOT,⟨s,0#usize,0#u64⟩) := by
  unfold targets.next_slot
  rw [no_more one]; exact Straight.pass rfl _

private theorem first_ {s : Slice Std.U64} :
    targets.next_slot finder ⟨s,0#usize,4#u64⟩ 0#u32 3#usize () cache = ok (0#usize,⟨s,0#usize,0#u64⟩) := by
  unfold targets.next_slot
  rw [one_more]
  simp [finder,cache,core.slice.Slice.get,bald_parallel_write.prefetch_read]

private theorem ring_rest {s : Slice Std.U64} (one : s.val.length = 1) : ∀ (n : Nat) (index : Std.Usize) (ring : Std.Array Std.Usize 8#usize), index.val + n = 8 → 0 < index.val →
    ∃ ring' : Std.Array Std.Usize 8#usize, targets.file_targets_loop0 finder cache 0#u32 () 3#usize ⟨s,0#usize,0#u64⟩ ring index = ok (s,0#usize,0#u64,ring') ∧ ring'.val[0]? = ring.val[0]? := by
  intro n
  induction n with
  | zero =>
    intro index ring all _
    refine ⟨ring,?_,rfl⟩
    unfold targets.file_targets_loop0
    exact LoopRounds.last (by simp [targets.file_targets_loop0.body,targets.AHEAD,UScalar.lt_equiv,show index.val = 8 by omega])
  | succ n ih =>
    intro index ring all some_
    obtain ⟨m,add,wadd,up⟩ := one_up index (by omega)
    obtain ⟨r,store,is⟩ := Straight.result (Array.update_spec ring index targets.NO_SLOT (by simp; omega))
    obtain ⟨ring',run,same⟩ := ih m r (by omega) (by omega)
    refine ⟨ring',?_,same.trans (by rw [is]; simp [List.getElem?_set,show index.val ≠ 0 by omega])⟩
    unfold targets.file_targets_loop0 at run ⊢
    rw [LoopRounds.more (y := (⟨s,0#usize,0#u64⟩,r,m))]
    · exact run
    · simp only [targets.file_targets_loop0.body,targets.AHEAD,UScalar.lt_equiv,show index.val < (8#usize : Std.Usize).val by simp; omega,ite_true,later one,bind_ok,uncurry,store,add,wadd,lift]

private theorem row_word : GcTarget.resolved ⟨0#u32,1#u32⟩ = ok (2#u64 : Std.U64) := by
  obtain ⟨w,run,is⟩ := GcExpand.resolved_section ⟨0#u32,1#u32⟩ (by decide)
  rw [run]
  change Std.U64 at w
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  have low := w.hBounds
  unfold GcExpand.sectionOf at is
  dsimp only at is
  split at is
  · cases is
  · obtain ⟨one,two⟩ := bald_input_types.InputSectionId.mk.inj (Option.some.inj is)
    have one : (w.val - 1) / 2^32 % 2^32 = 0 := congrArg UScalar.val one
    have two : (w.val - 1) % 2^32 = 1 := congrArg UScalar.val two
    have low : w.val < 2^64 := low
    show w.val = 2
    omega

private theorem slot_word : targets.slot_target finder whole 0#usize () (.new _) cache = ok (2#u64 : Std.U64) := by
  have load : Slice.index_usize whole (UScalar.cast .Usize 0#u32) = ok obj := by
    unfold Slice.index_usize; rw [show whole[(UScalar.cast .Usize 0#u32 : Std.Usize)]? = some obj from by
      show whole.val[(UScalar.cast .Usize 0#u32 : Std.Usize).val]? = _; simp [whole]]
  have home : bald_input_types.ObjectFile.sym_real_section obj (UScalar.cast .Usize 2#u32) = ok (some 1#u32) := by
    obtain ⟨o,run,is⟩ := SymbolEdge.home_exact obj (UScalar.cast .Usize 2#u32) (by simp [obj]) (by simp [obj])
    rw [show (UScalar.cast .Usize 2#u32 : Std.Usize).val = 2 by simp,(homes 2 1).mpr (.inr ⟨rfl,rfl⟩)] at is
    obtain ⟨n,rfl,n_⟩ := Option.map_eq_some_iff.mp is
    rw [run,show n = 1#u32 from UScalar.eq_of_val_eq n_]
  have none_ : targets.TargetCache.get (σ := Unit) cache 0#usize = ok none := rfl
  have stored : targets.TargetCache.set (σ := Unit) cache 0#usize (2#u64 : Std.U64) = ok () := rfl
  unfold targets.slot_target
  rw [none_]
  simp only [bind_ok,finder,targets.defined_in,bald_gc_state.definition_section,bald_input_types.FileId.index,bald_input_types.SymbolId.index,load,home,
    bald_input_types.InputSectionId.new,UScalar.lt_equiv,Slice.len_val]
  simp only [show ¬(0#usize : Std.Usize).val < (Slice.new Std.U32).val.length by simp,ite_false,bind_ok]
  refine Eq.trans (congrArg (Bind.bind · _) row_word) ?_
  refine Eq.trans (Straight.pass rfl _) ?_
  exact Eq.trans (congrArg (Bind.bind · _) stored) (Straight.pass rfl _)

private theorem targeted (s : Slice Std.U64) (is : s.val = [4#u64]) : ∃ t : Slice GcTarget, t.val = [(2#u64 : Std.U64)] ∧
    targets.file_targets finder whole 0#u32 s () (.new _) cache (.from [(0#u64 : Std.U64)] (by simp; scalar_tac)) = ok t := by
  have one : s.val.length = 1 := by simp [is]
  obtain ⟨m,add,wadd,up⟩ := one_up 0#usize (by decide)
  obtain ⟨r,store,r_⟩ := Straight.result (Array.update_spec (Array.repeat 8#usize targets.NO_SLOT) 0#usize 0#usize (by simp))
  obtain ⟨ring,run,same⟩ := ring_rest one 7 m r (by simp [up]) (by omega)
  have first0 : ring.val[0]? = some 0#usize := by rw [same,r_]; simp
  have load : Slice.index_usize whole (UScalar.cast .Usize 0#u32) = ok obj := by
    unfold Slice.index_usize; rw [show whole[(UScalar.cast .Usize 0#u32 : Std.Usize)]? = some obj from by
      show whole.val[(UScalar.cast .Usize 0#u32 : Std.Usize).val]? = _; simp [whole]]
  have made : Referenced.new s = ok ⟨s,0#usize,4#u64⟩ := by
    simp [Referenced.new,core.slice.Slice.first,is,core.option.Option.copied,core.option.Option.unwrap_or,lift]
  have fill : targets.file_targets_loop0 finder cache 0#u32 () 3#usize ⟨s,0#usize,4#u64⟩ (Array.repeat 8#usize targets.NO_SLOT) 0#usize = ok (s,0#usize,0#u64,ring) := by
    unfold targets.file_targets_loop0 at run ⊢
    rw [LoopRounds.more (y := (⟨s,0#usize,0#u64⟩,r,m))]
    · exact run
    · simp only [targets.file_targets_loop0.body,targets.AHEAD,UScalar.lt_equiv,show (0#usize : Std.Usize).val < (8#usize : Std.Usize).val by simp,ite_true,first_,bind_ok,uncurry,store,add,wadd,lift]
  obtain ⟨z,rem_,z_⟩ := Straight.result (Std.Usize.rem_spec 0#usize (y := 8#usize) (by simp))
  obtain rfl : z = 0#usize := UScalar.eq_of_val_eq (by simpa using z_)
  have take : Array.index_usize ring 0#usize = ok 0#usize := by
    unfold Array.index_usize; rw [show ring[(0#usize : Std.Usize)]? = some 0#usize from first0]
  obtain ⟨ring2,store2,_⟩ := Straight.result (Array.update_spec ring 0#usize targets.NO_SLOT (by simp))
  have zeros : ([(0#u64 : Std.U64)] : List GcTarget).length ≤ Std.Usize.max := by simp; scalar_tac
  obtain ⟨t,put,t_⟩ := Straight.result (Slice.update_spec (.from [(0#u64 : Std.U64)] zeros : Slice GcTarget) 0#usize (2#u64 : Std.U64) (by simp))
  have t_ : t.val = [(2#u64 : Std.U64)] := by rw [t_]; simp
  refine ⟨t,t_,?_⟩
  unfold targets.file_targets
  simp only [bald_input_types.FileId.index,load,made,bind_ok,show Slice.len obj.symbols = 3#usize from UScalar.eq_of_val_eq (by simp [obj]),fill,uncurry]
  unfold targets.file_targets_loop1
  rw [LoopRounds.more (y := (t,s,0#usize,0#u64,ring2,m))]
  · exact LoopRounds.last (by
      simp only [targets.file_targets_loop1.body,UScalar.lt_equiv,Slice.len_val,show ¬m.val < t.val.length by simp [t_,up],ite_false])
  · have some_ : ((0#usize : Std.Usize) != targets.NO_SLOT) = true := by simpa only [bne_iff_ne,ne_eq] using a_slot
    simp only [targets.file_targets_loop1.body,UScalar.lt_equiv,Slice.len_val,Slice.from_val,List.length_singleton,show (0#usize : Std.Usize).val < 1 by simp,ite_true,
      targets.AHEAD,rem_,bind_ok,take,later one,uncurry,store2,some_,slot_word]
    refine Eq.trans (congrArg (Bind.bind · _) put) ?_
    refine Eq.trans (Straight.pass rfl _) ?_
    simp only [add,wadd,lift,bind_ok]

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

private theorem prepared : GraphEdges.Prepared obj [4#u64] chunk
    ⟨.from [(2#u32 : Std.U32),2147483648#u32] (by simp; scalar_tac),.from [0#u32,0#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32] (by simp; scalar_tac),.new _⟩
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
  headers := by rw [sections_are,infos]; simp [headers,shdr]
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
  sections := by rw [sections_are]; simp [parsed,headers,shdr]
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
  look word := if word = start then some 0 else none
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

private theorem of_file (sym : Nat) : bound.of [parsed] 0 sym = if sym = 2 then some bound.globals[0] else none := by
  unfold Binding.of
  rcases sym with _ | _ | _ | sym <;> simp [parsed,bound]

private def leads (sym : Nat) : Option bald_resolve_types.Definition := if sym = 2 then some (.Section ⟨0#u32,2#u32⟩) else none

/-- The table of targets, from the call that makes it. -/
private theorem called_ {file : GcFileId} (zero : file.val = 0) {s : Slice Std.U64} (is : s.val = [4#u64]) :
    GcTargeted [obj] [parsed] bound file s (.from [(2#u64 : Std.U64)] (by simp; scalar_tac)) := by
  obtain rfl : file = 0#u32 := UScalar.eq_of_val_eq zero
  obtain ⟨t,t_,run⟩ := targeted s is
  have zeros : ([(0#u64 : Std.U64)] : List GcTarget).length ≤ Std.Usize.max := by simp; scalar_tac
  refine ⟨Unit,finder,(),whole,.new _,cache,.from [(0#u64 : Std.U64)] zeros,leads,by simp [whole],?_,?_,?_,?_,by simp,?_⟩
  · intro sym s
    rw [show (0#u32 : Std.U32).val = 0 from rfl,of_file]
    unfold leads
    by_cases two : sym = 2
    · simp only [two,ite_true,Option.some.injEq]
      constructor
      · rintro ⟨r,def_,one,two⟩
        cases def_
        refine ⟨_,rfl,?_⟩
        obtain ⟨a,b⟩ := s
        rw [show a = 0#u32 from UScalar.eq_of_val_eq one.symm,show b = 2#u32 from UScalar.eq_of_val_eq two.symm]
        rfl
      · rintro ⟨g,rfl,def_⟩
        obtain rfl : (⟨0#u32,2#u32⟩ : bald_output_apply_types.bald_input_types.InputSymbolId) = s := by simpa [bound] using def_
        exact ⟨_,rfl,rfl,rfl⟩
    · simp [two]
  · refine ⟨fun sym no => ?_,fun sym s is => ?_,fun n r is => ?_,by simp [whole]⟩
    · unfold leads
      rw [ite_eq_right]
      intro two
      simp [finder,two] at no
    · by_cases two : sym.val = 2
      · obtain rfl : 0#usize = s := by simpa [finder,two] using is
        exact ⟨a_slot,_,rfl,by simp [leads,two],fun r v _ at_ => by simp at at_⟩
      · simp [finder,two] at is
    · unfold leads at is
      split at is
      · cases is
        exact ⟨obj,_,by simp [whole],by simp [obj]; rfl,by simp⟩
      · cases is
  · intro slot w no
    rw [show targets.TargetCache.get (σ := Unit) cache slot = ok none from rfl] at no
    simp at no
  · rw [is]; simp; decide
  · rw [run]
    exact congrArg ok (Slice.ext _ _ (by rw [t_]; simp))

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
  plain := by simp +decide [obj,bald_section_class.features.NameFlags.binary_root,lift]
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
    obtain ⟨tables,made,used,pins⟩ := made
    refine ⟨tables,_,_,by rw [zero]; simp only [work,graph]; rw [Slice.from_val]; rfl,by rw [zero]; simp only [work,graph]; rw [Slice.from_val]; rfl,made,
      called_ zero used,[0#u32],[0#u32],by rw [zero]; rfl,rfl,fun t _ => by simp [work,pins],fun rows fin _ => ⟨?_,?_⟩⟩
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
          rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [headers] at at_ <;> subst at_ <;> simp [shdr] at own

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
    pinned := by simp [work]
    roots := by simp [work]
    defined := fun word t => by
      show defined word = some t ↔ _
      unfold defined
      constructor
      · intro is
        split at is
        case isFalse => cases is
        rename_i same
        obtain rfl := Option.some.inj is
        exact ⟨0,_,⟨0#u32,2#u32⟩,obj,by simp [work,same],rfl,rfl,rfl,rfl,(homes _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
      · rintro ⟨id,g,s,o,look,global,def_,there,file_,home⟩
        have look : (if word = start then some 0 else none) = some id := look
        split at look
        case isFalse => cases look
        rename_i same
        obtain rfl := Option.some.inj look
        obtain rfl := Option.some.inj global
        obtain rfl : (⟨0#u32,2#u32⟩ : bald_output_apply_types.bald_input_types.InputSymbolId) = s := by simpa [bound] using def_
        obtain ⟨_,rfl⟩ := sole there
        rw [ite_eq_left same]
        rcases (homes _ _).mp home with ⟨no,_⟩ | ⟨_,one⟩
        · cases no
        · exact congrArg some (spot_inj (Prod.ext file_.symm one.symm))
    marked := fun _ _ mem => by simp [work] at mem
    bound := fun file old f u sym y ids id hold here has row low number word mw _ => by
      obtain ⟨rfl,rfl,rfl⟩ := holds hold
      obtain rfl := Option.some.inj has
      obtain rfl : word = start := by simpa using mw
      have := List.mem_of_getElem? number
      obtain rfl : id = 0#u32 := by simpa using this
      simp [work]
    defines := fun word _ id g s look global def_ => by
      have look : (if word = start then some 0 else none) = some id := look
      split at look
      case isFalse => cases look
      rename_i same
      obtain rfl := Option.some.inj look
      obtain rfl := Option.some.inj global
      obtain rfl : (⟨0#u32,2#u32⟩ : bald_output_apply_types.bald_input_types.InputSymbolId) = s := by simpa [bound] using def_
      exact ⟨object,info,parsed,_,0#u32,_,held,rfl,rfl,rfl,by simp [parsed],by simp [parsed],rfl,by rw [same]; decide +kernel⟩
    spells := fun _ _ mem => by simp [work,resolution] at mem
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

/-! ## The link

The Lean linker reads the object, and Bald's tables say the same. So the theorems about a link apply to it. -/

open LinkResolve hiding Demand
open LinkPlan
set_option maxRecDepth 16384

private def demand : Equivalence.Demand := ⟨.ordinary,{regular := [object], gc := true},false,[0]⟩

private def decoded : Input × List Part × List LinkObjects.Absolute :=
  match decodeWith [object] [] demand.request.options .reference with | .ok x => x | .error _ => ⟨⟨[],[],.gnu⟩,[],[]⟩

private theorem decodes : decodeWith [object] [] demand.request.options .reference = .ok (decoded.1,decoded.2.1,decoded.2.2) := by
  have good : (decodeWith [object] [] demand.request.options .reference).isOk = true := by decide +kernel
  unfold decoded
  split
  · assumption
  · rename_i h; rw [h] at good; cases good

private theorem read_all : Decoded demand demand.request.options decoded.1 decoded.2.1 := ⟨⟨[],decoded.2.2,rfl,decodes⟩⟩
private theorem start_wins : oracle decoded.1 (key start) = some ⟨key start,1,0,1,0,0,none⟩ := by decide +kernel
private theorem keeps : discarded decoded.1 = [] := by decide +kernel

private theorem selected_ : (select decoded.1).map LinkResolve.Object.fileSlot = [none,some 0] := by decide +kernel

private def matched : Match := ⟨[0],none,fun _ s => s,fun _ s => s⟩
private def settings : Settings := ⟨start,[],[],true,false,{},[]⟩

private theorem still : (match (({} : LinkFinish.Options).object "" false object).run {} with | .ok (none,_) => true | _ => false) = true := by decide +kernel
private theorem prepared_ : Equivalence.Prepared {} object object := by
  have h := still
  split at h
  · rename_i t ran_; exact .edited (new := none) ran_
  · cases h

private theorem same_files : SameFiles settings demand [object] matched decoded.1 where
  length := rfl
  distinct := by decide
  same files contents k b n at_ slot := by
    obtain ⟨_,members,rfl⟩ := contents
    cases members
    match k with
    | 0 =>
      cases slot
      cases at_
      refine ⟨object,rfl,prepared_,fun f g rf rg => ?_⟩
      cases rf.symm.trans rg
      exact Edited.Moved.refl rf
    | k + 1 => cases at_
  small _ _ h := h
  selected n := by
    rw [show (select decoded.1).map LinkResolve.Object.fileSlot = [none,some 0] from selected_]; simp [matched]
  ordered := by decide
  note := rfl
  identity _ _ _ no := nomatch no

private theorem shndx (i : Std.Usize) (x : bald_output_apply_types.bald_elf_abi.Sym) (k : Std.U32) (at_ : parsed.file.symbols.val[i.val]? = some x)
    (low : x.st_shndx.val ≠ 0xffff) (is : k.val = x.st_shndx.val) : parsed.file.sym_shndx i = ok k := by
  have load : Slice.index_usize parsed.file.symbols i = ok x := by
    unfold Slice.index_usize; rw [show parsed.file.symbols[i]? = some x from at_]
  unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx
  rw [load]
  have far : ¬x.st_shndx = 65535#u16 := fun no => low (by rw [no]; rfl)
  simp [bald_output_apply_types.bald_elf_types.SHN_XINDEX,far,lift]
  exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,is]; exact Nat.mod_eq_of_lt (by scalar_tac))

private theorem tables_ : Edited.rowsFor object info ⟨1,1,6,64,16,0,0,0⟩ = some [⟨0,1,1,0⟩,⟨8,2,1,0⟩] ∧
    Edited.rowsFor object info ⟨2,1,3,80,16,0,0,0⟩ = some [] ∧ Edited.rowsFor object info ⟨3,1,2,96,16,0,0,0⟩ = some [] := by
  decide +kernel

private theorem spelled (n : Nat) : BaldStage.text names n = (([0,97,0,98,0,99,0,95,115,116,97,114,116,0,0,0] : List Nat).drop n).takeWhile (· != 0) := by
  unfold BaldStage.text names; rw [Slice.from_val,List.map_drop]; rfl

private theorem reads_ : Reads parsed object info where
  read := read
  bytes := by
    show ByteArray.mk ((data.val.map fun x => x.val.toUInt8).toArray) = object
    unfold data
    rw [Slice.from_val,List.map_map]
    refine ByteArray.ext (Array.ext' ?_)
    show (object.data.toList.map _).toArray.toList = _
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    exact UInt8.ofNat_toNat
  sections := by
    rw [infos]
    unfold parsed
    rw [Slice.from_val]
    simp only [headers,List.forall₂_cons,List.forall₂_nil_left_iff,and_true]
    and_intros <;> constructor <;> rfl
  headers i h at_ := by
    have all : parsed.file.sections.val = headers fun k f r => ⟨r.named,k,f,0#u64,r.start,r.size,r.link,r.info,r.align,r.stride⟩ := by
      unfold parsed; rw [Slice.from_val]
    have table_ : info.sections[Objects.sectionNames object]? = some ⟨6,3,0,232,16,0,0,0⟩ := by decide +kernel
    have low : i < 7 := by rw [all] at at_; have := (List.getElem?_eq_some_iff.mp at_).choose; simpa [headers] using this
    have facts : ∀ i < 7, number object (number object 40 8 + 64*i + 48) 8 = 1 ∧
        (match Objects.nameAt object ⟨6,3,0,232,16,0,0,0⟩ (number object (number object 40 8 + 64*i) 4) with
          | .ok n => some n | .error _ => none) = ([some [],some [97],some [98],some [99],some [],some [],some []] : List (Option (List Nat)))[i]?.join := by decide +kernel
    obtain ⟨one,named⟩ := facts i low
    refine ⟨fun a is _ => ?_,fun t tab kind n name_ => ?_⟩
    · rw [is,one]
      rw [all] at at_
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | (cases at_; rfl) | omega
    · obtain rfl := Option.some.inj (table_.symm.trans tab)
      rw [name_] at named
      dsimp only at named
      rw [all] at at_
      refine (spelled _).trans ?_
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> first | (cases at_; cases named; decide) | omega
  symbols := by
    refine ⟨by simp [parsed]; rfl,fun i x s one two => ?_⟩
    have all : parsed.file.symbols.val = [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨0#u32,3#u8,0#u8,2#u16,0#u64,0#u64⟩,⟨7#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩] := by
      unfold parsed; rw [Slice.from_val]
    rw [all] at one
    match i with
    | 0 =>
      cases one; cases two
      exact ⟨(spelled _).trans (by decide),⟨0#usize,0#u32,rfl,shndx 0#usize _ _ (by rw [all]; rfl) (by decide) rfl,by decide⟩,rfl,rfl,rfl,rfl⟩
    | 1 =>
      cases one; cases two
      exact ⟨(spelled _).trans (by decide),⟨1#usize,2#u32,rfl,shndx 1#usize _ _ (by rw [all]; rfl) (by decide) rfl,by decide⟩,rfl,rfl,rfl,rfl⟩
    | 2 =>
      cases one; cases two
      exact ⟨(spelled _).trans (by decide),⟨2#usize,1#u32,rfl,shndx 2#usize _ _ (by rw [all]; rfl) (by decide) rfl,by decide⟩,rfl,rfl,rfl,rfl⟩
    | i + 3 => cases one
  globals _ i s at_ := by
    have few : parsed.file.first_global.val = 2 := by simp [parsed]
    rw [few]
    match i with
    | 0 => cases at_; decide
    | 1 => cases at_; decide
    | 2 => cases at_; decide
    | i + 3 => cases at_
  relocations s ms loaded _ rs rows := by
    rw [infos] at ms
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ms
    obtain ⟨one,two,three⟩ := tables_
    rcases ms with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl loaded
    · cases one.symm.trans rows; decide
    · cases two.symm.trans rows; rfl
    · cases three.symm.trans rows; rfl
    all_goals exact absurd rfl loaded

/-- The symbols of the only file. -/
private theorem used_ {f k : Nat} {s : Objects.Symbol} (use : SameUse demand [object] matched f k s) : f = 0 ∧ info.symbols[k]? = some s := by
  obtain ⟨files,old,new,a,g,n,⟨ms,group,rfl⟩,raw,slot,at_,_,readg,_,row⟩ := use.intro
  cases group
  match f with
  | 0 =>
    simp only [matched,List.getElem?_cons_zero,Option.some.injEq] at slot
    subst slot
    simp only [demand,List.append_nil,List.getElem?_cons_zero,Option.some.injEq] at at_
    subst at_
    cases read.symm.trans readg
    exact ⟨rfl,row⟩
  | f + 1 => simp at raw

private theorem linking : Linking settings demand [object] [parsed] matched bound demand.request.options decoded.1 decoded.2.1 where
  same := same_files
  reads := .cons (fun f is => by cases read.symm.trans is; exact reads_) .nil
  unwrapped := rfl
  decoded := read_all
  bound := {
    names := fun f k s use global_ => by
      obtain ⟨rfl,at_⟩ := used_ use
      obtain ⟨rfl,named⟩ := named_start k s at_ global_
      refine ⟨_,rfl,.inl ⟨_,by rw [named]; exact start_wins,_,_,2#usize,1#u32,rfl,rfl,by simp only [parsed,Slice.from_val]; rfl,
        shndx 2#usize ⟨7#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩ _ (by simp only [parsed,Slice.from_val]; rfl) (by decide) rfl,rfl,
        .inl ⟨rfl,rfl⟩⟩⟩
    undefined := fun _ g mem weak => by
      obtain rfl := List.mem_singleton.mp mem
      rcases weak with h | h <;> cases h
    own := fun n is => by
      obtain ⟨g,mem,def_,_⟩ := is
      obtain rfl := List.mem_singleton.mp mem
      cases def_
    groups := fun f sec _ _ _ _ => by rw [keeps]; simp [bound] }

/-- **`GcDriven.marking` applies to a link**: its assumptions hold together for this one. -/
theorem marked : ∃ (ring : bald_gc_state.GroupRing) (roots : Set Place) (edges : Place → Place → Prop),
    Marking [object] [parsed] bound [start] roots edges (work ring).collectable live := by
  obtain ⟨ring,all⟩ := driven
  exact ⟨ring,all.marking linking⟩

/-- **`Graphed.uses` applies to it**: the drain follows the relocation of `a` to `b`. -/
theorem follows : ∃ ring, Drained (graph ring) (0,1) (0,2) := by
  obtain ⟨ring,all⟩ := driven
  refine ⟨ring,(all.graphed linking).uses (q := ⟨4,4,0,112,48,5,1,24⟩) (s := ⟨1,1,6,64,16,0,0,0⟩) (sym := 1) held (by rw [infos]; simp) rfl (by rw [infos]; simp) rfl
    (by decide) (by decide +kernel) ?_ (by rw [uses]; simp) (by decide) ?_ ?_ (by decide)⟩
  · intro w is
    rw [show Edited.called object info ⟨1,1,6,64,16,0,0,0⟩ = some [97] by decide +kernel] at is
    cases is
    unfold Equivalence.Traced
    decide +kernel
  · exact .own (us := [parsed]) (file := 0) (u := parsed) (v := 1#usize) (k := 2#u32) rfl (by simp [parsed]) (by simp only [parsed,Slice.from_val]; rfl) rfl
      (shndx 1#usize ⟨0#u32,3#u8,0#u8,2#u16,0#u64,0#u64⟩ _ (by simp only [parsed,Slice.from_val]; rfl) (by decide) rfl)
  · exact ⟨parsed,rfl,by simp [parsed,headers]⟩

#print axioms driven
#print axioms marked
#print axioms follows
end DrivenWitness
