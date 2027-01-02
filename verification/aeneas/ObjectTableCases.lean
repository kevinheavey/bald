import InputParse

/-! Section and symbol tables at the limits of the format. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace ObjectTableCases

instance : Foreign Unit := by constructor <;> exact Unit

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- A flag that nobody has set. -/
def unset : core.sync.atomic.Atomic Bool (core.sync.atomic.private.Align1 Std.U8) := (false,id)

/-- The settings of a plain link in GNU mode. -/
def storage : bald_input_storage.LinkStorage (σ := Unit) where
  owner := ⟨0#usize,none,⟨(⟨()⟩,id),(),false,(⟨()⟩,id)⟩⟩
  parse := {
    gc_names := unset, defer_debug := unset, overlap_debug := unset, dependent_libraries := unset, gcc_offload := unset, ifunc_definitions := unset
    lld := unset, relocatable_lto := unset, relocatable_output := unset, native_names := ⟨none⟩, name_classes := ⟨none⟩, stale_name_classes := unset
    section_hints := ⟨none⟩, name_keys := ⟨0#usize,⟨[]⟩⟩, name_tables := () }

/-- The null section, whose sh_link can hold the index of the names. -/
def null : bald_binary_read.FixedRecordTable 64#usize :=
  ⟨(Array.make 64#usize ((List.range 64).map fun i => if i = 40 then 5#u8 else if i = 44 then 9#u8 else 0#u8)).to_slice,1#usize⟩

def named (encoded : Std.U16) : Option Nat := (value (bald_elf64_view.section_name_index null encoded)).map (·.val)

def NamesIndex := [named 0xffff#u16,named 7#u16]

def Companion := [value (bald_elf64_view.select_symtab_companion (some 3#usize) none 3#usize),
  value (bald_elf64_view.select_symtab_companion (some 3#usize) none 4#usize)]

def section_ (align : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,1#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,align,0#u64⟩

def Repaired : Option (List Nat) :=
  (value (bald_input_parse_tables.normalize.normalize_section_alignments (σ := Unit) storage
    (Array.make 3#usize [section_ 12#u64,section_ 16#u64,section_ 0#u64]).to_slice)).map fun s => s.val.map (·.sh_addralign.val)

def large (shndx : Std.U16) : Option Bool :=
  value (bald_input_parse_tables.SymbolRules.large_common
    { first_global := 1#usize, strtab := (Std.Array.empty Std.U8).to_slice, shndx_ext := (Std.Array.empty Std.U32).to_slice,
      sections := 1#usize, machine := 62#u16, merge_sections := (Std.Array.empty Std.U64).to_slice }
    ⟨0#u32,0#u8,0#u8,shndx,0#u64,0#u64⟩)

def LargeCommon := [large 0xff02#u16,large 0xfff2#u16]

/-- A local symbol before and at the first global one. -/
def EarlyLocal : List (Option Bool) :=
  let rules : bald_input_parse_tables.SymbolRules :=
    { first_global := 2#usize, strtab := (Std.Array.empty Std.U8).to_slice, shndx_ext := (Std.Array.empty Std.U32).to_slice,
      sections := 1#usize, machine := 62#u16, merge_sections := (Std.Array.empty Std.U64).to_slice }
  [1#usize,2#usize].map fun i => value (rules.misplaced false i ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩)

/-- The same local function on either side of the global boundary. -/
def QuickBinding : List (Option Bool) :=
  let rules : bald_input_parse_tables.SymbolRules :=
    { first_global := 2#usize, strtab := (Array.make 1#usize [0#u8]).to_slice, shndx_ext := (Std.Array.empty Std.U32).to_slice,
      sections := 2#usize, machine := 62#u16, merge_sections := (Std.Array.empty Std.U64).to_slice }
  [1#usize,2#usize].map fun i => value (rules.ordinary i ⟨0#u32,2#u8,0#u8,1#u16,0#u64,0#u64⟩)

open bald_input_parse_groups

/-- Nothing arbitrary that a case needs is more than a zero. The cache notes a record exactly if it has two globals and one signature. -/
instance : Calls Unit := by
  constructor <;>
    first
    | exact fun _ (r : bald_input_cache_store.ParsedFileRecord) => ok (if r.meta.len = 2#usize ∧ r.sig.len = 1#usize then some () else none)
    | (intros
       first
       | exact ok 0#u32
       | exact fail .undef)

def group (shard : Std.U8) : bald_input_types.ComdatGroup := ⟨0#u64,.from [] (by simp),0#u32,shard,true⟩

/-- Four groups in three shards. -/
def GroupOrder : Option (List Nat × List Nat) :=
  (value (by_shard (σ := Unit) storage (Array.make 4#usize [group 3#u8,group 0#u8,group 3#u8,group 1#u8]).to_slice)).map
    fun (order,offsets) => (order.val.map (·.val),offsets.val.map (·.val))

def keys : bald_input_name.NameHashKeys := Std.Array.repeat 1026#usize 0#u64

/-- The name `AB`. -/
def GlobalRow : Option Nat :=
  (value (global_row keys (Array.make 3#usize [65#u8,66#u8,0#u8]).to_slice ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩)).map (·.len.val)

/-- An object with three sections has members 1 and 2. -/
def MissingMember := [value (missing_member (Array.make 2#usize [1#u32,2#u32]).to_slice 3#usize),
  value (missing_member (Array.make 1#usize [3#u32]).to_slice 3#usize)]

/-- The last section is a member like the others. -/
def LastMember := value (missing_member (Array.make 1#usize [2#u32]).to_slice 3#usize)

/-- LLD's rules take a group of one member with the flags 0 and 1. -/
def GroupFlags : List Bool := [0#u32,1#u32].map fun flags => match value (bald_input_groups.check (toStr "a") 1#usize (4#u64,8#u64) (some flags)) with
  | some (.Ok _) => true
  | _ => false

/-- LLD's rules take local, global and weak symbols. -/
def KnownBinding : List Bool := [0#u8,16#u8,32#u8].map fun info => match value (bald_input_policy.symbol (toStr "a") ⟨0#u32,info,0#u8,1#u16,0#u64,0#u64⟩) with
  | some (.Ok _) => true
  | _ => false

def CopiedWords : Option (List Nat) :=
  (value (copy_words (Array.make 8#usize [1#u8,0#u8,0#u8,0#u8,2#u8,1#u8,0#u8,0#u8]).to_slice
    (Array.make 3#usize [7#u32,8#u32,9#u32]).to_slice)).map fun s => s.val.map (·.val)

/-- A closure that returns its index. -/
def same_index : core.ops.function.FnMut Unit Std.Usize (core.result.Result Std.Usize Unit) :=
  { FnOnceInst := { call_once := fun _ i => ok (.Ok i) }, call_mut := fun f i => ok (.Ok i,f) }

/-- The slots of the arena hold what the closure returns for 0, 1 and 2. -/
def FilledSlots : Option (List Nat) :=
  (value (bald_input_storage.LinkStorage.try_fill (σ := Unit) core.marker.CopyUsize same_index storage 3#usize ())).bind fun
    | .Ok s => some (s.val.map (·.val))
    | .Err _ => none

/-- An object with rows for two groups from a relink cache, but without symbols. -/
def object : Object (σ := Unit) :=
  let row (len : Std.U32) : bald_input_facts.member.GsymMeta := ⟨len,0#u32,0#u64,0#u64⟩
  let none_ : Slice Std.U8 := (Std.Array.empty Std.U8).to_slice
  { storage := storage, keys, «name» := toStr "a.o", globals := (Std.Array.empty _).to_slice,
    headers := ⟨none_,⟨Std.Array.repeat 16#usize 0#u8,0#u16,0#u16,0#u32,0#u64,0#u64,0#u64,0#u32,0#u16,0#u16,0#u16,0#u16,0#u16,0#u16⟩,
      (Std.Array.empty _).to_slice,none_⟩,
    symbols :=
      { symbols := (Std.Array.empty _).to_slice, strtab := (Array.make 3#usize [0#u8,65#u8,0#u8]).to_slice,
        shndx_ext := (Std.Array.empty _).to_slice, first_global := 1#usize, symbol_features := 0#u16, has_merge_symbol := false,
        has_large_common := false, renamed_references := false, versioned_globals := false },
    cached := some (Array.make 2#usize [row 1#u32,row 2#u32]).to_slice }

/-- The second group has the second row of the relink cache. -/
def CachedRow : Option (Option Nat) := (value (known_signature object 1#usize 0#usize 0#usize)).map fun r => r.map (·.len.val)

/-- A signature behind the last symbol is an error, not a panic. -/
def MissingSignature : Option Bool := (value (signature object 0#usize 0#usize)).map fun | .Ok _ => true | .Err _ => false

/-- An object with GCC's mark and no section of intermediate code is not refused. -/
def SlimMarker : Option Bool :=
  let tables : bald_input_parse_tables.SymbolTables :=
    { symbols := (Array.make 1#usize [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩]).to_slice, strtab := (Array.make 15#usize [95#u8,95#u8,103#u8,110#u8,117#u8,95#u8,108#u8,116#u8,111#u8,95#u8,115#u8,108#u8,105#u8,109#u8,0#u8]).to_slice,
      shndx_ext := (Std.Array.empty Std.U32).to_slice, first_global := 1#usize, symbol_features := 0#u16, has_merge_symbol := false,
      has_large_common := false, renamed_references := false, versioned_globals := false }
  (value (reject_slim_lto storage (toStr "a.o") tables false false)).map fun | .Ok _ => true | .Err _ => false

/-- One word of bits is enough for two sections. -/
def MemberBits : Option (List Nat) :=
  let header (size : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,0#u32,0#u64,0#u64,0#u64,size,0#u32,0#u32,0#u64,0#u64⟩
  let copied : bald_section_class.SectionClass := bald_section_class.SectionClass.COPIED
  (value (bald_input_groups.comdat_group_bytes (σ := Unit) storage (Array.make 2#usize [header 7#u64,header 5#u64]).to_slice
    (Array.make 2#usize [copied,copied]).to_slice
    (Array.make 1#usize [⟨0#u64,(Array.make 1#usize [1#u32]).to_slice,0#u32,0#u8,true⟩]).to_slice)).map fun s => s.val.map (·.val)

open bald_reloc_records in
/-- As many rows as `n`. -/
def table (n : Std.Usize) : Relocations := .Full (Slice.from (List.replicate n.val ⟨0#u64,0#u64,0#i64⟩) (by simp; scalar_tac))

/-- The first section has no table, and the others lead to theirs. -/
def TableOf : List (Option Nat) :=
  let relas : bald_input_relocations.RelaTables :=
    ⟨(Array.make 3#usize [0#u32,2#u32,1#u32]).to_slice,(Array.make 2#usize [table 1#usize,table 3#usize]).to_slice,false,Slice.new _⟩
  [0#usize,1#usize,2#usize].map fun s => (value (relas.get s)).bind fun rows => (value (bald_reloc_records.Relocations.len rows)).map (·.val)

/-- The second table belongs to the third section. -/
def SecondTable : Option (Nat × List Nat) :=
  (value (bald_input_relocations.install (Array.make 2#usize [some (table 1#usize),none]).to_slice 1#usize
    (Array.make 3#usize [0#u32,1#u32,0#u32]).to_slice 2#usize (table 3#usize))).map fun (_,n,slots) => (n.val,slots.val.map (·.val))

/-- Relocations may apply to the first section, but not to the null section. -/
def FirstTarget := [0#usize,1#usize].map fun i =>
  value (bald_input_relocations.read_table.closure.Insts.CoreOpsFunctionFnOnceTupleShared7Shared5ShdrBool.call_once false i (section_ 0#u64))

/-- Only the whole mark stands for a missing member of a thin archive. -/
def MissingThin := [value (bald_input_storage.is_missing_thin_member bald_input_storage.MISSING_THIN_MEMBER.to_slice),
  value (bald_input_storage.is_missing_thin_member (Std.Array.repeat 32#usize 127#u8).to_slice)]

/-- With two sections, a link order may name the second but not a third. -/
def LinkOrder := [1#u32,2#u32].map fun link =>
  let ordered : bald_elf_abi.Shdr := ⟨0#u32,1#u32,0x80#u64,0#u64,0#u64,0#u64,link,0#u32,0#u64,0#u64⟩
  let classes := (Array.make 1#usize [bald_section_class.SectionClass.COPIED]).to_slice
  (value (bald_input_section_classify.classify_range (σ := Unit)
    { «name» := toStr "a.o", e_machine := 62#u16, lld := false, gc_names := false, hinter := none, lazy_relas := .from [] (by simp),
      names := { sections := (Array.make 2#usize [ordered,section_ 0#u64]).to_slice, shstrtab := (Array.make 1#usize [0#u8]).to_slice,
                 lengths := (Array.make 2#usize [1#u32,1#u32]).to_slice },
      relas := { slots := .from [] (by simp), tables := .from [] (by simp), deferred := false, compact := Slice.new _ } } 0#usize classes (.from [] (by simp)))).map
    fun | (.Ok _,_) => true | (.Err _,_) => false

open bald_input_decompress in
/-- A null section stays as it is, even if it lies outside the file. -/
def NullSection : Option Bool :=
  let outside : bald_elf_abi.Shdr := ⟨0#u32,0#u32,0#u64,0#u64,64#u64,8#u64,0#u32,0#u32,0#u64,0#u64⟩
  let stab := (Array.make 6#usize [46#u8,115#u8,116#u8,97#u8,98#u8,0#u8]).to_slice
  (value (sections.Rewriter.rewrite (σ := Unit)
    { storage := storage, «name» := toStr "a.o", defer_debug := false, overlap := false,
      inputs := { data := (Array.make 1#usize [0#u8]).to_slice, headers := (Array.make 1#usize [outside]).to_slice, names := stab,
                  elf32 := false, lld := false, has_rewrites := true } } .alone 0#usize)).map fun | .Ok o => o.isNone | .Err _ => false

/-- The size of the contents is in the third word of the header, before their alignment. -/
def PackedSize : Option (Option Nat) :=
  let header : bald_elf_abi.Shdr := ⟨0#u32,1#u32,0x800#u64,0#u64,0#u64,24#u64,0#u32,0#u32,0#u64,0#u64⟩
  let stream : Slice Std.U8 := .from ((List.range 24).map fun i => if i = 0 ∨ i = 16 then 1#u8 else if i = 8 then 5#u8 else 0#u8) (by simp; scalar_tac)
  (value (bald_input_decompress.compressed_stream stream header false false false)).map fun | .Ok (s,_) => some s.size.val | .Err _ => none

/-! Compact relocation tables with changed fields, long numbers and a row that does not fit into twelve bytes. -/

def crel (l : List Std.U8) (n : Std.Usize) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Option (List (Nat × Nat × Int)) := do
  let .Ok (table : bald_elf_crel.CrelTable) ← value (bald_elf_crel.CrelTable.parse (.from l h)) | none
  let (.Ok _,out) ← value (table.full (Array.repeat n none).to_slice) | none
  out.val.mapM fun slot => slot.map fun x => (x.r_offset.val,x.r_info.val,x.r_addend.val)

/-- Two rows with explicit addends. The second only moves the offset by 2^4 and the type by minus one. -/
def CrelPair := crel [20#u8,15#u8,1#u8,2#u8,124#u8,130#u8,1#u8,127#u8] 2#usize

/-- The same negative addend and type delta, each with redundant sign bytes. -/
def CrelLongPair := crel
  [20#u8,15#u8,1#u8,2#u8,252#u8,255#u8,127#u8,130#u8,1#u8,255#u8,255#u8,127#u8] 2#usize

/-- An addend that needs a second digit. -/
def CrelTwo := crel [12#u8,4#u8,129#u8,1#u8] 1#usize

/-- A number that ends with its tenth digit. -/
def CrelLongest := (value (bald_elf_crel.leb true (.from [128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,128#u8,127#u8] (by simp; scalar_tac)) 0#usize)).bind
  fun (r,p) => match r with | .Ok (v : Std.U64) => some (v.val,p.val) | .Err _ => none

/-- An offset of 2^32. -/
def CrelFar := crel [12#u8,132#u8,128#u8,128#u8,128#u8,128#u8,1#u8,5#u8] 1#usize

/-- A table with one byte for its only record. -/
def CrelTight := crel [8#u8,0#u8] 1#usize

def packed (info : Std.U64) : Option (Option Nat) :=
  value (bald_reloc_records.CompactRela.encode ⟨4194303#u64,info,(-1)#i64⟩ >>= fun
    | some c => do
      let x ← bald_reloc_records.CompactRela.decode c
      ok (some x.r_info.val)
    | none => ok none)

/-- The largest type and symbol that fit, and the next symbol. -/
def CrelPacked := [packed 281470681744383#u64,packed 281474976710656#u64]

/-- The four bytes at offset 1 are the addend -2, and a type without a field has none. -/
def Implicit : Option (List Int) :=
  let row (kind : Std.U64) : bald_elf_abi.Rela := ⟨1#u64,kind,0#i64⟩
  let data : Slice Std.U8 := (Array.make 6#usize [0#u8,254#u8,255#u8,255#u8,255#u8,1#u8]).to_slice
  let target : bald_elf_abi.Shdr := ⟨0#u32,1#u32,0#u64,0#u64,0#u64,6#u64,0#u32,0#u32,0#u64,0#u64⟩
  (value (bald_input_relocation_rows.read_addends (Array.make 2#usize [row 2#u64,row 35#u64]).to_slice data (some data) 6#u64 target 62#u16)).bind
    fun | (.Ok _,rows) => some (rows.val.map (·.r_addend.val)) | (.Err _,_) => none

/-- The field ends where the section does. -/
def FieldEnd : Option (List Int) :=
  let data : Slice Std.U8 := (Array.make 5#usize [0#u8,254#u8,255#u8,255#u8,255#u8]).to_slice
  let target : bald_elf_abi.Shdr := ⟨0#u32,1#u32,0#u64,0#u64,0#u64,5#u64,0#u32,0#u32,0#u64,0#u64⟩
  (value (bald_input_relocation_rows.read_addends (Array.make 1#usize [⟨1#u64,2#u64,0#i64⟩]).to_slice data (some data) 5#u64 target 62#u16)).bind
    fun | (.Ok _,rows) => some (rows.val.map (·.r_addend.val)) | (.Err _,_) => none

/-- A row may lie at the end of its section. The maxima make the check look at each row. -/
def RowAtEnd : Option Bool :=
  (value (bald_reloc_records.bounds.check_allocated (toStr "") 5#u32 (.Full (Array.make 1#usize [⟨4#u64,0#u64,0#i64⟩]).to_slice) false 4#u64 (9#u32,0#u64))).map
    fun | .Ok _ => true | .Err _ => false

/-- The first row lies behind the section, the second does not. -/
def RowBehind : Option Bool :=
  (value (bald_input_relocations.check_one (toStr "") 5#u32
    (.Full (Array.make 2#usize [⟨9#u64,0#u64,0#i64⟩,⟨1#u64,0#u64,0#i64⟩]).to_slice,false,4#u64))).map fun | .Ok _ => true | .Err _ => false

open bald_input_decompress in
/-- The third and the fourth of four sections are large streams, so the last one gets its own group. -/
def StreamGroups : Option (List (Nat × Nat)) :=
  let header (flags size : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,1#u32,flags,0#u64,0#u64,size,0#u32,0#u32,0#u64,0#u64⟩
  (value (sections.stream_groups (Array.make 4#usize [header 0x800#u64 7#u64,header 0#u64 0x40000#u64,header 0x800#u64 0x40000#u64,
    header 0x800#u64 0x40001#u64]).to_slice)).map fun gs => gs.val.map fun g => (g.start.val,g.end.val)

open bald_input_decompress in
/-- The parallel path leaves two null sections as they are, one worker for each. -/
def ParallelSections : Option Bool :=
  let null : bald_elf_abi.Shdr := ⟨0#u32,0#u32,0#u64,0#u64,64#u64,8#u64,0#u32,0#u32,0#u64,0#u64⟩
  (value (sections.Rewriter.rewrite_groups (σ := Unit)
    { storage := storage, «name» := toStr "a.o", defer_debug := false, overlap := false,
      inputs := { data := (Array.make 1#usize [0#u8]).to_slice, headers := (Array.make 2#usize [null,null]).to_slice,
                  names := (Array.make 1#usize [0#u8]).to_slice, elf32 := false, lld := false, has_rewrites := true } }
    (.mk (fun _ => .at 1 .whole .whole) (fun _ => 0) (fun _ => .alone))
    (.from [⟨0#usize,1#usize⟩,⟨1#usize,2#usize⟩] (by simp; scalar_tac)) ⟨[]⟩)).map fun | (.Ok _,_) => true | (.Err _,_) => false

open bald_input_decompress in
/-- The table of new contents gives back the byte 5 that it got for section 7. -/
def TableEntry : Option (List Nat) :=
  (value (do
    let table ← sections.Overrides.Insts.CoreDefaultDefault.default
    let table ← sections.Overrides.set table (7#u32,.Ready (Array.make 1#usize [5#u8]).to_slice,1#u64)
    sections.Overrides.bytes (σ := Unit) table 7#u32)).bind fun
    | some (.Ok bytes) => some (bytes.val.map (·.val))
    | _ => none

open bald_input_decompress in
/-- The eager decoder asks the ordinary one, which has no result here. -/
def EagerDecoder : Bool :=
  (value (Stream.decode_eager (σ := Unit) ⟨3#u32,0#u64,(Std.Array.empty Std.U8).to_slice,false⟩ .alone)).isSome

open bald_input_section_classify in
/-- Three sections in chunks of two, for two workers. The last section is placed in the order of another one. -/
def chunks (hinter : Option (Bool × (bald_elf_abi.Shdr → Slice Std.U8 → Std.U16 → Str → Bool → Result Std.U32))) (hints : Slice Std.U32) : Option (List Nat × List Nat) :=
  let ordered : bald_elf_abi.Shdr := ⟨0#u32,1#u32,0x80#u64,0#u64,0#u64,0#u64,1#u32,0#u32,0#u64,0#u64⟩
  let sections := (Array.make 3#usize [section_ 0#u64,section_ 0#u64,ordered]).to_slice
  let classes := (Array.make 3#usize [bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.COPIED,
    bald_section_class.SectionClass.COPIED]).to_slice
  (value (classify_chunks (σ := Unit) (.mk (fun _ => .at 1 .whole .whole) (fun _ => 0) (fun _ => .alone))
    { «name» := toStr "a.o", e_machine := 62#u16, lld := false, gc_names := false, hinter, lazy_relas := .from [] (by simp),
      names := { sections, shstrtab := (Array.make 1#usize [0#u8]).to_slice, lengths := (Array.make 3#usize [1#u32,1#u32,1#u32]).to_slice },
      relas := { slots := .from [] (by simp), tables := .from [] (by simp), deferred := false, compact := Slice.new _ } } 2#usize classes hints)).bind
    fun | (.Ok sum,_,hints) => some (sum.link_order_sections.val.map (·.val),hints.val.map (·.val)) | (.Err _,_) => none

def ParallelClasses := chunks none (.from [] (by simp))

def LostChunk := ParallelClasses

/-- Here a hinter gives each section the hint 7. -/
def ParallelHints := chunks (some (true,fun _ _ _ _ _ => ok 7#u32)) (Array.make 3#usize [0#u32,0#u32,0#u32]).to_slice

/-- A section of 65536 bytes is too long for the table, one of 7 bytes is not. -/
def LongSection : Option (List Nat) :=
  let header (size : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,0#u32,0#u64,0#u64,0#u64,size,0#u32,0#u32,0#u64,0#u64⟩
  (value (bald_input_facts.section_sizes.SectionSizes.record_loop ⟨0#usize,2#usize⟩ (Array.make 2#usize [header 65536#u64,header 7#u64]).to_slice
    (Array.make 2#usize [1#u16,1#u16]).to_slice)).map fun s => s.val.map (·.val)

/-- An archive scan finds the name `AB` at offset 1. -/
def ScannedName : Option (List Nat) :=
  let rows : bald_input_scan.rows.Rows (σ := Unit) := {
    storage := storage, «name» := toStr "", view := {
      section_headers := { bytes := (Std.Array.empty Std.U8).to_slice, len := 0#usize }, section_names := (Std.Array.empty Std.U8).to_slice,
      section_table_offset := 0#usize, object_type := 1#u16, machine := 62#u16 },
    keys, strtab := (Array.make 4#usize [0#u8,65#u8,66#u8,0#u8]).to_slice, extended := (Std.Array.empty Std.U8).to_slice, first_global := 1#usize }
  let record : Std.Array Std.U8 24#usize := Array.make 24#usize [1#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
  (value (rows.fill (Array.make 1#usize [record]).to_slice (Array.make 1#usize [⟨0#u32,0#u32,0#u64,0#u64⟩]).to_slice)).bind fun
    | (.Ok _,out) => some (out.val.map (·.len.val))
    | (.Err _,_) => none

/-- A note of the scan changes no length. -/
def MarkedRow : Option (List Nat) :=
  (value (bald_input_facts.member.ArchiveMetadata.add_flags (Array.make 1#usize [⟨3#u32,0#u32,0#u64,0#u64⟩]).to_slice 0#usize 4#u32)).map fun p =>
    p.1.val.map (·.len.val)

/-- The number of the section that holds the names. -/
def LinkedStrings : Option Nat :=
  (value (bald_elf64_view.SectionHeader.link ⟨⟨Array.make 64#usize ((List.range 64).map fun i => if i = 40 then 5#u8 else if i = 44 then 9#u8 else 0#u8)⟩⟩)).map (·.val)

/-- The walk of a scan keeps the number of the section that holds the symbol table. -/
def KeptTable : Option Nat :=
  let table : bald_elf64_view.SectionHeader := ⟨⟨Array.make 64#usize ((List.range 64).map fun i => if i = 4 then 2#u8 else 0#u8)⟩⟩
  (value (bald_input_scan.Tables.note ⟨none,none⟩ 3#usize table)).bind fun p => p.2.symbols.map (·.1.val)

/-- The parser gives the cache the hashes of the globals and those of the groups, each in its place. -/
def RecordedRows : Option Bool :=
  let row : bald_input_facts.member.GsymMeta := ⟨0#u32,0#u32,0#u64,0#u64⟩
  let bytes := (Std.Array.empty Std.U8).to_slice
  (value (record_tables (σ := Unit) none (some ⟨false,toStr "a.o",0#u64,1#u32⟩)
    ⟨bytes,⟨Std.Array.repeat 16#usize 0#u8,1#u16,62#u16,1#u32,0#u64,0#u64,0#u64,0#u32,64#u16,0#u16,0#u16,64#u16,0#u16,0#u16⟩,(Std.Array.empty _).to_slice,bytes⟩
    { symbols := (Std.Array.empty _).to_slice, strtab := bytes, shndx_ext := (Std.Array.empty _).to_slice, first_global := 0#usize,
      symbol_features := 0#u16, has_merge_symbol := false, has_large_common := false, renamed_references := false, versioned_globals := false } ⟨none,0#u64⟩
    ⟨(Array.make 2#usize [row,row]).to_slice,(Array.make 1#usize [row]).to_slice,(Std.Array.empty _).to_slice⟩)).map (·.isSome)

end ObjectTableCases
