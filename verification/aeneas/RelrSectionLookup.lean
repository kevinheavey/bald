import RelrDirectory

/-! The dynamic symbol table is selected by type. Its link selects the
string table. The GNU hash and PLT relocation tables are selected by name. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Directory
open Reader Replay Changes Edit

def byKind (rs : Slice Row) (k : Std.U32) :=
  rs.val.find? fun r => decide (r.kind = k)

theorem symbolsEq (rs : Slice Row) : decode.dynsym_section rs = ok (byKind rs 11#u32) := by
  obtain ⟨_,run⟩ := Reader.search
    decode.dynsym_section.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SectionBool
    () (fun r => decide (r.kind = 11#u32)) (by
      intro x
      simp [decode.dynsym_section.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SectionBool.call_mut,
        decode.SHT_DYNSYM])
    rs 0 rs.val (by simp)
  simp only [decode.dynsym_section,core.slice.Slice.iter,bind_ok,run,byKind]
  rfl

theorem extendedEq (rs : Slice Row) : decode.extended_section rs = ok (byKind rs 18#u32) := by
  obtain ⟨_,run⟩ := Reader.search
    decode.extended_section.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SectionBool
    () (fun r => decide (r.kind = 18#u32)) (by
      intro x
      simp [decode.extended_section.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SectionBool.call_mut,
        decode.SHT_SYMTAB_SHNDX])
    rs 0 rs.val (by simp)
  simp only [decode.extended_section,core.slice.Slice.iter,bind_ok,run,byKind]
  rfl

-- SHT_NOBITS has an empty file representation even when sh_size is nonzero.
def contents (s : Bytes) (r : Row) :=
  if r.kind = 8#u32 then Reader.window s 0 0 else Reader.window s r.offset.val r.size.val

def fetch (s : Bytes) : Option Row → Result (Option Bytes)
  | none => ok none
  | some r => r.bytes s

theorem fetchEq (s : Bytes) (r : Option Row) : fetch s r = ok (r.bind (contents s)) := by
  cases r with
  | none => rfl
  | some x =>
    obtain ⟨_,span,eq⟩ := returned (spanSpec s x.offset x.size)
    obtain ⟨_,empty,ez⟩ := returned (spanSpec s 0#u64 0#u64)
    simp [fetch,decode.Section.bytes,decode.SHT_NOBITS,contents,span,eq,empty,ez]
    split <;> rfl

def gnuHash : List Std.U8 :=
  [46#u8,103#u8,110#u8,117#u8,46#u8,104#u8,97#u8,115#u8,104#u8]

def relaPlt : List Std.U8 :=
  [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,112#u8,108#u8,116#u8]

def named (key : List Std.U8) (names : Bytes) (r : Row) :=
  (Names.read names r.name).map Slice.val == some key

noncomputable def findNamed (key : List Std.U8) (names : Bytes) : List Row → Result (Option Row)
  | [] => ok none
  | r :: rs => do
    let label ← decode.string names r.name
    if label.map Slice.val == some key then ok (some r) else findNamed key names rs

theorem findNamedEq (key : List Std.U8) (names : Bytes) (rs : List Row) :
    findNamed key names rs = ok (rs.find? (named key names)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [findNamed,Names.readEq,bind_ok,List.find?_cons,named,ih]
    cases ((Names.read names r.name).map Slice.val == some key) <;> rfl

#print axioms findNamedEq

noncomputable def search (t : Table) (names : Option Bytes) (key : List Std.U8) :=
  match names with
  | none => ok none
  | some ns => findNamed key ns t.rows.val

def byName (t : Table) (names : Option Bytes) (key : List Std.U8) :=
  names.bind fun ns => t.rows.val.find? (named key ns)

theorem searchEq (t : Table) (names : Option Bytes) (key : List Std.U8) :
    search t names key = ok (byName t names key) := by
  cases names <;> simp [search,byName,findNamedEq]

abbrev Plt := Option (Nat × Bytes)

-- retell keeps the first matching header's offset even if bytes() fails.
def pltData (s : Bytes) (row : Option Row) : Plt :=
  row.map fun r => (r.offset.val, (contents s r).getD (Slice.from [] (by scalar_tac)))

def readPlt (s : Bytes) : Option Row → Result Plt
  | none => ok none
  | some r => do
    let data ← r.bytes s
    ok (some (r.offset.val, data.getD (Slice.from [] (by scalar_tac))))

theorem pltEq (s : Bytes) (row : Option Row) : readPlt s row = ok (pltData s row) := by
  cases row with
  | none => rfl
  | some r =>
    have eq := fetchEq s (some r)
    simp only [fetch,Option.bind_some] at eq
    simp [readPlt,eq,pltData]

#print axioms pltEq

structure Parts where
  /-- A missing header skips the rebuild. A present header with an
  unreadable span rejects it. -/
  symbolHeader : Option Row
  dynsym : Option Dynsym.Table
  strings : Option Bytes
  /-- An absent section permits an empty export list. A matching section
  with an invalid file range must fail the rebuild even in that case. -/
  hash : Option (Option Bytes)
  plt : Plt

def linked (t : Table) (sym : Option Row) :=
  sym.bind fun r => t.rows.val[r.link.val]?

def assemble (sym : Option Row) (syms ext strs : Option Bytes) (hashRow : Option Row) (hashBytes : Option Bytes)
    (plt : Plt) : Parts :=
  ⟨sym, syms.map (fun data => ⟨data, ext⟩), strs,
    if hashRow.isSome then hashBytes.map some else some none, plt⟩

def parts (s : Bytes) (t : Table) : Parts :=
  let sym := byKind t.rows 11#u32
  let ext := byKind t.rows 18#u32
  let names := t.rows.val[t.names.val]?.bind (contents s)
  let hashRow := byName t names gnuHash
  assemble sym (sym.bind (contents s)) (ext.bind (contents s)) ((linked t sym).bind (contents s))
    hashRow (hashRow.bind (contents s)) (pltData s (byName t names relaPlt))

noncomputable def gather (s : Bytes) (t : Table) : Result Parts := do
  let sym ← decode.dynsym_section t.rows
  let ext ← decode.extended_section t.rows
  let syms ← fetch s sym
  let indices ← fetch s ext
  let strs ← fetch s (linked t sym)
  let names ← fetch s t.rows.val[t.names.val]?
  let hashRow ← search t names gnuHash
  let hashBytes ← fetch s hashRow
  let pltRow ← search t names relaPlt
  let plt ← readPlt s pltRow
  ok (assemble sym syms indices strs hashRow hashBytes plt)

theorem gatherEq (s : Bytes) (t : Table) : gather s t = ok (parts s t) := by
  simp only [gather,parts,symbolsEq,extendedEq,fetchEq,bind_ok,searchEq,pltEq]

def expected (s : Bytes) := (spec s).map (parts s)

noncomputable def locate (s : Bytes) : Result (Option Parts) := do
  let table ← read s
  match table with
  | none => ok none
  | some t =>
    let out ← gather s t
    ok (some out)

theorem locateEq (s : Bytes) (header : 64 ≤ s.val.length)
    (fits : Sections.extent s (field s 40 8) (field s 60 2)) :
    locate s = ok (expected s) := by
  simp only [locate,expected,readEq s header fits,bind_ok]
  cases spec s <;> simp [gatherEq]

-- The slice-size check in pack never rejects an admitted directory,
-- even for an extended count or a file with no section headers.
theorem complete (s : Bytes) (header : 64 ≤ s.val.length)
    (fits : Sections.extent s (field s 40 8) (field s 60 2)) :
    ∃ out, locate s = ok (some out) := by
  have bound := (countEq _ _ _ fits).2
  have len := s.property
  rw [locateEq _ header fits]
  unfold expected spec pack
  simp only [List.length_map,List.length_range]
  split
  · exact ⟨_,rfl⟩
  · omega

#print axioms complete
#print axioms gatherEq
#print axioms locateEq

end Relr.Extracted.Directory
