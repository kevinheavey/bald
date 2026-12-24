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

/-- A name that `Elf::find` looks for. It has no zero byte, so the early return for one never applies. -/
structure Key where
  text : Bytes
  clean : ∀ x ∈ text.val, x ≠ 0#u8

def gnuHash : Key where
  text := .from [46#u8,103#u8,110#u8,117#u8,46#u8,104#u8,97#u8,115#u8,104#u8] (by scalar_tac)
  clean := by simp

def relaPlt : Key where
  text := .from [46#u8,114#u8,101#u8,108#u8,97#u8,46#u8,112#u8,108#u8,116#u8] (by scalar_tac)
  clean := by simp

def named (key : Key) (names : Bytes) (r : Row) :=
  (Names.read names r.name).map Slice.val == some key.text.val

/-- A string ends where its zero byte is, so it is `key` when `key` and a zero byte are what is there. -/
private theorem ends (xs key : List Std.U8) (clean : ∀ x ∈ key, x ≠ 0#u8) :
    (xs.findIdx Names.nul < xs.length ∧ xs.take (xs.findIdx Names.nul) = key) ↔
      (xs[key.length]? = some 0#u8 ∧ xs.take key.length = key) := by
  constructor
  · rintro ⟨lt, eq⟩
    have len : key.length = xs.findIdx Names.nul := by
      rw [← eq, List.length_take, Nat.min_eq_left lt.le]
    have zero := List.findIdx_getElem (w := lt)
    rw [len, List.getElem?_eq_getElem lt]
    exact ⟨by simpa [Names.nul] using zero, eq⟩
  · rintro ⟨zero, eq⟩
    obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.mp zero
    have at_ : xs.findIdx Names.nul = key.length := by
      rw [List.findIdx_eq lt]
      refine ⟨by simp [Names.nul, is], fun j hj => ?_⟩
      have mem : xs[j] ∈ key := by
        have : xs[j] ∈ xs.take key.length := List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
        rwa [eq] at this
      simp [Names.nul, clean _ mem]
    rw [at_]
    exact ⟨lt, eq⟩

private theorem namedIff (key : Key) (names : Bytes) (r : Row) : named key names r = true ↔
    names.val[r.name.val + key.text.val.length]? = some 0#u8 ∧
      (names.val.drop r.name.val).take key.text.val.length = key.text.val := by
  have tail := ends (names.val.drop r.name.val) key.text.val key.clean
  rw [List.getElem?_drop] at tail
  rw [← tail]
  simp only [named, Names.read, beq_iff_eq]
  split <;> rename_i found
  · simp only [Option.map_some, Option.some.injEq, Slice.from_val]
    exact ⟨fun h => ⟨found, h⟩, fun h => h.2⟩
  · exact ⟨fun h => by simp at h, fun h => absurd h.1 found⟩

private theorem sameBytes (a b : Bytes) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact (List.map_injective_iff.mpr fun _ _ h => UScalar.eq_of_val_eq h).eq_iff

/-- The comparison of `Elf::find` reads the name that `string` gives and compares it. -/
theorem isNamedEq (key : Key) (names : Bytes) (r : Row) :
    decode.is_named names r key.text = ok (named key names r) := by
  have spec := namedIff key names r
  have max := names.property
  simp only [decode.is_named, core.convert.num.ptr_try_from_impls.TryFromUsizeU32.try_from, bind_ok,
    core.result.Result.ok, core.option.Option.and_then,
    decode.is_named.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionPairUsizeUsize.call_once,
    decode.is_named.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionPairUsizeUsize.call_mut,
    decode.is_named.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionPairUsizeUsize.call, lift]
  generalize place : Std.Usize.ofNatCore r.name.val _ = pos
  have posVal : pos.val = r.name.val := by rw [← place]; simp
  have len : (Slice.len key.text).val = key.text.val.length := by simp
  have check := Std.Usize.checked_add_bv_spec pos (Slice.len key.text)
  cases sum : Std.Usize.checked_add pos (Slice.len key.text) with
  | none =>
    rw [sum] at check
    change Std.Usize.max < pos.val + (Slice.len key.text).val at check
    have no : named key names r = false := by
      rw [Bool.eq_false_iff, Ne, spec, List.getElem?_eq_none (by omega)]
      simp
    simp [core.option.Try.branch, core.option.FromResidual.from_residual, core.option.Option.is_some_and, no]
  | some stop =>
    rw [sum] at check
    have stopVal : stop.val = r.name.val + key.text.val.length := by rw [← posVal, ← len]; exact check.2.1
    simp only [core.option.Try.branch, bind_ok, core.option.Option.is_some_and,
      decode.is_named.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeBool.call_once, core.slice.Slice.get]
    have at_ : names[stop]? = names.val[r.name.val + key.text.val.length]? := by rw [← stopVal]; rfl
    simp only [uncurry, bind_ok]
    rw [at_]
    cases zero : names.val[r.name.val + key.text.val.length]? with
    | none =>
      have no : named key names r = false := by rw [Bool.eq_false_iff, Ne, spec, zero]; simp
      simp [core.option.PartialEqOption.eq, no]
    | some b =>
      have inside := (List.getElem?_eq_some_iff.mp zero).1
      have fits : pos ≤ stop ∧ stop.val ≤ names.length := by
        refine ⟨?_, ?_⟩
        · change pos.val ≤ stop.val; omega
        · change stop.val ≤ names.val.length; omega
      have cut : names.val.slice pos.val stop.val = (names.val.drop r.name.val).take key.text.val.length := by
        rw [List.slice, posVal, stopVal, Nat.add_sub_cancel_left]
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.get, core.option.PartialEqOption.eq, core.cmp.impls.PartialEqShared.eq, fits, and_self, ite_true, bind_ok,
        sameBytes, Slice.from_val, cut, core.cmp.PartialEqU8, core.cmp.impls.PartialEqU8.eq]
      rw [zero] at spec
      have value : named key names r = (decide (b = 0#u8) &&
          decide ((names.val.drop r.name.val).take key.text.val.length = key.text.val)) := by
        rw [Bool.eq_iff_iff, spec]
        simp
      rw [value]
      by_cases b0 : b = 0#u8 <;> simp [b0]

noncomputable def findNamed (key : Key) (names : Bytes) : List Row → Result (Option Row)
  | [] => ok none
  | r :: rs => do
    let same ← decode.is_named names r key.text
    if same then ok (some r) else findNamed key names rs

theorem findNamedEq (key : Key) (names : Bytes) (rs : List Row) :
    findNamed key names rs = ok (rs.find? (named key names)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [findNamed,isNamedEq,bind_ok,List.find?_cons,ih]
    cases named key names r <;> rfl

#print axioms findNamedEq

noncomputable def search (t : Table) (names : Option Bytes) (key : Key) :=
  match names with
  | none => ok none
  | some ns => findNamed key ns t.rows.val

def byName (t : Table) (names : Option Bytes) (key : Key) :=
  names.bind fun ns => t.rows.val.find? (named key ns)

theorem searchEq (t : Table) (names : Option Bytes) (key : Key) :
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
