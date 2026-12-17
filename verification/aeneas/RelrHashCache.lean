import RelrStored
import RelrDynsym

/-! The optional fast path for a symbol rebuild. For retired names keep
the last name at each index. For added definitions only membership
matters. A scan request from either group discards the entire cache. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes.Gnu
open decode Names InPlace

abbrev Hits := List (Std.Usize × Text)

def queries (p : Candidates.Source) (t : Text) (h : Shape) : List Text → Hits → Option Hits
  | [], acc => some acc
  | key::keys, acc => do
    let hit ← lookup p t h key
    queries p t h keys (match hit with | some i => (i,key)::acc | none => acc)

noncomputable def runQueries (p : Candidates.Source) (t : Text) (h : Shape) :
    List Text → Hits → Result (Option Hits)
  | [], acc => ok (some acc)
  | key::keys, acc => do
    let result ← lookupRust p t h key
    match result with
    | none => ok none
    | some none => runQueries p t h keys acc
    | some (some i) => runQueries p t h keys ((i,key)::acc)

theorem queriesEq (p : Candidates.Source) (t : Text) (h : Shape) (keys : List Text) (acc : Hits) :
    runQueries p t h keys acc = ok (queries p t h keys acc) := by
  induction keys generalizing acc with
  | nil => rfl
  | cons key keys ih =>
    simp only [runQueries,queries,lookupEq,bind_ok]
    cases lookup p t h key with
    | none => rfl
    | some hit => cases hit <;> simp [ih]

def added (p : Candidates.Source) :=
  p.defined.filter fun key => p.added.any fun names => Candidates.has names key

def cache (p : Candidates.Source) (t : Text) (h : Shape) : Option Candidates.Cache := do
  let hashes ← stored t h p.symbols.val.length
  let retired ← queries p t h p.retired []
  let existing ← queries p t h (added p) []
  some ⟨idx h.first.val, hashes, retired, existing.map Prod.snd⟩

noncomputable def cacheRust (p : Candidates.Source) (t : Text) (h : Shape) :
    Result (Option Candidates.Cache) := do
  let found ← storedRust t h p.symbols.val.length
  match found with
  | none => ok none
  | some hashes =>
    let prior ← runQueries p t h p.retired []
    match prior with
    | none => ok none
    | some retired =>
      let existing ← runQueries p t h (added p) []
      ok (existing.map fun xs => ⟨idx h.first.val, hashes, retired, xs.map Prod.snd⟩)

theorem cacheEq (p : Candidates.Source) (t : Text) (h : Shape) :
    cacheRust p t h = ok (cache p t h) := by
  simp only [cacheRust,cache,storedEq,queriesEq,bind_ok]
  cases stored t h p.symbols.val.length <;> cases queries p t h p.retired [] <;>
    cases queries p t h (added p) [] <;> rfl

-- An absent section can be valid for an empty export list. A present
-- section with an invalid header cannot yield a successful rebuild.
def prepare (p : Candidates.Source) : Option Text → Option Candidates.Inputs
  | none => some ⟨p,none,none⟩
  | some t => do
    let h ← shape t
    some ⟨p,some (h.first,h.buckets),cache p t h⟩

noncomputable def prepareRust (p : Candidates.Source) :
    Option Text → Result (Option Candidates.Inputs)
  | none => ok (some ⟨p,none,none⟩)
  | some t => do
    let header ← Shape.read t
    match header with
    | none => ok none
    | some h =>
      let result ← cacheRust p t h
      ok (some ⟨p,some (h.first,h.buckets),result⟩)

theorem prepareEq (p : Candidates.Source) (table : Option Text) (wide : Wide) :
    prepareRust p table = ok (prepare p table) := by
  cases table with
  | none => rfl
  | some t =>
    simp only [prepareRust,prepare,shapeEq t wide,bind_ok]
    cases shape t <;> simp [cacheEq]

def inputs (dynsym : Option Dynsym.Table) (request : Candidates.Request) (table : Option Text) :
    Option Candidates.Inputs := do
  let symbols ← Dynsym.rows dynsym
  prepare ⟨request,symbols⟩ table

noncomputable def runInputs (dynsym : Option Dynsym.Table) (request : Candidates.Request)
    (table : Option Text) : Result (Option Candidates.Inputs) := do
  let result ← Dynsym.readTable dynsym
  match result with
  | none => ok none
  | some symbols => prepareRust ⟨request,symbols⟩ table

theorem inputsEq (dynsym : Option Dynsym.Table) (request : Candidates.Request)
    (table : Option Text) (wide : Wide) :
    runInputs dynsym request table = ok (inputs dynsym request table) := by
  simp only [runInputs,Dynsym.tableEq,bind_ok,inputs]
  cases Dynsym.rows dynsym <;> simp [prepareEq _ _ wide]

structure Plan (dynsym : Option Dynsym.Table) where
  request : Candidates.Request
  table : Option Text
  wide : Wide
  valid : (inputs dynsym request table).isSome
  success : (Candidates.spec ((inputs dynsym request table).get valid)).isSome
  checks : Selection.Checks ((Candidates.spec ((inputs dynsym request table).get valid)).get success)

variable {dynsym : Option Dynsym.Table}

def Plan.base (p : Plan dynsym) : Candidates.Plan :=
  ⟨(inputs dynsym p.request p.table).get p.valid,p.success,p.checks⟩

noncomputable def build (p : Plan dynsym) : Result (Option Selection.Inputs) := do
  let result ← runInputs dynsym p.request p.table
  match result with
  | none => ok none
  | some raw => Candidates.build raw

theorem ready (p : Plan dynsym) : build p = ok (some p.base.selected.toInputs) := by
  have eq : inputs dynsym p.request p.table = some p.base.raw := by simp [Plan.base]
  simp only [build,inputsEq _ _ _ p.wide,eq,bind_ok]
  exact Candidates.ready p.base

#print axioms cacheEq
#print axioms ready

-- The two hashes differ only in bit zero. Both chain words on disk
-- are identical because each symbol ends its bucket.
private def a : Text := Slice.from [97#u8] (by scalar_tac)
private def b : Text := Slice.from [98#u8] (by scalar_tac)
private def c : Text := Slice.from [99#u8] (by scalar_tac)
private def request : Candidates.Request :=
  { strings := Slice.from [0#u8,97#u8,0#u8,98#u8,0#u8] (by scalar_tac)
    unimported := []
    imported := 0#usize
    retired := [b]
    unexported := []
    unused := []
    defined := [a,b,c]
    added := some [a,b,c]
    numbered := Slice.from [] (by scalar_tac) }

private def sample (offset : Std.U32) : Candidates.Source :=
  ⟨request, Slice.from [(⟨0#u32,0#u64⟩,0#u32), (⟨1#u32,0#u64⟩,1#u32),
    (⟨1#u32,0#u64⟩,offset)] (by scalar_tac)⟩

private def table (n second flag : Std.U8) : Text :=
  Slice.from [n,0#u8,0#u8,0#u8, 1#u8,0#u8,0#u8,0#u8,
    1#u8,0#u8,0#u8,0#u8, 5#u8,0#u8,0#u8,0#u8,
    0#u8,0#u8,0#u8,0#u8, 0#u8,0#u8,0#u8,0#u8,
    1#u8,0#u8,0#u8,0#u8, second,0#u8,0#u8,0#u8,
    flag,182#u8,2#u8,0#u8, 7#u8,182#u8,2#u8,0#u8] (by scalar_tac)

private def good := table 2#u8 2#u8 7#u8
private def repeated := table 2#u8 0#u8 6#u8
private def header : Shape := ⟨2#u32,1#u32,1#u32,5#u32⟩

-- A null entry, an ordinary entry, an extended entry and a partial tail.
-- The third row must use the third extended word, even though it is
-- the first row that needs one.
private def image : Dynsym.Table :=
  { data := Slice.from (List.replicate 24 0#u8 ++
      [1#u8,0#u8,0#u8,0#u8, 18#u8,2#u8,52#u8,18#u8,
       1#u8,0#u8,0#u8,0#u8, 0#u8,0#u8,0#u8,1#u8,
       4#u8,0#u8,0#u8,0#u8, 0#u8,0#u8,0#u8,0#u8,
       3#u8,0#u8,0#u8,0#u8, 17#u8,0#u8,255#u8,255#u8] ++
      List.replicate 16 0#u8 ++ [42#u8]) (by simp; scalar_tac)
    extended := some (Slice.from [0#u8,0#u8,0#u8,0#u8, 0#u8,0#u8,0#u8,0#u8,
      2#u8,0#u8,1#u8,0#u8] (by scalar_tac)) }

private def badIndex : Dynsym.Table := { image with extended := some a }

#guard (Dynsym.entry image 1).map (fun x =>
  (x.name.val,x.info.val,x.other.val,x.shndx.val,x.value.val,x.size.val)) ==
  some (1,18,2,4660,72057594037927937,4)
#guard (Dynsym.forFilter (some image)).length == 3
#guard Dynsym.sectionAt (Dynsym.forFilter (some image)) 2#u32 == some 65538#u32
#guard Dynsym.sectionAt (Dynsym.forFilter (some image)) 3#u32 == none
#guard (Dynsym.rows (some { image with extended := none })).isNone
#guard (Dynsym.forFilter (some badIndex)).isEmpty
#guard (inputs (some badIndex) request (some good)).isNone
#guard (inputs none request (some good)).isNone
#guard (Dynsym.forFilter none).isEmpty
#guard (Dynsym.rows (some ⟨a,none⟩)).isSome

#guard ((inputs (some image) request (some good)).bind Candidates.spec).map (fun p =>
  p.entries.val.map fun e => (e.old.map UScalar.val,e.hash.val)) ==
  some [(some 1,177670),(some 2,177671),(none,177672)]
#guard ((inputs (some image) request (some good)).bind Candidates.Inputs.cache).map (fun x =>
  (x.hashes.val.map UScalar.val, x.retired.map (fun r => r.1.val),
   Candidates.has x.existing a, Candidates.has x.existing b, Candidates.has x.existing c)) ==
  some ([177670,177671],[2],true,true,false)
#guard lookup (sample 3#u32) good header c == some none
#guard lookup (sample 99#u32) good header b == some none
#guard lookup (sample 3#u32) (table 2#u8 3#u8 7#u8) header b == none
#guard lookup { sample 3#u32 with symbols := Slice.from [] (by scalar_tac) } good header a == none
#guard lookup (sample 1#u32) repeated header a == none
#guard (stored repeated header 3).isSome
#guard (cache (sample 1#u32) repeated header).isNone
#guard (cache { sample 1#u32 with retired := [a], added := none } repeated header).isNone
#guard (cache { sample 1#u32 with added := none } repeated header).isSome
#guard (prepare (sample 3#u32) (some (table 1#u8 2#u8 7#u8))).any (fun x => x.cache.isNone)
#guard (stored (table 2#u8 0#u8 7#u8) header 3).isNone
#guard (stored (table 2#u8 3#u8 7#u8) header 3).isNone
#guard (recover 7#u32 3#u32 2#u32).isNone
#guard (prepare (sample 3#u32) (some (table 0#u8 2#u8 7#u8))).isNone
#guard (prepare (sample 3#u32) none).isSome
#guard (shape a).isNone

end Relr.Extracted.Changes.Gnu
