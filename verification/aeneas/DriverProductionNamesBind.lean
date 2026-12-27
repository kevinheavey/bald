import DriverProductionNamesRows
import NumberedNames

/-! Interpret the actual number_names table on an arbitrary selection
of global rows. The caller supplies the walk's row indices, which may
repeat. A missing file or row supplies no identity. -/
open Aeneas Aeneas.Std Result
open BaldStage (Parsed)
open bald_resolve_names (Name Spot Counted Listed Finds spots)
open Relr.Elf.Objects (FileInfo)
namespace DriverProductionNames

/-- Confirm and the length cast used by the parser. -/
def query (keys : Keys) (r : ReadAt) : Name :=
  match (bald_input_name.c_str_hash2 keys r.1 r.2).match with
  | .ok (s,_,c) => (c,UScalar.cast .U32 s.len)
  | _ => (0#u64,0#u32)

theorem query_value {keys : Keys} {r : ReadAt} (small : (spelling r).length < 2^32) :
    ((query keys r).1.val,(query keys r).2.val) = (inspect keys r).1 := by
  obtain ⟨s,h,c,run,_⟩ := bald_input_parse.lookup_ok keys r.1 r.2
  have len := ((bald_input_parse.names_hold keys).hashed _ _ _ _ _ run).1
  rw [bald_input_parse.same_lookup] at run
  simp only [query,inspect,run,Result.match.ok,UScalar.cast_val_eq]
  exact Prod.ext rfl (Nat.mod_eq_of_lt (len.trans_lt small))

variable {τ : Type} [bald_output_apply_types.Foreign τ]

def identityAt (us : List (Parsed τ)) (index : Spot → Nat) (p : Spot) : Option Name := do
  let u ← us[p.1]?
  let m ← u.file.gsym_meta.val[index p]?
  return (m.c,m.len)

def nameAt (us : List (Parsed τ)) (infos : Nat → FileInfo) (index : Spot → Nat) (p : Spot) :
    Option (List Nat) := do
  let u ← us[p.1]?
  let s ← (globals u (infos p.1))[index p]?
  return s.name

variable {keys : Keys} {us : List (Parsed τ)} {extra : List ReadAt} {r : ReadAt}
  {infos : Nat → FileInfo} {index : Spot → Nat}

theorem at_spot (pass : check keys us extra = true) (asked : r ∈ us.flatMap reads ++ extra)
    (small : (spelling r).length < 2^32)
    (rows : ∀ (i : Nat) u, us[i]? = some u → Rows keys u (infos i)) (p : Spot) :
    identityAt us index p = some (query keys r) ↔ nameAt us infos index p = some (spelling r) := by
  cases file : us[p.1]? with
  | none => simp [identityAt,nameAt,file]
  | some u =>
    have aligned := rows _ _ file
    cases get : u.file.gsym_meta.val[index p]? with
    | none =>
      have past := List.getElem?_eq_none_iff.mp get
      rw [aligned.length] at past
      simp [identityAt,nameAt,file,get,List.getElem?_eq_none past]
    | some m =>
      obtain ⟨s,there,named,eq⟩ := aligned.row _ _ get
      have agrees := matches_iff pass asked (List.mem_of_getElem? file) named
      rw [← eq,← query_value small] at agrees
      simpa [identityAt,nameAt,file,get,there,Prod.ext_iff,UScalar.eq_equiv] using agrees

structure Answer (us : List (Parsed τ)) (infos : Nat → FileInfo) (index : Spot → Nat)
    (ps : List Spot) (table : Name → Option Nat) (got : Spot → Option Nat) (keys : Keys) (r : ReadAt) : Prop where
  positions : ps.filter (fun p => decide (identityAt us index p = some (query keys r))) =
    ps.filter (fun p => decide (nameAt us infos index p = some (spelling r)))
  assigned : ∀ p ∈ ps, nameAt us infos index p = some (spelling r) →
    ∃ k, table (query keys r) = some k ∧ got p = some k
  hit : ∀ k, table (query keys r) = some k ↔
    ∃ p ∈ ps, nameAt us infos index p = some (spelling r) ∧ got p = some k
  miss : table (query keys r) = none ↔ ∀ p ∈ ps, nameAt us infos index p ≠ some (spelling r)

/-- Transport the table observation to *all* matching places, retaining
the order and multiplicity of the walk. -/
theorem counted_lookup {first next ps table got names}
    (count : Counted (identityAt us index) first next ps table got names)
    (pass : check keys us extra = true) (asked : r ∈ us.flatMap reads ++ extra) (small : (spelling r).length < 2^32)
    (rows : ∀ (i : Nat) u, us[i]? = some u → Rows keys u (infos i)) :
    Answer us infos index ps table got keys r := by
  have agrees := at_spot (index := index) pass asked small rows
  have assigned := fun p (mem : p ∈ ps) called => count.every p mem _ ((agrees p).mpr called)
  have hit : ∀ k, table (query keys r) = some k ↔
      ∃ p ∈ ps, nameAt us infos index p = some (spelling r) ∧ got p = some k := by
    intro k
    constructor
    · intro found
      obtain ⟨i,here,_⟩ := (count.numbers _ _).mp found
      obtain ⟨p,mem,get⟩ := count.seen _ (List.mem_of_getElem? here)
      obtain ⟨j,t,g⟩ := count.every p mem _ get
      rw [found] at t
      cases t
      exact ⟨p,mem,(agrees p).mp get,g⟩
    · rintro ⟨p,mem,called,g⟩
      obtain ⟨j,t,got_⟩ := assigned p mem called
      rw [g] at got_
      cases got_
      exact t
  refine ⟨List.filter_congr (fun p _ => by simp only [agrees p]),assigned,hit,⟨?_,?_⟩⟩
  · intro miss p mem called
    obtain ⟨j,t,_⟩ := assigned p mem called
    rw [miss] at t
    cases t
  · intro absent
    cases h : table (query keys r) with
    | none => rfl
    | some k =>
      obtain ⟨p,mem,called,_⟩ := (hit k).mp h
      exact (absent p mem called).elim

open bald_input_parse
open LinkBytes (bytes)
open Relr.Elf.Objects (readInfoAs)

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The parser side of the interface, with one storage for the link.
For ordinary uncached inputs use CacheHolds.keyless and ScanHolds.unscanned. -/
def ParsedBy (storage : bald_input_storage.LinkStorage (σ := σ)) (u : Parsed τ) (f : FileInfo) : Prop :=
  ∃ par, ∃ (options : ParseOptions (σ := σ)) (nm : Str) (d : Slice Std.U8), ∃ a,
    options.lld = false ∧ CacheHolds storage options a ∧ ScanHolds storage options a ∧
    d.val.length < 2^32 ∧ object_file (σ := σ) par storage nm d options = ok (.Ok (some a)) ∧
    Carried a u.file ∧ u.file.gsym_meta.val = a.gsym_meta.val.map nameRow ∧
    readInfoAs 8 1 (bytes d.val) = .ok f

/-- No spelling law on identity, the numbering table or the assigned
numbers. Listed relates the foreign walk to the selected metadata rows.
Finds specifies find_or_add purely on machine keys. -/
theorem numbered_lookup {storage} (layouts : Layouts σ) (hash : KeysOf (σ := σ) storage keys)
    (parsed : ∀ (i : Nat) u, us[i]? = some u → ParsedBy storage u (infos i))
    {S N : Type} {sym : bald_resolve_names.number.Symbols S} {num : bald_resolve_names.number.Numbers N}
    {span : Nat → Nat × Nat} {got : S → Spot → Option Nat} {inside : S → Nat → Prop}
    {table : N → Name → Option Nat} {files : Std.Usize} {keyed added : Std.U32} {s s' : S} {t t' : N}
    (listed : Listed sym span (identityAt us index) got inside) (finds : Finds num table)
    (few : ∀ names : List Name, names.Nodup →
      (∀ x ∈ names, ∃ p ∈ spots span files.val, identityAt us index p = some x) →
        keyed.val + names.length < 2^32)
    (empty : ∀ x, table t x = none)
    (ran : bald_resolve_names.number.number_names sym num s t files keyed = ok (added,s',t'))
    (pass : check keys us extra = true) (asked : r ∈ us.flatMap reads ++ extra) (small : (spelling r).length < 2^32) :
    Answer us infos index (spots span files.val) (table t') (got s') keys r := by
  obtain ⟨_,count⟩ := bald_resolve_names.numbered listed finds few empty ran
  refine counted_lookup count pass asked small fun i u file => ?_
  obtain ⟨par,options,nm,d,a,gnu,cache,before,size,run,same_,carried,read⟩ := parsed i u file
  exact parsed_rows layouts hash gnu cache before size run same_ carried read

#print axioms numbered_lookup
#print axioms query_value
#print axioms at_spot
#print axioms counted_lookup
end DriverProductionNames
