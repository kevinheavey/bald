import CacheJoin
import CacheAnswersLookup

/-! Unchanged objects across links. `Asked` forgets the key when options have
one, so it cannot identify the file of a hit. Use the usable key and the very
same lookup from `Handed`, which `object_stores` supplies.

This module needs both translations (input-parse in the ELF catalog and
input-cache-store in the relink catalog). `Dispatch` connects the parser's
foreign call to the latter. `FromRecords` accounts for persistence and indexing.
Neither boundary assumes that a lookup checked the file or returned its rows. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_input_parse.CacheAnswers
open bald_input_cache_format (Key CachedTables)
open _root_.bald_input_parse.bald_input_cache_store (ParsedFileRecord)
open bald_input_parse_tables (Headers SymbolTables)
open _root_.bald_input_parse.bald_input_name (NameHashKeys)

private def storeKey (k : Key) : _root_.bald_input_cache_store.bald_input_cache_format.Key :=
  ⟨k.racy,k.path,k.mtime_ns,k.stamp⟩

private def rows (s : Slice bald_input_facts.member.GsymMeta) :
    Slice _root_.bald_input_cache_store.bald_input_facts.member.GsymMeta :=
  .from (s.val.map fun m => ⟨m.len,m.flags,m.h,m.c⟩) (by simp)

section Store
variable {τ : Type} [_root_.bald_input_cache_store.Foreign τ]

/-- SectionNameLength is foreign in the store translation. Identify it with
the type translated in the parser, so the third table is preserved too. -/
def Lengths (τ : Type) [_root_.bald_input_cache_store.Foreign τ] : Prop :=
  bald_input_types.SectionNameLength = _root_.bald_input_cache_store.bald_input_types.SectionNameLength (σ := τ)

private def storeTables (lengths : Lengths τ) (c : CachedTables) :
    _root_.bald_input_cache_store.bald_input_cache_format.CachedTables (σ := τ) :=
  ⟨rows c.globals,rows c.comdat_signatures,cast (congrArg Slice lengths) c.section_name_lengths⟩

private theorem tables_inj (lengths : Lengths τ) : Function.Injective (storeTables lengths) := by
  have inj : Function.Injective rows := by
    intro a b eq
    have h := congrArg Slice.val eq
    simp only [rows,Slice.from_val] at h
    refine (Slice.eq_iff ..).mpr (List.map_injective_iff.mpr ?_ h)
    intro x y e
    cases x; cases y; simpa using e
  intro a b e
  cases a; cases b
  simpa [storeTables,inj.eq_iff] using e

def view (lengths : Lengths τ) : CacheAnswersLookup.Record (σ := τ) ParsedFileRecord :=
  ⟨fun r => storeKey r.key,fun r => r.data,fun r => storeTables lengths (tablesOf r)⟩
end Store

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The foreign parser lookup is implemented by the store lookup on the same
arguments. The store's implementation of foreign types need not be the parser's. -/
def Dispatch (past : List ParsedFileRecord) (cache : bald_input_cache_state.CacheRead (σ := σ)) : Prop :=
    ∃ (τ : Type) (_ : _root_.bald_input_cache_store.Foreign τ) (_ : _root_.bald_input_cache_store.Calls τ)
      (lengths : Lengths τ) (reader : _root_.bald_input_cache_store.bald_input_cache_state.CacheRead (σ := τ)),
    CacheAnswersLookup.FromRecords (view lengths) past reader ∧
    ∀ {F : Type} (fn : core.ops.function.Fn F bald_elf_abi.Sym Std.U32) k size symbols first names probe c,
      bald_input_cache_store.lookup (σ := σ) fn cache k size symbols first names probe = ok (some c) →
      _root_.bald_input_cache_store.lookup fn reader (storeKey k) size symbols first names probe = ok (some (storeTables lengths c))

/-- Keep the cache and key of the call together. In particular an earlier
link can read a different cache from the one read by this link. -/
def Request (past : List ParsedFileRecord) (options : ParseOptions (σ := σ)) (hs : Headers)
    (t : SymbolTables) (r : CacheLookup) : Prop :=
  ∃ cache key, usable_cache_key options t = ok key ∧ lookup_cache (σ := σ) cache hs t key = ok r ∧
    (r.tables ≠ none → Dispatch (σ := σ) past cache)

theorem request_of_handed {past} {options : ParseOptions (σ := σ)} {hs t r globals record ct}
    (hand : Handed options hs t r globals record ct)
    (dispatch : ∀ cache key, usable_cache_key options t = ok key → lookup_cache (σ := σ) cache hs t key = ok r →
      r.tables ≠ none → Dispatch (σ := σ) past cache) : Request past options hs t r := by
  obtain ⟨cache,key,_,_,_,usable,run,_⟩ := hand
  exact ⟨cache,key,usable,run,dispatch cache key usable run⟩

/-- Recover the precise record even before using any assumption about files. -/
theorem hit {past} {options : ParseOptions (σ := σ)} {hs t r c}
    (request : Request past options hs t r) (there : r.tables = some c) :
    ∃ key, options.cache_key = some key ∧ key.racy = false ∧
      ∃ old ∈ past, tablesOf old = c ∧ SameFile old.key key old.data hs.data := by
  obtain ⟨cache,key,usable,run,dispatch⟩ := request
  cases key with
  | none =>
    unfold lookup_cache at run
    cases same run
    cases there
  | some key =>
    have keyed := (usable_same usable).resolve_left (by simp)
    obtain ⟨τ,foreign,calls,lengths,reader,index,invoke⟩ := dispatch (by simp [there])
    unfold lookup_cache at run
    dsimp only at run
    peel run with symbols _cast
    peel run with symbolHash _hash
    peel run with nameHash _names
    peel run with rotated _rotate
    peel run with probe _probe
    peel run with size sizeEq
    peel run with len _len
    peel run with served found
    cases same run
    change served = some c at there
    rw [there] at found
    have call := invoke _ _ _ _ _ _ _ _ found
    obtain ⟨calm,old,mem,tables,path,time,stamp,sz⟩ :=
      CacheAnswersLookup.source index _ _ (fun s => s.st_name) (fun _ _ => rfl) call
    refine ⟨key,keyed.symm,calm,old,mem,tables_inj lengths tables,path,time,stamp,?_⟩
    cases same sizeEq
    have limit : Std.Usize.max ≤ Std.U64.max := by
      rcases Std.Usize.bounds_eq with h | h
      · rw [h]; scalar_tac
      · exact h.le
    have wide : (UScalar.cast .U64 hs.data.len).val = hs.data.len.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    rw [wide] at sz
    simpa [view] using sz

/-- A log, newest first, of records handed to the cache with these name hash
keys. Each hit is against an index of earlier records. A miss needs no predecessor. -/
inductive History (σ : Type) [Foreign σ] [Calls σ] (opened : Key → Slice Std.U8 → Prop)
    (keys : NameHashKeys) : List ParsedFileRecord → Prop
  | empty : History σ opened keys []
  | add {past options hs t lookup r id}
      (before : History σ opened keys past)
      (openedFile : opened r.key r.data)
      (key : options.cache_key = some r.key) (data : hs.data = r.data)
      (gave : Gave σ keys lookup.tables r)
      (request : Request (σ := σ) past options hs t lookup)
      (stored : bald_input_cache_store.record (σ := σ) options.cache r = ok id) : History σ opened keys (r :: past)

variable {opened : Key → Slice Std.U8 → Prop} {keys : NameHashKeys} {past : List ParsedFileRecord}

/-- A reused record can itself have come from any number of prior hits.
Use OneFile at each such step, never an implication from equality of hashes. -/
theorem provenance (files : OneFile opened) (log : History σ opened keys past) :
    ∀ r ∈ past, Entered σ keys r ∧ opened r.key r.data := by
  induction log with
  | empty => simp
  | @add past options hs t lookup r id _ read key data gave request _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · refine ⟨?_,read⟩
      cases h : lookup.tables with
      | none =>
        rw [h] at gave
        exact .link gave (fun _ => x) (by simp) (by simp)
      | some c =>
        obtain ⟨k,keyed,calm,old,member,tables,sameFile⟩ := hit request h
        rw [key] at keyed
        cases Option.some.inj keyed
        rw [data] at sameFile
        obtain ⟨entered,found⟩ := ih old member
        have bytes := files found read calm sameFile
        rw [h] at gave
        refine .link gave (fun _ => old) (fun _ _ => entered) ?_
        intro y eq
        cases Option.some.inj eq
        exact ⟨tables,by rw [bytes]; exact fun _ fit => fit⟩
    · exact ih x earlier

/-- The unchanged-file conclusion of CacheAnswers for the actual parser call.
OneFile is only needed for the history, not for matching the current key. -/
theorem answers (files : OneFile opened) (log : History σ opened keys past)
    {options : ParseOptions (σ := σ)} {hs t r c key}
    (keyed : options.cache_key = some key) (request : Request past options hs t r) (there : r.tables = some c) :
    key.racy = false ∧ ∃ old, Entered σ keys old ∧ tablesOf old = c ∧ SameNames σ keys old.data old.data ∧
      opened old.key old.data ∧ SameFile old.key key old.data hs.data := by
  obtain ⟨k,isKey,calm,old,member,tables,sameFile⟩ := hit request there
  cases Option.some.inj (isKey.symm.trans keyed)
  obtain ⟨entered,found⟩ := provenance files log old member
  exact ⟨calm,old,entered,tables,fun _ fit => fit,found,sameFile⟩

theorem fit (ids : Ids σ) (files : OneFile opened) (log : History σ opened keys past)
    {options : ParseOptions (σ := σ)} {hs t r c}
    (read : ∀ key, options.cache_key = some key → opened key hs.data)
    (request : Request past options hs t r) (there : r.tables = some c) : Fit σ keys hs.data c := by
  obtain ⟨key,keyed,calm,old,member,rfl,sameFile⟩ := hit request there
  obtain ⟨entered,found⟩ := provenance files log old member
  rw [← files found (read key keyed) calm sameFile]
  exact kept_fit ids entered

#print axioms request_of_handed
#print axioms hit
#print axioms provenance
#print axioms answers
#print axioms fit
end bald_input_parse.CacheAnswers
