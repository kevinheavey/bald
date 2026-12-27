import CacheAnswer

/-! Follow a successful lookup back through the index to a record of an earlier link.
The index and the loaded cache are foreign to the lookup translation. Keep their
provenance separate from the tests that the shipped lookup performs. -/
open Aeneas Aeneas.Std Result
namespace CacheAnswersLookup
open bald_input_cache_store
open bald_input_cache_format (Key CachedTables EntryView Loaded)

variable {σ : Type} [Foreign σ] [Calls σ] {R : Type}

/-- The parts of a record used here. The two catalogs translate the row types separately. -/
structure Record (R : Type) where
  key : R → Key
  data : R → Slice Std.U8
  tables : R → CachedTables

/-- The index was made from the unchanged entries of these records. An entry's
path and metadata come from the same record. Only its checked tables need agree.
No condition on the key, size or symbols of a *request* occurs here. -/
def FromRecords (view : Record R) (past : List R) (cache : bald_input_cache_state.CacheRead (σ := σ)) : Prop :=
  ∀ (l : Loaded (σ := σ)) (path : Slice Std.U8) (e : EntryView (σ := σ)),
    cache.loaded = ok (some l) →
    bald_input_cache_index.Index.get (core.convert.AsRefSlice Std.U8) l.index path = ok (some e) →
    ∃ r ∈ past, (view.key r).path = path ∧ (view.data r).val.length = e.size.val ∧
      (view.key r).mtime_ns = e.mtime_ns ∧ (view.key r).stamp = e.stamp ∧
      (e.tables_intact l.key_check = ok true → view.tables r = e.tables)

/-- No path uniqueness or agreement between hash values is needed. Even with
duplicate paths, use the particular entry that passed all the tests. -/
theorem source {view : Record R} {past : List R} {cache : bald_input_cache_state.CacheRead (σ := σ)}
    (index : FromRecords view past cache) {T F : Type} (fn : core.ops.function.Fn F T Std.U32) (f : F)
    (place : T → Std.U32) {key : Key} {size : Std.U64} {symbols : Slice T} {first : Std.Usize}
    {names probe : Std.U64} {tables : CachedTables} (call : ∀ s ∈ symbols.val, fn.call f s = ok (place s))
    (run : lookup fn cache key size symbols first (names,f) probe = ok (some tables)) :
    key.racy = false ∧ ∃ r ∈ past, view.tables r = tables ∧ (view.key r).path = key.path ∧
      (view.key r).mtime_ns = key.mtime_ns ∧ (view.key r).stamp = key.stamp ∧
      (view.data r).val.length = size.val := by
  obtain ⟨calm,l,path,e,loaded,bytes,found,rfl,⟨sz,time,stamp,_⟩,_,intact⟩ :=
    CacheAnswer.lookup_exact fn f place call run
  obtain ⟨r,mem,pathEq,len,time',stamp',rows⟩ := index l path e loaded found
  cases ParseRun.same bytes
  exact ⟨calm,r,mem,rows intact,pathEq,time'.trans time,stamp'.trans stamp,len.trans (congrArg UScalar.val sz)⟩

#print axioms source
end CacheAnswersLookup
