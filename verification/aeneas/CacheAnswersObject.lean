import CacheAnswers

/-! Keep the reader of the very lookup that supplied the record. This is
the step from a successful object parse to the history used by `answers`. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.CacheAnswers
open Relr.Elf.Objects (readInfoAs)
open bald_input_cache_format (Key)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The parser either skips the cache or gives a record that can extend the
history. Only a hit needs the link to the corresponding store and index.
The key, bytes, hash keys and record call all come from this run. -/
theorem object_step (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f key}
    (gnu : options.lld = false)
    (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (before : ScanHolds storage options a) (keyed : options.cache_key = some key)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ hs t lookup cache k, hs.data = d ∧ usable_cache_key options t = .ok k ∧
      lookup_cache (σ := σ) cache hs t k = .ok lookup ∧
      ((k = none ∧ lookup.tables = none) ∨
       ∃ keys r id, k = some key ∧ KeysOf storage keys ∧ r.key = key ∧ r.data = d ∧
         bald_input_cache_store.record (σ := σ) options.cache r = .ok id ∧
         ∀ {opened : Key → Slice Std.U8 → Prop} {past}, opened key d → History σ opened keys past →
           (lookup.tables ≠ none → Dispatch (σ := σ) past cache) → History σ opened keys (r :: past)) := by
  obtain ⟨hs,scan,t,ob,_,keys,lookup,o,record,ct,metas,g,_,cache,k,lens,id,is_,which,asked,stored⟩ :=
    object_stores layouts gnu run ok
  refine ⟨o.headers,t,lookup,cache,k,g.data,which,asked,?_⟩
  rcases usable_same which with rfl | e
  · unfold lookup_cache at asked
    cases same asked
    exact .inl ⟨rfl,rfl⟩
  rw [keyed] at e is_
  subst e
  obtain rfl : record = true := is_
  unfold record_tables at stored
  peel stored with cf e
  cases same e
  peel stored with i1 _1
  peel stored with i2 _2
  peel stored with i4 _4
  refine .inr ⟨keys,_,id,rfl,g.hashing,rfl,g.data,stored,?_⟩
  intro opened past read log dispatch
  refine .add log ?_ keyed rfl ?_ ⟨cache,_,which,asked,dispatch⟩ stored
  · show opened key o.headers.data
    rwa [g.data]
  · intro f' _
    refine ⟨storage,options,a,hs,scan,t,lookup,o,ct,?_,metas,?_,before,gnu_,rfl,rfl,rfl⟩
    · show ObjectOf o.headers.data hs scan t a
      rw [g.data]; exact ob
    · show GroupsOf storage o.headers.data scan t keys lookup a o true ct
      rw [g.data]; exact g

#print axioms object_step
end bald_input_parse.CacheAnswers
