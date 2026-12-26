import CacheAnswersHistory

/-! Preserve the key and reader of the parser call until the hit has been
accounted for. The older Asked interface forgets both, so its universal
CacheHolds contract needs a separate coverage premise. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.CacheAnswers.Chronological
open Relr.Elf.Objects (readInfoAs)
open bald_input_cache_format (Key)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Each successful answer quantified by Asked must occur in a real
request for this object's bytes and options. Different answers may come
from different calls. An individual execution of object_file cannot
establish this coverage for arbitrary readers and keys. -/
theorem cache_holds {policy opened keys past storage options key}
    {a : bald_input_types.ObjectFile (σ := σ)}
    (ids : Ids σ) (sound : Sound policy) (log : Trace σ opened keys policy past)
    (hashing : KeysOf storage keys) (keyed : options.cache_key = some key)
    (cover : ∀ {hs t r c}, hs.data = a.data → Asked options hs t r → r.tables = some c →
      ∃ header symbols actual, header.data = a.data ∧ Request past options header symbols actual ∧
        actual.tables = some c ∧ Observed policy past key a.data actual.tables) :
    CacheHolds storage options a := by
  intro hs t r c keys' hashing' bytes asked there
  obtain ⟨owner,h,own,ctx,eq⟩ := hashing
  obtain ⟨owner',h',own',ctx',eq'⟩ := hashing'
  cases same (own.symm.trans own')
  cases same (ctx.symm.trans ctx')
  cases same (eq.symm.trans eq')
  obtain ⟨header,symbols,actual,data,request,hit,files⟩ := cover bytes asked there
  rw [← data] at files ⊢
  exact fit ids sound log keyed request hit files

/-- Strengthen CacheAnswers.object_step at its object_stores witness.
History alone erases which lookup supplied Gave. Keep it here so the
observation, dispatch, record call and next history all use that lookup. -/
theorem object_step (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f key}
    (gnu : options.lld = false)
    (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (before : ScanHolds storage options a) (keyed : options.cache_key = some key)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ hs t lookup cache k, hs.data = d ∧ a.data = d ∧ usable_cache_key options t = .ok k ∧
      lookup_cache (σ := σ) cache hs t k = .ok lookup ∧
      ((k = none ∧ lookup.tables = none) ∨
       ∃ keys r id, k = some key ∧ KeysOf storage keys ∧ r.key = key ∧ r.data = d ∧
         bald_input_cache_store.record (σ := σ) options.cache r = .ok id ∧
         ∀ {opened : Key → Slice Std.U8 → Prop} {past policy},
           opened key d → Trace σ opened keys policy past →
           (lookup.tables ≠ none → Dispatch (σ := σ) past cache) →
           Request past options hs t lookup ∧
           (Observed policy past key d lookup.tables → Trace σ opened keys policy (r :: past))) := by
  obtain ⟨hs,scan,t,ob,_,keys,lookup,o,record,ct,metas,g,_,cache,k,lens,id,is_,which,asked,stored⟩ :=
    object_stores layouts gnu run ok
  refine ⟨o.headers,t,lookup,cache,k,g.data,ob.data,which,asked,?_⟩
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
  intro opened past policy read log dispatch
  have request : Request past options o.headers t lookup := ⟨cache,_,which,asked,dispatch⟩
  refine ⟨request,fun files => .add log ?_ keyed rfl ?_ request stored ?_⟩
  · show opened key o.headers.data
    rwa [g.data]
  · intro f' _
    refine ⟨storage,options,a,hs,scan,t,lookup,o,ct,?_,metas,?_,before,gnu_,rfl,rfl,rfl⟩
    · show ObjectOf o.headers.data hs scan t a
      rw [g.data]; exact ob
    · show GroupsOf storage o.headers.data scan t keys lookup a o true ct
      rw [g.data]; exact g
  · show Observed policy past key o.headers.data lookup.tables
    rwa [g.data]

#print axioms cache_holds
#print axioms object_step
end bald_input_parse.CacheAnswers.Chronological
