import DriverReadRanksRows
import DriverEagerOriginDirect
import DriverReadJoinGNU

/-! crates/bald-input-expansion-units/src/lib.rs:202–219 passes (0,rank)
through eager_unit to eager_unit_at:145–158. Its Some arm writes both
fields on the object it just received. Use the MIR projection for that
caller and the functional translations for the setters and parser. -/
open Aeneas Aeneas.Std Result LinkBytes ParseReturns bald_input_parse
namespace LinkReference.Equivalence.DriverReadRanks
open DriverReadJoin DriverEagerOrigin
open DriverProductionCarry (materialize Views)
open DriverProductionRoot.Bald (stamp)
open bald_input_cache_state (CacheRecorder)

structure Context (σ τ : Type) [Foreign σ] [bald_output_apply_types.Foreign τ] where
  par : bald_par.Par
  storage : bald_input_storage.LinkStorage (σ := σ)
  views : Views σ τ

variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ] (c : Context σ τ)

/-- Read the scan vector before placement replaces its entries. The
out-of-bounds default is unreachable for every returned occurrence. -/
def reader (rs : List Std.U32) : Reader σ τ :=
  ⟨c.par,c.storage,none,c.views,fun n o => { o with rank := rs[n]?.getD 0#u32 }⟩

variable [Calls σ]

/-- The same payload runs through the parser, the eager caller and the
stage. Check both sides of the origin update against the same row list. -/
def Written (rank : Std.U32) (path : String) (b : ByteArray) (u : BaldStage.Parsed τ) : Prop :=
  ∃ (short : path.toByteArray.size ≤ Std.U32.max) (d : Slice Std.U8), ∃ a native mid tag,
    let nm := toStr path short
    let out := (a,words tag)
    let after := updated out
    bytes d.val = b ∧
    bald_input_scan.is_bitcode d = ok false ∧
    CacheRecorder.is_enabled (σ := σ) none = ok false ∧
    c.storage.lld_input_validation = ok false ∧
    object_file c.par c.storage nm d (options (reader c [])) = ok (.Ok (some a)) ∧
    a.cache_record = none ∧ a.data = d ∧
    bald_input_storage.native_names.LinkStorage.has_native_name c.storage nm = ok native ∧
    (fromParser a).with_archive_name_len 0#u32 = ok mid ∧ mid.with_rank rank = ok tag ∧
    ParseOrigin.eager (some a) native 0 rank.bv = some out ∧
    (∀ (cacheable racy : Bool) (mtime : Std.U64) (timeStamp : Std.U32),
      ParseOrigin.expandObject (parsed c.par c.storage nm d false) native rank.bv
        ⟨racy,nm,mtime,timeStamp⟩ cacheable false false = some out) ∧
    after = { a with origin := ⟨a.origin.archive_name_len,rank,a.origin.extraction_order⟩ } ∧
    u = DriverEagerOrigin.delivered out (materialize c.views a) ∧
    u = DriverDirectOrigins.project a rank (materialize c.views a) ∧
    u = materialize c.views after ∧ u.file.name = nm ∧
    u.file.origin = ⟨if native then 2147483648#u32 else 0#u32,rank,0#u32⟩ ∧
    u.file.origin.load_order = ok 0#u32 ∧
    Carried after u.file ∧ Beside after u.rows ∧ Lookup a u ∧ Lookup after u

theorem written {rs : List Std.U32} {n : Nat} {path b f u rank} (laws : Contracts (reader c []))
    (good : Eligible path b f) (slot : rs[n]? = some rank)
    (got : Delivered (reader c rs) n path b f u) :
    Written c rank path b u := by
  obtain ⟨_,short,d,a,eq,bit,run,cache,data,stage,_,_,before⟩ := got
  have validation : c.storage.lld_input_validation = ok false := by
    rw [DriverProductionParse.validation]; exact congrArg Result.ok laws.gnu
  obtain ⟨native,mid,tag,query,_,archive,ranked,returned,_,supplied,_⟩ :=
    eager run 0#u32 rank (by decide)
  obtain ⟨spelling,_,other,found,init⟩ := DriverDirectOrigins.object_origin run
  rw [query] at found
  cases ParseRun.same found
  have written : updated (a,words tag) =
      { a with origin := ⟨a.origin.archive_name_len,rank,a.origin.extraction_order⟩ } := by
    rw [supplied,init]
    cases native <;> rfl
  have same : u = DriverDirectOrigins.project a rank (materialize c.views a) := by
    rw [stage]
    dsimp only [reader,stamp]
    rw [slot]
    rfl
  have read := good.2.1
  rw [← eq] at read
  obtain ⟨lookup,beside⟩ := afterWrite laws.layouts rfl validation run read
    (show Lookup a u from before) (updated (a,words tag)).origin
  have carried : Carried (updated (a,words tag)) u.file := by
    rw [same,written]
    exact DriverProductionCarry.carried c.views _
  refine ⟨short,d,a,native,mid,tag,eq,bit,disabled,validation,run,cache,data,query,
    archive,ranked,returned,?_,written,?_,same,?_,?_,?_,?_,carried,beside,before,lookup⟩
  · intro cacheable racy mtime timeStamp
    change object_file c.par c.storage (toStr path short) d
      { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none } =
      ok (.Ok (some a)) at run
    simp only [ParseOrigin.expandObject,Bool.and_false,Bool.false_eq_true,ite_false,parsed,run,
      Result.match.ok,ParseOrigin.direct]
    exact returned
  · rw [same,DriverEagerOrigin.delivered,written]; rfl
  · rw [same,written]; rfl
  · rw [same]; exact spelling
  · rw [same]; dsimp only [DriverDirectOrigins.project]; rw [init]; rfl
  · obtain ⟨_,_,_,_,_,_,load,_⟩ := DriverDirectOrigins.projected laws.layouts path short rank rfl run
      (DriverProductionCarry.carried c.views a) read
    rw [same]; exact load

#print axioms written
end LinkReference.Equivalence.DriverReadRanks
