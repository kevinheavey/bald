import DriverEagerOriginBridge

/-! Fresh direct objects at the expand_object return. The MIR check follows
the same object through boxing, the Some arm, both setters and RawGroup::One.
This projection ends before placement or load-order assignment. -/
open Aeneas Aeneas.Std Result LinkBytes bald_input_parse
namespace DriverEagerOrigin
open bald_input_cache_state (CacheRecorder CacheRead)
open bald_input_cache_format (Key)
open bald_input_rank.bald_args_common (Input)
open Relr.Elf.Objects (readInfoAs)

variable {σ : Type} [bald_input_parse.Foreign σ] [Calls σ]
variable {τ : Type} [bald_output_apply_types.Foreign τ]

/-- The projection keeps the returned tag, with no extra rank argument. -/
def delivered (out : bald_input_types.ObjectFile (σ := σ) × ParseOrigin.Origin)
    (p : BaldStage.Parsed τ) : BaldStage.Parsed τ :=
  let a := updated out
  { p with file := { p.file with
      «name» := a.name
      origin := ⟨a.origin.archive_name_len,a.origin.rank,a.origin.extraction_order⟩ } }

omit [Calls σ] in
theorem disabled : CacheRecorder.is_enabled (σ := σ) none = ok false := by
  simp only [CacheRecorder.is_enabled,CacheRecorder.read,bind_ok,CacheRead.is_enabled]
  rfl

/-- Observe only the regular return from the translated parser. Both
an error and a plugin input have no object in this projection. -/
def parsed (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ))
    (nm : Str) (d : Slice Std.U8) (lld : Bool) (key : Option Key) : Option (bald_input_types.ObjectFile (σ := σ)) :=
  match (object_file par storage nm d
    { lld := lld, cache := none, lto := .Probe, cache_key := key, prehashed_globals := none }).match with
  | .ok (.Ok obj) => obj
  | _ => none

/-- The direct occurrence uses the parser run at the same index and the
actual scan rank. Even a cacheable path gets no key with an empty recorder.
The projected return agrees with DriverDirectOrigins.project, whose rank
parameter previously had to be supplied separately. -/
theorem occurrence {ρ : Type} [bald_input_rank.Foreign ρ]
    (layouts : Layouts σ) {par storage}
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (xs : Slice (Input (σ := ρ))) (base : Std.U32)
    (room : base.val + 1024 * xs.length ≤ Std.U32.max)
    (groups : ∀ x ∈ xs.val, x.group = 0#u32)
    (path : Input (σ := ρ) → Str) (disk : Str → Slice Std.U8)
    (files : ∀ x ∈ xs.val, x.kind = .File (.Borrowed (path x)))
    {objects : List (bald_input_types.ObjectFile (σ := σ))}
    (runs : xs.val.mapM (fun x => object_file par storage (path x) (disk (path x))
      { lld := false, cache := none, lto := .Probe, cache_key := none, prehashed_globals := none }) =
      ok (objects.map fun u => .Ok (some u)))
    (i : Nat) (hi : i < xs.val.length) (s : String) (fits : s.toByteArray.size ≤ Std.U32.max)
    (here : path xs.val[i] = toStr s fits)
    (regular : bald_input_scan.is_bitcode (disk (toStr s fits)) = ok false)
    {f} (read : readInfoAs 8 1 (bytes (disk (toStr s fits)).val) = .ok f)
    (cacheable racy : Bool) (mtime : Std.U64) (stamp : Std.U32) :
    let nm := toStr s fits
    ∃ rs a rank native mid tag enabled bitcode lld,
      bald_input_rank.scan_ranks xs base = ok rs ∧ objects.length = xs.val.length ∧
      objects[i]? = some a ∧ rs.val[i]? = some rank ∧
      bald_input_storage.native_names.LinkStorage.has_native_name storage nm = ok native ∧
      (fromParser a).with_archive_name_len 0#u32 = ok mid ∧ mid.with_rank rank = ok tag ∧
      CacheRecorder.is_enabled (σ := σ) none = ok enabled ∧
      bald_input_scan.is_bitcode (disk nm) = ok bitcode ∧
      bald_input_storage.LinkStorage.lld_input_validation storage = ok lld ∧
      ParseOrigin.expandObject (parsed par storage nm (disk nm) lld) native rank.bv
        ⟨racy,nm,mtime,stamp⟩ cacheable enabled bitcode = some (a,words tag) ∧
      a.name = nm ∧ rank.val = base.val + 1024 * (i + 1) ∧
      words tag = ParseOrigin.supplied native 0 rank.bv ∧
      updated (a,words tag) = { a with origin := ⟨a.origin.archive_name_len,rank,a.origin.extraction_order⟩ } ∧
      ∀ p : BaldStage.Parsed τ, Carried a p.file →
        let u := delivered (a,words tag) p
        u = DriverDirectOrigins.project a rank p ∧
        u.file.name = nm ∧ BaldStage.bytesOf u.file.data = bytes (disk nm).val ∧
        BaldStage.ReadsTables u (bytes (disk nm).val) f ∧
        u.file.origin.rank.val = base.val + 1024 * (i + 1) ∧
        u.file.origin = ⟨if native then 2147483648#u32 else 0#u32,rank,0#u32⟩ := by
  obtain ⟨rs,scan,_,size,each⟩ := DriverDirectOrigins.direct disk xs base room groups path files runs
  obtain ⟨a,rank,_,obj,pos,nm,_,run,_,_,value,_⟩ := each i hi
  rw [nm,here] at run
  obtain ⟨native,mid,tag,query,_,archive,ranked,returned,_,supplied,_⟩ := eager run 0#u32 rank (by decide)
  obtain ⟨_,_,b,found,init⟩ := DriverDirectOrigins.object_origin run
  rw [query] at found
  cases ParseRun.same found
  have written : updated (a,words tag) =
      { a with origin := ⟨a.origin.archive_name_len,rank,a.origin.extraction_order⟩ } := by
    rw [supplied,init]
    cases native <;> rfl
  refine ⟨rs,a,rank,native,mid,tag,false,false,false,scan,size,obj,pos,query,archive,ranked,
    disabled,regular,gnu,?_,nm.trans here,value,supplied,written,?_⟩
  · simp only [ParseOrigin.expandObject,Bool.and_false,Bool.false_eq_true,ite_false,parsed,run,
      Result.match.ok,ParseOrigin.direct]
    exact returned
  · intro p tables
    obtain ⟨spelling,data,reads,b,lookup,origin,_⟩ :=
      DriverDirectOrigins.projected layouts s fits rank rfl run tables read
    rw [query] at lookup
    cases ParseRun.same lookup
    have same : delivered (a,words tag) p = DriverDirectOrigins.project a rank p := by
      unfold delivered
      rw [written]
      rfl
    dsimp only
    rw [same]
    exact ⟨rfl,spelling,data,reads,value,origin⟩

#print axioms disabled
#print axioms occurrence

end DriverEagerOrigin
