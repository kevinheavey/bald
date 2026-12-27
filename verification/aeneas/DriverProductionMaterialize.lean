import DriverProductionMaterializeZip
import ParseReads

/-! Direct expansion calls parse_object_or_lto before materialization.
The catalog translates is_bitcode, lld_input_validation and object_file.
The wrapper here exposes their results before arena boxing and diagnostic
context. pack is the caller's representation of a successful occurrence,
including any origin update. No claim about that update is needed. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace DriverProductionMaterialize

variable {σ : Type} [Foreign σ] [Calls σ]
variable {τ : Type} [bald_output_apply_types.Foreign τ]

abbrev File (σ : Type) [Foreign σ] := bald_input_types.ObjectFile (σ := σ)

/-- Use the caller's cache recorder and key. Expansion probes for LTO
and supplies no prehashed table. None inside Ok means the LTO path. -/
def probe (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ))
    (options : ParseOptions (σ := σ)) (nm : Str) (data : Slice Std.U8) :
    Result (core.result.Result (Option (File σ)) anyhow.Error) := do
  let bit ← bald_input_scan.is_bitcode data
  if bit then ok (.Ok none) else do
    let lld ← bald_input_storage.LinkStorage.lld_input_validation storage
    object_file par storage nm data { options with lld, lto := .Probe, prehashed_globals := none }

/-- The direct branch is available only on a successful ordinary object.
A declined probe remains distinct from a Rust error in probe itself. -/
def direct? {α : Type} (r : Result (core.result.Result (Option (File σ)) anyhow.Error))
    (pack : File σ → α) : Option α :=
  match r.match with
  | .ok (.Ok (some a)) => some (pack a)
  | _ => none

omit [Calls σ] in
theorem direct_iff {α : Type} {r : Result (core.result.Result (Option (File σ)) anyhow.Error)}
    {pack : File σ → α} {x} :
    direct? r pack = some x ↔ ∃ a, r = ok (.Ok (some a)) ∧ pack a = x := by
  constructor
  · intro h
    cases r with
    | ret value =>
      cases value with
      | Err => simp [direct?] at h
      | Ok o =>
        cases o with
        | none => simp [direct?] at h
        | some a => exact ⟨a,rfl,by simpa [direct?] using h⟩
    | vis => simp [direct?] at h
    | div => simp [direct?] at h
  · rintro ⟨a,rfl,rfl⟩
    simp [direct?]

variable (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ))

/-- Before the direct-only projection the entire callee result survives,
including Ok none, Err and Aeneas effects. -/
theorem probe_result (options : ParseOptions (σ := σ)) (nm : Str) (data : Slice Std.U8)
    (bit : bald_input_scan.is_bitcode data = ok false) {lld}
    (mode : bald_input_storage.LinkStorage.lld_input_validation storage = ok lld) :
    probe par storage options nm data =
      object_file par storage nm data { options with lld, lto := .Probe, prehashed_globals := none } := by
  simp [probe,bit,mode]

theorem probe_some (options : ParseOptions (σ := σ)) (nm : Str) (data : Slice Std.U8) (a : File σ) :
    probe par storage options nm data = ok (.Ok (some a)) ↔
      bald_input_scan.is_bitcode data = ok false ∧
      ∃ lld, bald_input_storage.LinkStorage.lld_input_validation storage = ok lld ∧
        object_file par storage nm data { options with lld, lto := .Probe, prehashed_globals := none } =
          ok (.Ok (some a)) := by
  cases bit : bald_input_scan.is_bitcode data with
  | ret b =>
    cases b with
    | true => simp [probe,bit]
    | false =>
      cases mode : bald_input_storage.LinkStorage.lld_input_validation storage <;>
        simp [probe,bit,mode]
  | vis => simp [probe,bit]
  | div => simp [probe,bit]

variable {ι α : Type} (options : ι → ParseOptions (σ := σ)) (nm : ι → Str)
  (data : ι → Slice Std.U8) (pack : ι → File σ → α)

def expandOne (x : ι) :=
  direct? (probe par storage (options x) (nm x) (data x)) (pack x)

/-- A failed object_file call at any position prevents direct expansion,
independently of any later mask. -/
theorem parser_error {xs : List ι} {x : ι} (mem : x ∈ xs)
    (bit : bald_input_scan.is_bitcode (data x) = ok false) {lld}
    (mode : bald_input_storage.LinkStorage.lld_input_validation storage = ok lld) {e}
    (err : object_file par storage (nm x) (data x)
      { options x with lld, lto := .Probe, prehashed_globals := none } = ok (.Err e)) :
    xs.mapM (expandOne par storage options nm data pack) = none := by
  apply failed mem
  rw [expandOne,probe_result par storage _ _ _ bit mode,err]
  simp [direct?]

/-- An entry of the output has the tables of its own input occurrence.
Carried connects the two translations of ObjectFile. It only concerns the
fields read by object_file_reads and does not stipulate parser success. -/
theorem reads (layouts : Layouts σ)
    (gnu : bald_input_storage.LinkStorage.lld_input_validation storage = ok false)
    (view : α → BaldStage.Parsed τ)
    (carry : ∀ x a, Carried a (view (pack x a)).file)
    {xs : List ι} {vs : List α}
    (run : xs.mapM (expandOne par storage options nm data pack) = some vs)
    {live : List Bool} {i r} (hit : (i,r) ∈ kept vs live) :
    ∃ x, xs[i]? = some x ∧ ∀ f,
      Relr.Elf.Objects.readInfoAs 8 1 (LinkBytes.bytes (data x).val) = .ok f →
      BaldStage.ReadsTables (view r) (LinkBytes.bytes (data x).val) f := by
  obtain ⟨x,at_,one⟩ := (expanded_at run).2 i r (kept_iff.mp hit).1
  obtain ⟨a,pr,rfl⟩ := direct_iff.mp one
  obtain ⟨_,lld,mode,body⟩ := (probe_some par storage _ _ _ _).mp pr
  have eq : lld = false := ParseRun.same (mode.symm.trans gnu)
  subst lld
  exact ⟨x,at_,fun _ read => object_file_reads layouts rfl body (carry x a) read⟩

/-- The driver projection and the parsed tables refer to the same occurrences.
Choose object to be Raw.object and view to be the identity for Parsed τ.
The length obligation is on the incoming occurrence list, before expansion. -/
theorem eager {T : LinkRoutes.Types} (c : LinkRoutes.Calls T)
    (object : T.Raw → T.Object) (view : T.Object → BaldStage.Parsed τ)
    (wrap : ι → File σ → T.Raw) (layouts : Layouts σ)
    (gnu : bald_input_storage.LinkStorage.lld_input_validation storage = ok false)
    (carry : ∀ x a, Carried a (view (object (wrap x a))).file)
    {xs : List ι} (v : alloc.vec.Vec T.Raw) (live : Slice Bool)
    (run : xs.mapM (expandOne par storage options nm data wrap) = some v.val)
    (same : xs.length = live.val.length) :
    ∃ rows, IteratorStream.Reads (core.iter.traits.iterator.IteratorEnumerate (pairs T.Raw)).next
        ⟨⟨v,⟨live,0⟩⟩,0#usize⟩ rows ∧
      rows.length = xs.length ∧
      ∀ cap, ∃ out, rows.foldlM pushLive (alloc.vec.Vec.with_capacity _ cap) = ok out ∧
      let work := out.val.map number
      let indexed := kept (v.val.map object) live.val
      work = kept v.val live.val ∧
      indexed.unzip.1 = ((live.val.zipIdx 0).filter Prod.fst).map Prod.snd ∧
      indexed.unzip.2.length = live.val.count true ∧
      work.unzip.2.mapM (projecting c object).parse = some indexed.unzip.2 ∧
      ∀ i u, (i,u) ∈ indexed → live.val[i]? = some true ∧
        ∃ x, xs[i]? = some x ∧ ∀ f,
          Relr.Elf.Objects.readInfoAs 8 1 (LinkBytes.bytes (data x).val) = .ok f →
          BaldStage.ReadsTables (view u) (LinkBytes.bytes (data x).val) f := by
  have len := (expanded_at run).1
  obtain ⟨rows,steps,count,_,built⟩ :=
    materialize c object v live (len.symm.trans same)
  refine ⟨rows,steps,count.trans len.symm,?_⟩
  intro cap
  obtain ⟨out,push,workEq,order,size,project,_⟩ := built cap
  refine ⟨out,push,workEq,order,size,project,?_⟩
  intro i u hit
  have flag := (kept_iff.mp hit).2
  rw [kept_map] at hit
  obtain ⟨⟨j,r⟩,mem,eq⟩ := List.mem_map.mp hit
  cases eq
  exact ⟨flag, reads par storage options nm data wrap layouts gnu
    (view ∘ object) carry run mem⟩

#print axioms eager
#print axioms direct_iff
#print axioms probe_result
#print axioms probe_some
#print axioms parser_error
#print axioms reads

end DriverProductionMaterialize
