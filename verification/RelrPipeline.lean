import RelrObjects
import RelrParsedRecords
import RelrParsedTags
import RelrRustDecodeRestart
import RelrObservations

/-!
A successful raw object audit supplies the initial mixed checkpoint.
The audit checks the field manifest. The predictor needs no checkpoint
from the caller. The input list may be in a different order from the
physical slots. Every subsequent history begins at that same checkpoint.
-/
namespace Relr.Pipeline

open Elf Mixed RustEdit Store

/-- Both table write orders are covered. The payload-first rebuild
also counts all relative rows when the optional counter is present. -/
structure Outcome (style : Style) (d : Dual.Layouts) (f : File) (es : List Dual.Edit)
    (p : Dual.Plan) (reports : List Dual.Report) (ws : List Write) : Prop where
  result : Dual.Result d p (queue f ws)
  length : reports.length = es.length
  bounded : FileHistory.InBounds d.left ws
  bytes : ∀ a, queue f ws a = (events a ws).getLast?.getD (f a)
  executes : ∀ schedule, ∃ trace,
    RustEdit.run style d schedule 0 f es = some ⟨queue f ws, reports, trace⟩ ∧
      ∀ a, events a trace = events a ws
  reopened : ∀ kind, RustTables.relativesMir
      (RustTables.raw d.region d.relr (queue f ws)) kind = some
        (if readable none (Decisions.entries 8 p.relr) then
          RustTables.records kind p.relr.words (History.canonical p.relr.sites) else [])

variable {d : Dual.Layouts} {p : Dual.Plan} {f : File}

theorem reopened (static : Dual.Static d) (ready : Dual.Ready d p f) (size : d.relr.size < 2^64)
    (kind : Nat) :
    RustTables.relativesMir (RustTables.raw d.region d.relr f) kind = some
      (if readable none (Decisions.entries 8 p.relr) then
        RustTables.records kind p.relr.words (History.canonical p.relr.sites) else []) := by
  have read := Directory.parse_exact (s := Dual.disk f) (m := d.relr) ready.tags.left rfl ready.left
  change Directory.parse d.region d.relr.segments d.relr.size d.relr.fields f =
    some (MappedHistory.layout d.relr, FileHistory.reopen 8 false d.left (Dual.disk f)) at read
  rw [ready.packed] at read
  exact (RustTables.checkpoint_records _ _ _ kind static.left size _ ready.valid.packed
    (RustEdit.checkpoint ready size).2.2.1 read).2

def Histories (d : Dual.Layouts) (p : Dual.Plan) (f : File) :=
  ∀ es : List Dual.Edit, (∀ e ∈ es, Dual.Allowed d e ∧ Feasible d e) →
    let v := Dual.forecast d p es
    Outcome .normalized d f es v.1 v.2 (Dual.history d p es) ∧
    ∀ idx, Dual.Rebuild.Counter d f idx p.rela →
      let ws := Dual.Rebuild.log d idx p es
      Outcome .rebuild d f es v.1 v.2 ws ∧
      Dual.Rebuild.Counter d (queue f ws) idx v.1.rela

theorem histories (static : Dual.Static d) (r : Dual.Ready d p f) (size : d.relr.size < 2^64) :
    Histories d p f := by
  intro es allowed
  obtain ⟨result, length, bounds, bytes, schedules⟩ := RustEdit.publication static r es allowed size
  refine ⟨⟨result, length, bounds, bytes, schedules, reopened static result.ready size⟩, ?_⟩
  intro idx count
  obtain ⟨_, out, cnt, fits⟩ := Dual.Rebuild.publication static r count es
    (fun e h => (allowed e h).1) (fun _ => FileHistory.defaultSchedule (2^21)) 0
  exact ⟨⟨out, length, fits, last_byte _ _, fun schedule =>
    RustEdit.rebuilt static r count es allowed size schedule 0, reopened static out.ready size⟩, cnt⟩

/-- Cross the restart boundary a second time with any next edit and
any pre-existing queue. This exercises the header, segment and tag
routines on the bytes actually produced by a history. -/
def Continuations (d : Dual.Layouts) (p : Dual.Plan) (b : ByteArray) :=
  ∀ (style : Style) (idx : Option Nat), Restart.countValid style idx d (Elf.bytes b) p →
    ∀ es : List Dual.Edit, (∀ e ∈ es, Dual.Allowed d e ∧ Feasible d e) →
    let log := Restart.log style idx d p es
    let v := Dual.forecast d p es
    Restart.DirectoryFrame style d.region (Elf.bytes b) (queue (Elf.bytes b) log) ∧
    (b.size + 16 < 2^64 → Restart.Keeps b log →
      ∃ final : ByteArray,
        (∀ choose, Restart.restart style d.relr.fields choose 0 b es = some (final, v.2)) ∧
        Dual.Result d v.1 (Elf.bytes final) ∧
        RustImage.ReaderAfter final d v.1.relr ∧
        ∀ a cap gone rs mapped prior,
          (RustImage.restore final.size (Elf.bytes final)).bind
            (fun image => fileTransaction image d.left a cap gone rs mapped prior) =
          transaction d.left a cap (Decisions.render 8 false v.1.relr).image.table gone rs mapped prior)

theorem continuations {b : ByteArray} {e : Parsed} {ts : Elf.Tags} (s : Metadata.Sound b e ts)
    (parse : Elf.parse b = .ok e) (wide : e.width = 8) (static : Dual.Static d)
    (r : Dual.Ready d p (Elf.bytes b)) (size : d.relr.size = b.size)
    (segments : d.relr.segments = e.segments) (region : d.region = Metadata.region e) :
    Continuations d p b := by
  intro style idx count es allowed
  refine ⟨Restart.directory static r count es (fun x h => (allowed x h).1), ?_⟩
  intro bound kept
  have src := Restart.source s wide size segments region
  have endFile := Restart.run src static r count es allowed kept 0
  obtain ⟨final, done, result, _, next⟩ :=
    RustImage.cold_outcome parse wide bound size segments region kept endFile
  obtain ⟨other, schedules, _, reader⟩ :=
    RustImage.restart_from_bytes parse wide bound size segments region kept endFile
  let choose := fun (_ : Nat) => FileHistory.defaultSchedule (2^21)
  have eq : final = other := congrArg Prod.fst (Option.some.inj ((done choose).symm.trans (schedules choose)))
  exact ⟨final, done, result, eq.symm ▸ reader, next⟩

/-- Sparse updates may select different donors after earlier updates.
Only the RELA row order, not the relocation result, may vary. -/
def Strategies (d : Dual.Layouts) (p : Dual.Plan) (f : File) :=
  ∀ idx, Dual.Rebuild.Counter d f idx p.rela →
    ∀ es : List Dual.Edit, (∀ e ∈ es, Dual.Allowed d e) →
    ∀ strategy schedule,
      let v := Dual.forecast d p es
      ∃ q g, Dual.Strategy.run d strategy schedule 0 f es = some (g, v.2) ∧
        ((∀ e ∈ es, Feasible d e) → Dual.Rust.run d strategy schedule 0 f es = some (g, v.2)) ∧
        Dual.Result d q g ∧ Dual.Rebuild.Counter d g idx q.rela ∧ Dual.Strategy.Related q v.1 ∧
        ∀ bias ops, ops.Perm q.actions → Dual.Loaded d g v.1 bias ops ∧
          ∀ anchor site, site ∈ d.relr.fields →
            sample d g anchor bias ops site = expected v.1 anchor site

theorem strategies (static : Dual.Static d) (r : Dual.Ready d p f) (size : d.relr.size < 2^64) : Strategies d p f := by
  intro idx count es allowed strategy schedule
  obtain ⟨q, g, same, result, finalCount, rel, loaded⟩ :=
    Dual.Strategy.publication static r count es allowed strategy schedule
  refine ⟨q, g, same, ?_, result, finalCount, rel, ?_⟩
  intro feasible
  rw [Dual.Rust.run_exact static r count size es (fun e h => ⟨allowed e h, feasible e h⟩)]
  exact same
  intro bias ops perm
  have actual := (loaded bias ops perm).1
  exact ⟨actual, sample_exact static result.ready rel actual⟩

/-- The sole file premise is the result of the executable audit against
the input objects. The class and table predicates select the supported
ELF64 rewrite form. The object prediction can be evaluated before linking. -/
theorem from_objects {b : ByteArray} {inputs : List ByteArray} {fs : List Field}
    {anchor : Nat} {e : Parsed} {out : List Observation}
    (accepted : Objects.auditObjects b inputs fs true true anchor = .ok (e, out))
    (wide : e.width = 8) (mixed : e.other.isSome) :
    (∃ plan, Objects.plan (Objects.inputWidth inputs) inputs = .ok plan ∧
      out = plan.recipes.map (Objects.Recipe.sample (Objects.inputWidth inputs))) ∧
    (∀ bias ops, ops.Perm e.ops → observe b e anchor bias ops (fs.map Field.site) = out) ∧
    (∀ kind, RustTables.relativesMir (Metadata.rawReader b e) kind =
        some (Metadata.requested kind (physical fs))) ∧
    (b.size + 16 < 2^64 → ∀ kind, (RustImage.restore b.size (Elf.bytes b)).bind
        (fun img => RustTables.relativesMir img kind) = some (Metadata.requested kind (physical fs))) ∧
    ∃ d p, Dual.Static d ∧ Dual.Ready d p (Elf.bytes b) ∧
      d.relr.segments = e.segments ∧ d.relr.fields = (physical fs).map Field.site ∧
      d.region = Metadata.region e ∧ p.actions = e.ops ∧ Histories d p (Elf.bytes b) ∧
      Restart.Restarts d p b ∧ Continuations d p b ∧ Strategies d p (Elf.bytes b) := by
  have linked := (Objects.object_sound accepted).1
  refine ⟨Objects.object_prediction accepted, fun bias ops perm =>
    ((source_sound linked).2 bias ops perm).2.2, ?_⟩
  unfold auditSource at linked
  cases h : audit b (physical fs) true true anchor with
  | error reason => rw [h] at linked; cases linked
  | ok pair =>
    obtain ⟨image, _⟩ := pair
    rw [h] at linked
    cases linked
    obtain ⟨_, valid⟩ := Metadata.parse_sound (audit_sound h).1
    obtain ⟨d, p, static, r, size, segments, fields, region, ops⟩ := Metadata.dual_exact h wide mixed
    exact ⟨Metadata.signed_records h wide, RustImage.restored_records h wide,
      d, p, static, r, segments, fields, region, ops,
      histories static r (by rw [size]; exact valid.small),
      Restart.history valid wide static r size segments region,
      continuations valid (audit_sound h).1 wide static r size segments region,
      strategies static r (by rw [size]; exact valid.small)⟩

end Relr.Pipeline
