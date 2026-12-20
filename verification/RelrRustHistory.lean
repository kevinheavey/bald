import RelrValidateEdit
import RelrDualWriter
import RelrRustDecodeTables

/-!
A cold execution using the three programs extracted from MIR. In
particular the RELA proposal consumes exactly the returned residual
records. Read the prospective packed bytes back out of the queue rather
than calling either encoder again.
-/
namespace Relr.RustEdit
open History Refinement FileHistory MappedHistory Store

def transaction (d : Layout) (a cap : Nat) (bs : List Nat) (gone : Nat → Bool)
    (rs : List Record) (mapped : Nat → Bool) (prior : List Write) : Option Mir.Result := do
  let old ← RustDecode.decodeMir bs
  match old with
  | none => some (refuse prior .unreadable)
  | some sites => routed d a cap sites gone rs mapped prior

def reported (d : Layout) (a : Nat) (prior : List Write) (rs : List Record)
    (v : State × Status) :=
  match v.2 with
  | .published _ => accept d a prior rs v.1.image.table
  | status => refuse prior status

/-- A valid checkpoint may fail to decode. In particular, the last
bitmap can advance the cursor past the machine address limit even when
every listed site fits. No promise of readability is required. -/
theorem transaction_exact {d : Layout} (safe : Safe 8 d) (tags : Tags d)
    (a cap : Nat) (p : Decisions.Plan) (valid : Decisions.Valid 8 p) (present : p.present)
    (covered : Covered d p) (length : (Decisions.render 8 false p).image.table.length < 2^64)
    (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (prior : List Write)
    (new : ∀ q ∈ targets rs, q < 2^64) (size : d.fields.length + rs.length < 2^61) :
    let i := Decisions.render 8 false p
    transaction d a cap i.image.table gone rs mapped prior =
      some (reported d a prior rs (rewrite (production 8) i gone rs mapped cap)) := by
  have bytes : ∀ b ∈ (Decisions.render 8 false p).image.table, b < 256 :=
    validBytes 8 false _
  have ok : (Decisions.render 8 false p).present = true := present
  have hv : fits (canonical p.sites) := fun x h => valid x ((canonical_mem _ _).mp h)
  have bound := distinct_bound _ d.fields (canonical_sorted p.sites)
    (fun x h => covered x ((canonical_mem _ _).mp h))
  have inRange : (targets rs).all (fun x => decide (x < 256^8)) := by
    rw [List.all_eq_true]
    exact fun x h => decide_eq_true (new x h)
  simp only [transaction, RustDecode.decode_exact _ bytes length, Option.bind_eq_bind, Option.bind_some,
    rewrite, ok, ite_true, Decisions.checked_read p valid, ite_eq_left inRange]
  cases readable none (Decisions.entries 8 p) with
  | false => rfl
  | true =>
    simp only [ite_true, rewrite_exact safe tags a cap _ gone rs mapped prior hv new (by omega)]
    split
    · split <;> rfl
    · rfl

def bytesFrom (n : Nat) (ws : List Write) : List Nat :=
  if n = 0 then [] else (ws.getLast?.map Write.bytes).getD []

theorem last_table (d : Layout) (a : Nat) (prior : List Write) (rs : List Record) (bs : List Nat) :
    bytesFrom bs.length (accept d a prior rs bs).writes = bs := by
  cases bs with
  | nil => rfl
  | cons x xs =>
    simp [bytesFrom, accept, publication, putAll, word, order, octets, List.getLast?_append]

/-- These are physical input limits. There is no bound on edit count.
A change can supply explicit rows independently of the new RELR records. -/
def Feasible (d : Dual.Layouts) (e : Dual.Edit) : Prop :=
  match e.request.cmd with
  | .patch _ rs _ _ => (∀ q ∈ targets rs, q < 2^64) ∧ d.left.fields.length + rs.length < 2^61
  | _ => False

/-- Both publication orders are observable. The production rebuild
places the residual payload first and also updates DT_RELACOUNT. -/
inductive Style where
  | normalized
  | rebuild

def rightWrites (style : Style) (d : Dual.Layouts) (f : File)
    (l : Layout) (e : Dual.Edit) (rows : Dual.Rows) : List Write :=
  match style with
  | .normalized => putAll (publication 8 false l e.address (Dual.encodeRela rows))
  | .rebuild => Dual.Rebuild.rebuild l e rows (d.region.locate f Dual.Rebuild.countKey)

def complete (style : Style) (f : File) (d : Dual.Layouts) (e : Dual.Edit) (s : Dual.Snapshot)
    (gone : Nat → Bool) (out : Mir.Result) : List Write × Dual.Report :=
  match out.status with
  | .published n =>
    let sites := readWire 8 false (bytesFrom n out.writes)
    let rows := s.rows.filter (fun r => !gone r.1) ++
      (out.remaining.getD []).map (fun r => (r.site, r.addend % modulus 8)) ++ e.explicitRows
    let decision := Dual.verdict d e sites rows (.published n)
    let writes := out.writes ++ rightWrites style d f s.right e rows
    (if decision.ok then writes else [], decision)
  | failure => ([], .leftRefused failure)

/-- Take the actual row offsets returned by the tag scan. The two
checked increments which turn row offsets into value offsets belong
to publish, not to the caller. -/
def fileTransaction (image : RustTables.Image) (d : Layout) (a cap : Nat)
    (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool)
    (prior : List Write) : Option Mir.Result := do
  let table ← RustTables.tableMir image
  match table with
  | .missing => none
  | .malformed => some (refuse prior .unreadable)
  | .found (addr, size) old =>
    -- Choose the x86-64 RELATIVE kind for abstract rows. The theorem
    -- below applies for any relative kind and any original row order.
    Validate.rewriteAt addr size d a cap old gone (Validate.rowsOf 8 rs) 8 mapped prior

def prepare (style : Style) (d : Dual.Layouts) (f : File) (e : Dual.Edit) (s : Dual.Snapshot) :
    Option (List Write × Dual.Report) :=
  match command 8 s.left e.request with
  | .patch gone rs mapped cap =>
    (fileTransaction (RustTables.raw d.region d.relr f) s.left e.request.destination cap gone rs mapped []).map
      (complete style f d e s gone)
  | _ => none

private theorem tag_base {key o n a : Nat} {f : File}
    (h : Directory.slot f key o n = some a) : 8 ≤ a := by
  induction n generalizing o with
  | zero => simp [Directory.slot] at h
  | succ n ih =>
    rw [Directory.slot] at h
    split at h
    · cases h
    split at h
    · have := Option.some.inj h
      omega
    · exact ih h

variable {d : Dual.Layouts} {p : Dual.Plan} {f : File}

theorem checkpoint (r : Dual.Ready d p f) (limit : d.relr.size < 2^64) :
    Tags d.left ∧ p.relr.present ∧ Covered d.left p.relr ∧
    (Decisions.render 8 false p.relr).image.table.length < 2^64 := by
  have has : (reopen 8 false d.left (Dual.disk f)).present = true := rfl
  rw [r.packed] at has
  refine ⟨⟨tag_base r.tags.left.1, tag_base r.tags.left.2, limit⟩, has, ?_, ?_⟩
  · intro x hx
    exact r.valid.covered x (List.mem_append_left _ ((canonical_mem _ _).mpr hx))
  · have fit := (Mapping.mapRange_sound (r.left rfl)).2
    rw [← r.packed]
    simp only [reopen, Dual.disk, ite_true, read_length]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) fit) limit

/-- In the successful branch, the status supplies exactly the length of
the emitted table. In the failure branches the tentative queue is gone. -/
private theorem join (style : Style) (f : File) (s : Dual.Snapshot) (a b cap room : Nat) (extra : Dual.Rows)
    (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool)
    (v : State × Status) (atomic : Atomic s.state v) :
    let req := Request.mk a (.patch gone rs mapped cap)
    let e := Dual.Edit.mk req b room extra
    let rows := e.next s.rows
    let result := Dual.verdict d e (readWire 8 false v.1.image.table) rows v.2
    complete style f d e s gone (reported s.left a [] rs v) =
      (if result.ok then putAll (batch 8 false s.left req v.1.image.table v.2) ++
         rightWrites style d f s.right e rows else [], result) := by
  rcases v with ⟨i, status⟩
  cases status <;> try rfl
  rename_i n
  have eq : i.image.table.length = n := atomic.1
  subst n
  simp only [reported, complete, accept, List.nil_append, Option.getD_some]
  have table := last_table s.left a [] rs i.image.table
  simp only [accept, List.nil_append] at table
  simp +instances only [table]
  rfl

theorem file_exact (r : Dual.Ready d p f) (limit : d.relr.size < 2^64)
    (a cap : Nat) (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (prior : List Write) :
    let bs := (Decisions.render 8 false p.relr).image.table
    fileTransaction (RustTables.raw d.region d.relr f) d.left a cap gone rs mapped prior =
      transaction d.left a cap bs gone rs mapped prior := by
  have found := Directory.parse_exact (s := Dual.disk f) (m := d.relr) r.tags.left rfl r.left
  change Directory.parse d.region d.relr.segments d.relr.size d.relr.fields f =
    some (layout d.relr, reopen 8 false d.left (Dual.disk f)) at found
  rw [r.packed] at found
  have valid : ∀ b ∈ (Decisions.render 8 false p.relr).image.table, b < 256 := validBytes _ _ _
  have h := RustTables.table_exact _ _ _ _ limit found valid
  have small := (checkpoint r limit).2.2.2
  simp only [fileTransaction, transaction, h, RustDecode.decode_exact _ valid small,
    Option.bind_eq_bind, Option.bind_some]
  cases readIncremental (Decisions.render 8 false p.relr).image.table with
  | none => rfl
  | some sites => exact Validate.file_rewrite _ _ _ _ _ sites _ _ 8 _ _

def model (style : Style) (d : Dual.Layouts) (f : File) (e : Dual.Edit) (s : Dual.Snapshot) :=
  match style with
  | .normalized => Dual.prepare d e s
  | .rebuild => Dual.Rebuild.stage d f e s

theorem prepare_exact (style : Style) (static : Dual.Static d) (r : Dual.Ready d p f)
    (limit : d.relr.size < 2^64) (e : Dual.Edit) (ok : Feasible d e) :
    let s := Dual.Snapshot.mk d.left d.right (Decisions.render 8 false p.relr) p.rela
    prepare style d f e s = some (model style d f e s) := by
  obtain ⟨tags, present, cov, len⟩ := checkpoint r limit
  rcases e with ⟨⟨a, cmd⟩, b, room, extra⟩
  cases cmd with
  | absent => exact False.elim ok
  | layout => exact False.elim ok
  | patch gone rs mapped cap =>
    simp only [Feasible] at ok
    let pred := fun x => mapped x && decide (x ∈ d.left.fields)
    have eq := transaction_exact (d := d.left) (safe_of_check static.left) tags a cap p.relr r.valid.packed
      present cov len gone rs pred [] ok.1 ok.2
    dsimp only [pred] at eq
    simp only [prepare, command]
    rw [file_exact r limit, eq]
    have atom := atomic 8 false (production 8) (Decisions.render 8 false p.relr) (.patch gone rs pred cap)
    have same := congrArg some (join (d := d) style f ⟨d.left, d.right, _, p.rela⟩ a b cap room extra
      gone rs mapped _ atom)
    cases style <;> exact same

def run (style : Style) (d : Dual.Layouts) (schedule : Scheduler) :
    Nat → File → List Dual.Edit → Option Dual.Output
  | _, file, [] => some ⟨file, [], []⟩
  | i, file, e :: es => do
    let s ← Dual.scan d file
    let (ws, result) ← prepare style d file e s
    let order := schedule i ws
    let (g, ok) := dispatch s.left file order
    if !ok then none else
      let out ← run style d schedule (i+1) g es
      return ⟨out.file, result :: out.log, (order.workers ++ serial ws order.order) ++ out.trace⟩

theorem run_exact (static : Dual.Static d) (r : Dual.Ready d p f) (es : List Dual.Edit)
    (allowed : ∀ e ∈ es, Dual.Allowed d e ∧ Feasible d e)
    (limit : d.relr.size < 2^64) (schedule : Scheduler) (i : Nat) :
    run .normalized d schedule i f es = Dual.runCold d schedule i f es := by
  induction es generalizing p f i with
  | nil => rfl
  | cons e es ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨bound, next, _⟩ := Dual.transition static allowed.1.1 r
    let ws := Dual.expected d p e
    let plan := schedule i ws
    have fit : ∀ a ∈ ws, stop a ≤ d.left.size := fun a ha => (bound a ha).1
    have dispatches : dispatch d.left f plan = (queue f ws, true) := by
      rw [dispatch, store_scheduled _ _ _ _ plan.perm plan.sorted _ _ plan.parallel fit,
        commit_ok _ fit]
    rw [run, Dual.runCold, Dual.scan_exact r]
    simp only [Option.bind_eq_bind, Option.bind_some, prepare_exact .normalized static r limit e allowed.1.2, model]
    rw [Dual.prepare_exact r.valid e]
    dsimp only [plan, ws] at dispatches
    rw [dispatches]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih next allowed.2]

theorem publication (static : Dual.Static d) (r : Dual.Ready d p f) (es : List Dual.Edit)
    (allowed : ∀ e ∈ es, Dual.Allowed d e ∧ Feasible d e) (limit : d.relr.size < 2^64) :
    let predicted := Dual.forecast d p es
    let writes := Dual.history d p es
    let final := queue f writes
    Dual.Result d predicted.1 final ∧ predicted.2.length = es.length ∧ InBounds d.left writes ∧
      (∀ a, final a = (events a writes).getLast?.getD (f a)) ∧
      ∀ schedule, ∃ trace,
        run .normalized d schedule 0 f es = some ⟨final, predicted.2, trace⟩ ∧
        ∀ a, events a trace = events a writes := by
  obtain ⟨result, len, bounds, last, cold⟩ :=
    Dual.publication static r es (fun e h => (allowed e h).1)
  refine ⟨result, len, bounds, last, fun schedule => ?_⟩
  rw [run_exact static r es allowed limit]
  exact cold schedule


/-- Use the production rebuild sequence at every step, even if a
normalized queue would happen to produce the same final bytes. -/
theorem rebuilt {idx : Option Nat} (static : Dual.Static d) (r : Dual.Ready d p f)
    (cnt : Dual.Rebuild.Counter d f idx p.rela) (es : List Dual.Edit)
    (allowed : ∀ e ∈ es, Dual.Allowed d e ∧ Feasible d e) (limit : d.relr.size < 2^64)
    (schedule : Scheduler) (i : Nat) :
    let predicted := Dual.forecast d p es
    let writes := Dual.Rebuild.log d idx p es
    let final := queue f writes
    ∃ trace, run .rebuild d schedule i f es = some ⟨final, predicted.2, trace⟩ ∧
      ∀ a, events a trace = events a writes := by
  induction es generalizing p f i with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons e es ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨bound, next, count⟩ := Dual.Rebuild.advances static allowed.1.1 r cnt
    obtain ⟨trace, tail, log⟩ := ih next count allowed.2 (i+1)
    let ws := Dual.Rebuild.records d idx p e
    let plan := schedule i ws
    have fit : ∀ a ∈ ws, stop a ≤ d.left.size := fun a ha => (bound a ha).1
    have dispatches : dispatch d.left f plan = (queue f ws, true) := by
      rw [dispatch, store_scheduled _ _ _ _ plan.perm plan.sorted _ _ plan.parallel fit,
        commit_ok _ fit]
    simp only [Dual.forecast, Dual.Rebuild.log, queue_append]
    refine ⟨(plan.workers ++ serial ws plan.order) ++ trace, ?_, ?_⟩
    · rw [run, Dual.scan_exact r]
      simp only [Option.bind_eq_bind, Option.bind_some, prepare_exact .rebuild static r limit e allowed.1.2, model]
      rw [Dual.Rebuild.stage_exact r cnt]
      dsimp only [plan, ws] at dispatches
      rw [dispatches]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, tail, Option.bind_some]
      rfl
    · intro a
      rw [events_append, events_append a (Dual.Rebuild.records d idx p e), log,
        scheduled_events _ _ plan.perm plan.sorted _ _ plan.parallel]

end Relr.RustEdit
