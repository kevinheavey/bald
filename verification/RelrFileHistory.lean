import RelrStore
import RelrDecisions

/-!
Physical publication and loading on one byte-addressed file. Every attempt
reopens the previous file via the dynamic values. The table may move to a
different virtual address and overlap its predecessor. Only the live
reservation, the two tag values and distinct application slots must be
disjoint. Multiple records for the same slot are permitted.
-/
namespace Relr.FileHistory

open History Refinement Store

/-- Virtual sites, address translation, file length, and the file offsets
of the two dynamic *value* slots. Presence of the tag pair is supplied by
the dynamic directory, separately from the values in the file. -/
structure Layout where
  fields : List Nat
  offset : Nat → Nat
  size : Nat
  addrTag : Nat
  sizeTag : Nat

def Apart (a n b m : Nat) := a + n ≤ b ∨ b + m ≤ a

structure Safe (w : Nat) (d : Layout) : Prop where
  addrFits : d.addrTag + w ≤ d.size
  sizeFits : d.sizeTag + w ≤ d.size
  tags : Apart d.addrTag w d.sizeTag w
  fieldFits : ∀ p ∈ d.fields, d.offset p + w ≤ d.size
  fieldAddr : ∀ p ∈ d.fields, Apart d.addrTag w (d.offset p) w
  fieldSize : ∀ p ∈ d.fields, Apart d.sizeTag w (d.offset p) w
  separate : ∀ p ∈ d.fields, ∀ q ∈ d.fields, p ≠ q → Apart (d.offset p) w (d.offset q) w

structure Room (w : Nat) (d : Layout) (a cap : Nat) : Prop where
  address : a < 256 ^ w
  length : cap < 256 ^ w
  file : d.offset a + cap ≤ d.size
  addrTag : Apart (d.offset a) cap d.addrTag w
  sizeTag : Apart (d.offset a) cap d.sizeTag w
  fields : ∀ p ∈ d.fields, Apart (d.offset a) cap (d.offset p) w

private theorem shrink {a n b m k : Nat} (h : Apart a n b m) (le : k ≤ n) :
    Apart a k b m := by unfold Apart at *; omega

def fetch (w : Nat) (be : Bool) (f : File) (o : Nat) : Nat :=
  value (order be (read f o w))

private theorem fetch_other {w o p : Nat} (be : Bool) (f : File) (x : Nat)
    (h : Apart o w p w) :
    fetch w be (applyWrite f (word w be o x)) p = fetch w be f p := by
  unfold fetch
  rw [read_disjoint]
  simpa only [word, word_size, Apart] using h

def memory (w : Nat) (be : Bool) (d : Layout) (f : File) : Memory :=
  fun p => if p ∈ d.fields then fetch w be f (d.offset p) else 0

def project (w : Nat) (d : Layout) (m : Memory) : Memory :=
  fun p => if p ∈ d.fields then m p % modulus w else 0

/-- The directory is an input to the lookup. No cached extent or payload
is stored here. -/
structure Disk where
  bytes : File
  present : Bool

def reopen (w : Nat) (be : Bool) (d : Layout) (s : Disk) : State :=
  let a := fetch w be s.bytes d.addrTag
  let n := fetch w be s.bytes d.sizeTag
  let table := if s.present then read s.bytes (d.offset a) n else []
  ⟨⟨table, memory w be d s.bytes⟩, s.present⟩

def put (w : Nat) (be : Bool) (d : Layout) (p x : Nat) : Write :=
  word w be (d.offset p) (x % modulus w)

private theorem put_self {w : Nat} {d : Layout} (be : Bool)
    (f : File) {p : Nat} (hp : p ∈ d.fields) (x : Nat) :
    memory w be d (applyWrite f (put w be d p x)) p = x % modulus w := by
  rw [memory, ite_eq_left hp]
  exact read_word f _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))

private theorem put_other {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (f : File) {p : Nat} (hp : p ∈ d.fields) (x q : Nat) (hne : q ≠ p) :
    memory w be d (applyWrite f (put w be d p x)) q = memory w be d f q := by
  simp only [memory]
  split
  · rename_i hq
    exact fetch_other be f _ (safe.separate p hp q hq (Ne.symm hne))
  · rfl

def seed (w : Nat) (be : Bool) (d : Layout) (m : Memory) (ps : List Nat) :=
  ps.map fun p => put w be d p (m p)

private theorem seed_at {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (f : File) (m : Memory) (ps : List Nat) (hp : ∀ p ∈ ps, p ∈ d.fields) (q : Nat) :
    memory w be d (queue f (seed w be d m ps)) q =
      if q ∈ ps then m q % modulus w else memory w be d f q := by
  induction ps generalizing f with
  | nil => simp [seed]
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at hp
    rw [show seed w be d m (p :: ps) = put w be d p (m p) :: seed w be d m ps from rfl,
      queue_cons, ih _ hp.2]
    by_cases e : q = p
    · subst q
      simp [put_self be f hp.1]
    · simp [e, put_other safe be f hp.1 _ q e]

theorem seed_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (f : File) (m : Memory) :
    memory w be d (queue f (seed w be d m d.fields)) = project w d m := by
  funext q
  rw [seed_at safe be f m _ (fun _ h => h), project]
  split
  · rfl
  · rename_i h
    simp [memory, h]

/-- Queue in encounter order. Duplicate packed rows must generate
multiple writes, even though the final RELR table has a single bit. -/
def addends (w : Nat) (be : Bool) (d : Layout) (rs : List Record) :=
  (rs.filter packed).map fun r => put w be d r.site r.addend

theorem addends_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (f : File) (rs : List Record) (hp : ∀ p ∈ targets rs, p ∈ d.fields) :
    memory w be d (queue f (addends w be d rs)) =
      rs.foldl (write w) (memory w be d f) := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih =>
    simp only [targets, List.filter_cons] at hp
    simp only [addends, List.filter_cons, List.foldl_cons]
    by_cases ok : packed r = true
    · simp only [ok, ite_true, List.map_cons, List.forall_mem_cons] at hp
      rw [ite_eq_left ok, List.map_cons, queue_cons]
      rw [show (List.map _ (rs.filter packed)) = addends w be d rs from rfl, ih _ hp.2]
      congr 1
      funext q
      rw [write, ite_eq_left ok]
      by_cases e : q = r.site
      · subst q
        exact (put_self be f hp.1 _).trans (ite_eq_left rfl).symm
      · exact (put_other safe be f hp.1 _ q e).trans (ite_eq_right e).symm
    · rw [ite_eq_right ok] at hp
      rw [ite_eq_right ok, write, ite_eq_right ok]
      exact ih f hp

/-- Publish only after staging all field updates. These are the final
three writes of Ready::publish. The third can be an empty write. -/
def publication (w : Nat) (be : Bool) (d : Layout) (a : Nat) (table : List Nat) : List Write :=
  [word w be d.addrTag a, word w be d.sizeTag table.length, ⟨d.offset a, table⟩]

def publish (w : Nat) (be : Bool) (d : Layout) (f : File) (a : Nat) (table : List Nat) : Disk :=
  ⟨queue f (publication w be d a table), true⟩

private theorem fetch_preserved {w a cap o : Nat} {d : Layout} (be : Bool) (f : File)
    (table : List Nat) (apart : Apart (d.offset a) cap o w) (le : table.length ≤ cap) :
    fetch w be (applyWrite f ⟨d.offset a, table⟩) o = fetch w be f o := by
  unfold fetch
  rw [read_disjoint _ _ _ _ (shrink apart le)]

theorem publish_tags {w a cap : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (f : File) (table : List Nat) (room : Room w d a cap) (le : table.length ≤ cap) :
    let s := publish w be d f a table
    fetch w be s.bytes d.addrTag = a ∧ fetch w be s.bytes d.sizeTag = table.length := by
  simp only [publish, publication, queue_cons, queue_nil]
  rw [fetch_preserved be _ table room.addrTag le, fetch_preserved be _ table room.sizeTag le,
    fetch_other be _ _ (Or.symm safe.tags)]
  exact ⟨read_word _ _ _ _ _ room.address, read_word _ _ _ _ _ (Nat.lt_of_le_of_lt le room.length)⟩

theorem publish_exact {w a cap : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (f : File) (table : List Nat) (room : Room w d a cap) (le : table.length ≤ cap) :
    reopen w be d (publish w be d f a table) = ⟨⟨table, memory w be d f⟩, true⟩ := by
  obtain ⟨addr, len⟩ := publish_tags safe be f table room le
  simp only [reopen, addr, len]
  simp only [publish, publication, queue_cons, queue_nil, ite_true]
  rw [read_write _ ⟨d.offset a, table⟩]
  congr 2
  funext p
  simp only [memory]
  split
  · rename_i hp
    rw [fetch_preserved be _ table (room.fields p hp) le, fetch_other be _ _ (safe.fieldSize p hp),
      fetch_other be _ _ (safe.fieldAddr p hp)]
  · rfl

/-- The destination can vary with each command. It is not read from the
old tags. Packability and per-request mapping failures remain independent
of whether the field belongs to the file's modeled application slots. -/
structure Request where
  destination : Nat
  cmd : Command

def command (w : Nat) (d : Layout) (r : Request) : Command :=
  match r.cmd with
  | .layout xs m n fit => .layout xs (project w d m) n fit
  | .absent m => .absent (project w d m)
  | .patch gone rs mapped cap =>
    .patch gone rs (fun p => mapped p && decide (p ∈ d.fields)) cap

def Ready (w : Nat) (d : Layout) (r : Request) : Prop :=
  match r.cmd with
  | .layout xs _ n _ => Room w d r.destination (w * n) ∧ ∀ p ∈ xs, p ∈ d.fields
  | .absent _ => True
  | .patch _ _ _ cap => Room w d r.destination cap

/-- An unpublished attempt issues no writes. The selector deliberately
does not use the logical application's memory or the new extent here. -/
def install (w : Nat) (be : Bool) (d : Layout) (s : Disk) (r : Request)
    (table : List Nat) : Status → Disk
  | .published _ =>
    match r.cmd with
    | .layout _ m _ _ =>
      publish w be d (queue s.bytes (seed w be d m d.fields)) r.destination table
    | .absent m => ⟨queue s.bytes (seed w be d m d.fields), false⟩
    | .patch _ rs _ _ =>
      publish w be d (queue s.bytes (addends w be d rs)) r.destination table
  | _ => s

def step (w : Nat) (be : Bool) (d : Layout) (s : Disk) (r : Request) : Disk × Status :=
  let (next, status) := attempt w be (production w) (reopen w be d s) (command w d r)
  (install w be d s r next.image.table status, status)

theorem rollback (w : Nat) (be : Bool) (d : Layout) (s : Disk) (r : Request)
    (failed : ∀ n, (step w be d s r).2 ≠ .published n) : (step w be d s r).1 = s := by
  simp only [step] at failed ⊢
  cases h : (attempt w be (production w) (reopen w be d s) (command w d r)).2 <;> try rfl
  exact False.elim (failed _ h)

-- Apply the invariant to each branch directly. Repeatedly splitting an
-- attempt otherwise simplifies the entire remaining decision tree each time.
private theorem onBranch {α : Type} (P : α → Prop) {c : Prop} [Decidable c]
    {yes no : α} (hy : c → P yes) (hn : P no) : P (if c then yes else no) := by
  split
  · exact hy ‹c›
  · exact hn

private theorem mapped_fields {d : Layout} {rs : List Record} {mapped : Nat → Bool}
    (h : (targets rs).all (fun p => mapped p && decide (p ∈ d.fields)) = true) :
    ∀ p ∈ targets rs, p ∈ d.fields := by
  intro p hp
  have mem := List.all_eq_true.mp h p hp
  simp at mem
  exact mem.2

theorem step_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool) (s : Disk)
    (r : Request) (ready : Ready w d r) :
    reopen w be d (step w be d s r).1 =
      (attempt w be (production w) (reopen w be d s) (command w d r)).1 := by
  obtain ⟨a, cmd⟩ := r
  cases cmd with
  | absent m =>
    simp only [step, command, attempt, install, empty]
    change State.mk ⟨[], _⟩ false = _
    rw [seed_exact safe]
  | layout xs m n fit =>
    simp only [Ready] at ready
    simp only [step, command, attempt, place]
    split
    · split
      · rename_i ok
        simp only [install]
        rw [publish_exact safe be _ _ ready.1, seed_exact safe]
        simp only [byteSize, List.length_append, List.length_replicate,
          Nat.add_sub_of_le ok.1, Nat.le_refl]
      · rfl
    · rfl
  | patch gone rs mapped cap =>
    simp only [Ready] at ready
    simp only [step, command, attempt]
    split
    · rename_i ok
      obtain ⟨rfl, rfl⟩ := ok
      simp only [rewrite]
      let agrees := fun result : State × Status =>
        reopen 8 false d (install 8 false d s ⟨a, .patch gone rs mapped cap⟩
          result.1.image.table result.2) = result.1
      refine onBranch agrees (fun _ => ?_) (onBranch agrees (fun _ => rfl) rfl)
      split
      · rfl
      · refine onBranch agrees (fun _ => ?_) rfl
        refine onBranch agrees (fun mappedAll => ?_) rfl
        refine onBranch agrees (fun fits => ?_) rfl
        simp only [agrees, install]
        rw [publish_exact safe false _ _ ready fits,
          addends_exact safe false _ _ (mapped_fields mappedAll)]
        rfl
    · rfl

def execute (w : Nat) (be : Bool) (d : Layout) : Disk → List Request → Disk × List Status
  | s, [] => (s, [])
  | s, r :: rs =>
    let (next, status) := step w be d s r
    let later := execute w be d next rs
    (later.1, status :: later.2)

/-- Refinement of an arbitrary history, including initial files containing
a malformed RELR table. No requirement that successive destinations match. -/
theorem execute_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool) (s : Disk)
    (rs : List Request) (ready : ∀ r ∈ rs, Ready w d r) :
    let out := execute w be d s rs
    (reopen w be d out.1, out.2) =
      run w be (production w) (reopen w be d s) (rs.map (command w d)) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at ready
    have rest := ih (step w be d s r).1 ready.2
    rw [step_exact safe be s r ready.1] at rest
    simp only [execute, List.map_cons, run, ← rest]
    rfl

theorem forecast_exact {w : Nat} (hw : w = 4 ∨ w = 8) {d : Layout}
    (safe : Safe w d) (be : Bool) (s : Disk) (plan : Decisions.Plan)
    (valid : Decisions.Valid w plan) (start : reopen w be d s = Decisions.render w be plan)
    (rs : List Request) (ready : ∀ r ∈ rs, Ready w d r) :
    let out := execute w be d s rs
    let predicted := Decisions.forecast w be plan (rs.map (command w d))
    (reopen w be d out.1, out.2) = (Decisions.render w be predicted.1, predicted.2) ∧
      Decisions.Valid w predicted.1 := by
  dsimp only
  rw [execute_exact safe be s rs ready, start]
  exact Decisions.checkpoint w hw be plan valid _

def Covered (d : Layout) (plan : Decisions.Plan) := ∀ p ∈ plan.sites, p ∈ d.fields

private theorem predict_covered (w : Nat) (be : Bool) (d : Layout)
    (plan : Decisions.Plan) (old : Covered d plan) (r : Request) (ok : Ready w d r) :
    Covered d (Decisions.predict w be plan (command w d r)).1 := by
  obtain ⟨_, cmd⟩ := r
  let covered := fun result : Decisions.Plan × Status => Covered d result.1
  cases cmd with
  | absent => simp [Covered, command, Decisions.predict, Decisions.initialPlan]
  | layout =>
    simp only [Ready] at ok
    simp only [command, Decisions.predict, Decisions.placement]
    exact onBranch covered (fun _ => onBranch covered (fun _ => ok.2) old) old
  | patch gone rs mapped cap =>
    simp only [command, Decisions.predict, Decisions.patch]
    refine onBranch covered (fun _ => ?_) old
    refine onBranch covered (fun _ => ?_) (onBranch covered (fun _ => old) old)
    refine onBranch covered (fun _ => ?_) old
    refine onBranch covered (fun _ => ?_) old
    refine onBranch covered (fun mappedAll => ?_) old
    refine onBranch covered (fun _ => ?_) old
    intro p hp
    rcases List.mem_append.mp hp with kept | added
    · exact old p ((canonical_mem _ _).mp (List.mem_filter.mp kept).1)
    · exact mapped_fields mappedAll p added

theorem forecast_covered (w : Nat) (be : Bool) (d : Layout)
    (plan : Decisions.Plan) (old : Covered d plan) (rs : List Request)
    (ready : ∀ r ∈ rs, Ready w d r) :
    Covered d (Decisions.forecast w be plan (rs.map (command w d))).1 := by
  induction rs generalizing plan with
  | nil => exact old
  | cons r rs ih =>
    rw [List.forall_mem_cons] at ready
    exact ih _ (predict_covered w be d plan old r ready.1) ready.2

/-- A loader fetches the addend at the time of each visit, adds the
bias modulo the word width and writes the result back to that same file.
The table is read once, before relocating any field. -/
def relocateBytes (w : Nat) (be : Bool) (d : Layout) (bias : Nat) (f : File) (p : Nat) : File :=
  applyWrite f (put w be d p (fetch w be f (d.offset p) + bias))

def visits (w : Nat) (be : Bool) (d : Layout) (s : Disk) :=
  readWire w be (reopen w be d s).image.table

def loadFile (w : Nat) (be : Bool) (d : Layout) (bias : Nat) (s : Disk) : File :=
  (visits w be d s).foldl (relocateBytes w be d bias) s.bytes

theorem relocate_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (bias : Nat) (f : File) (p : Nat) (hp : p ∈ d.fields) :
    memory w be d (relocateBytes w be d bias f p) = relocate w bias (memory w be d f) p := by
  funext q
  unfold relocateBytes relocate
  split
  · rename_i eq
    subst q
    rw [put_self be f hp, memory, ite_eq_left hp]
  · rename_i ne
    exact put_other safe be f hp _ _ ne

private theorem fold_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (bias : Nat) (f : File) (ps : List Nat) (hp : ∀ p ∈ ps, p ∈ d.fields) :
    memory w be d (ps.foldl (relocateBytes w be d bias) f) =
      ps.foldl (relocate w bias) (memory w be d f) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp
    rw [List.foldl_cons, List.foldl_cons, ih _ hp.2, relocate_exact safe be _ _ _ hp.1]

theorem load_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (bias : Nat) (s : Disk) (h : ∀ p ∈ visits w be d s, p ∈ d.fields) :
    memory w be d (loadFile w be d bias s) =
      loader w bias (wireCodec w be) (reopen w be d s).image :=
  fold_exact safe be bias s.bytes _ h

/-- Arbitrary non-field bytes survive the load, including bytes inside
gaps between two even, non-word-aligned field addresses. -/
theorem load_frame (w : Nat) (be : Bool) (d : Layout) (bias : Nat) (s : Disk) (i : Nat)
    (away : ∀ p ∈ visits w be d s, i < d.offset p ∨ d.offset p + w ≤ i) :
    loadFile w be d bias s i = s.bytes i := by
  suffices h : ∀ ps : List Nat, ∀ f : File, (∀ p ∈ ps, i < d.offset p ∨ d.offset p + w ≤ i) →
      ps.foldl (relocateBytes w be d bias) f i = f i from h _ _ away
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro f ok
    rw [List.forall_mem_cons] at ok
    rw [List.foldl_cons, ih _ ok.2]
    apply unchanged
    simpa only [put, word, word_size] using ok.1

/-- End-to-end equivalence from a valid checkpoint. The pointwise
predictor never reads a physical byte, neither before nor after an edit.
The loader on the left reads and writes the final file's actual bytes. -/
theorem history_loader {w : Nat} (hw : w = 4 ∨ w = 8) {d : Layout}
    (safe : Safe w d) (be : Bool) (s : Disk) (plan : Decisions.Plan)
    (valid : Decisions.Valid w plan) (covered : Covered d plan)
    (start : reopen w be d s = Decisions.render w be plan)
    (rs : List Request) (ready : ∀ r ∈ rs, Ready w d r) (bias : Nat) :
    let out := execute w be d s rs
    let predicted := Decisions.forecast w be plan (rs.map (command w d))
    let last := predicted.1
    out.2 = predicted.2 ∧
      reopen w be d out.1 = Decisions.render w be last ∧
      memory w be d (loadFile w be d bias out.1) =
        freshLoader w bias (freshInitial last.sites last.words) ∧
      ∀ p, (visits w be d out.1).count p = if p ∈ last.sites then 1 else 0 := by
  have physical := execute_exact safe be s rs ready
  rw [start] at physical
  obtain ⟨eq, _⟩ := forecast_exact hw safe be s plan valid start rs ready
  have h := Decisions.checkpoint_loader w hw be plan valid (rs.map (command w d)) bias
  dsimp only at h ⊢
  rw [← physical] at h
  obtain ⟨load, counts⟩ := h
  refine ⟨congrArg Prod.snd eq, congrArg Prod.fst eq, ?_, counts⟩
  rw [load_exact safe be bias _ _, load]
  intro p hp
  have positive := List.count_pos_iff.mpr hp
  unfold visits at positive
  rw [counts] at positive
  split at positive
  · rename_i member
    exact forecast_covered w be d plan covered rs ready p member
  · exact False.elim (Nat.lt_irrefl 0 positive)

/-! Flatten the staged writes and check all byte ranges before composing
with the queue partition and scheduling theorem. -/

def batch (w : Nat) (be : Bool) (d : Layout) (r : Request)
    (table : List Nat) : Status → List Write
  | .published _ =>
    let last := publication w be d r.destination table
    match r.cmd with
    | .layout _ m _ _ => seed w be d m d.fields ++ last
    | .absent m => seed w be d m d.fields
    | .patch _ rs _ _ => addends w be d rs ++ last
  | _ => []

def issued (w : Nat) (be : Bool) (d : Layout) (s : Disk) (r : Request) : List Write :=
  let (next, status) := attempt w be (production w) (reopen w be d s) (command w d r)
  putAll (batch w be d r next.image.table status)

private theorem batch_exact (w : Nat) (be : Bool) (d : Layout) (s : Disk)
    (r : Request) (table : List Nat) (status : Status) :
    queue s.bytes (batch w be d r table status) = (install w be d s r table status).bytes := by
  cases status <;> try rfl
  obtain ⟨_, cmd⟩ := r
  cases cmd <;> simp [batch, install, publish, queue_append]

theorem issued_exact (w : Nat) (be : Bool) (d : Layout) (s : Disk) (r : Request) :
    queue s.bytes (issued w be d s r) = (step w be d s r).1.bytes :=
  (putAll_queue _ _).trans (batch_exact w be d s r _ _)

def InBounds (d : Layout) (writes : List Write) :=
  ∀ a ∈ writes, a.offset + a.bytes.length ≤ d.size ∧ ∀ b ∈ a.bytes, b < 256

private theorem inBounds_append {d : Layout} {xs ys : List Write} (x : InBounds d xs)
    (y : InBounds d ys) : InBounds d (xs ++ ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (x a) (y a)

private theorem word_bound {w o : Nat} {d : Layout} (be : Bool) (x : Nat) (ok : o + w ≤ d.size) :
    let a := word w be o x
    a.offset + a.bytes.length ≤ d.size ∧ ∀ b ∈ a.bytes, b < 256 := by
  simp only [word, word_size, ok, true_and]
  simpa [serialize] using validBytes w be [x]

private theorem seed_bound {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool) (m : Memory) :
    InBounds d (seed w be d m d.fields) := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact word_bound be _ (safe.fieldFits p hp)

private theorem addends_bound {w : Nat} {d : Layout} (safe : Safe w d)
    (be : Bool) (rs : List Record) (hp : ∀ p ∈ targets rs, p ∈ d.fields) :
    InBounds d (addends w be d rs) := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  exact word_bound be _ (safe.fieldFits _ (hp r.site (List.mem_map.mpr ⟨r, hr, rfl⟩)))

private theorem publication_bound {w a cap : Nat} {d : Layout} (safe : Safe w d)
    (be : Bool) (room : Room w d a cap) (table : List Nat) (fit : table.length ≤ cap)
    (ok : ∀ b ∈ table, b < 256) : InBounds d (publication w be d a table) := by
  simp only [InBounds, publication, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨word_bound be _ safe.addrFits, word_bound be _ safe.sizeFits,
    Nat.le_trans (Nat.add_le_add_left fit _) room.file, ok⟩

def capacity (w : Nat) (r : Request) :=
  match r.cmd with
  | .layout _ _ n _ => w * n
  | .patch _ _ _ cap => cap
  | .absent _ => 0

private theorem admitted (w : Nat) (be : Bool) (d : Layout) (s : Disk) (r : Request) {n : Nat}
    (ok : (step w be d s r).2 = .published n) :
    n ≤ capacity w r ∧ match r.cmd with
      | .patch _ rs _ _ => ∀ p ∈ targets rs, p ∈ d.fields
      | _ => True := by
  obtain ⟨a, cmd⟩ := r
  cases cmd with
  | absent =>
    simp [step, command, attempt] at ok
    simp [ok, capacity]
  | layout =>
    simp only [step, command, attempt, place] at ok
    split at ok
    · split at ok
      · cases ok
        exact ⟨Nat.le_refl _, trivial⟩
      · contradiction
    · contradiction
  | patch gone rs mapped cap =>
    simp only [step, command, attempt] at ok
    split at ok
    · simp only [rewrite] at ok
      revert ok
      let valid := fun result : State × Status =>
        result.2 = .published n → n ≤ cap ∧ ∀ p ∈ targets rs, p ∈ d.fields
      refine onBranch valid (fun _ => ?_) (onBranch valid (fun _ h => nomatch h) (fun h => nomatch h))
      split
      · exact fun h => nomatch h
      · refine onBranch valid (fun _ => ?_) (fun h => nomatch h)
        refine onBranch valid (fun mappedAll => ?_) (fun h => nomatch h)
        refine onBranch valid (fun fits => ?_) (fun h => nomatch h)
        intro h
        cases h
        exact ⟨fits, mapped_fields mappedAll⟩
    · contradiction

theorem published_size (w : Nat) (be : Bool) (d : Layout) (s : Disk) (r : Request) {n : Nat}
    (ok : (step w be d s r).2 = .published n) : n ≤ capacity w r :=
  (admitted w be d s r ok).1

/-- All emitted writes, including direct fields and tag values, have
well-formed bytes and lie within the file. No successful request can
hit a late out-of-bounds error at the byte store. -/
theorem issued_bound {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool) (s : Disk)
    (r : Request) (ready : Ready w d r) : InBounds d (issued w be d s r) := by
  have none : InBounds d [] := by simp [InBounds]
  let result := attempt w be (production w) (reopen w be d s) (command w d r)
  suffices bound : InBounds d (batch w be d r result.1.image.table result.2) from
    fun a ha => bound a (List.mem_filter.mp ha).1
  cases h : result.2 <;> try exact none
  obtain ⟨cap, covered⟩ := admitted w be d s r h
  have bytes : Atomic (reopen w be d s) result := atomic _ _ _ _ _
  rw [Atomic, h] at bytes
  obtain ⟨size, valid⟩ := bytes
  have fit := Nat.le_trans (Nat.le_of_eq size) cap
  obtain ⟨a, cmd⟩ := r
  cases cmd with
  | absent => exact seed_bound safe be _
  | layout =>
    simp only [Ready] at ready
    exact inBounds_append (seed_bound safe be _) (publication_bound safe be ready.1 _ fit valid)
  | patch =>
    exact inBounds_append (addends_bound safe be _ covered)
      (publication_bound safe be ready _ fit valid)

theorem published_targets (w : Nat) (be : Bool) (d : Layout) (s : Disk) (dest : Nat)
    (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (cap : Nat) {n : Nat}
    (ok : (step w be d s ⟨dest, .patch gone rs mapped cap⟩).2 = .published n) :
    ∀ p ∈ targets rs, p ∈ d.fields :=
  (admitted w be d s ⟨dest, .patch gone rs mapped cap⟩ ok).2

/-- Choose any sort tie order, stride and worker order, separately for
every invocation. Only writes in the conflict set must retain their
original relative order. -/
structure Schedule (ws : List Write) where
  order : List Nat
  stride : Nat
  workers : List Write
  perm : order.Perm (List.range ws.length)
  sorted : Sorted ws order
  parallel : workers.Perm (fast ws order stride)

/-- A constructive instance for every possible queue, including empty
writes and repeated offsets. -/
def defaultSchedule (stride : Nat) (ws : List Write) : Schedule ws :=
  let byOffset := fun i j => decide ((buffer ws i).offset ≤ (buffer ws j).offset)
  let ids := (List.range ws.length).mergeSort byOffset
  { order := ids
    stride := stride
    workers := fast ws ids stride
    perm := List.mergeSort_perm _ _
    sorted := by
      have ok := List.pairwise_mergeSort (le := byOffset)
        (by intro i j k; simp [byOffset]; omega) (by intro i j; simp [byOffset]; omega)
        (List.range ws.length)
      simpa only [Sorted, byOffset, decide_eq_true_eq] using ok
    parallel := List.Perm.refl _ }

def dispatch (d : Layout) (f : File) {ws : List Write} (schedule : Schedule ws) :=
  store d.size f (schedule.workers ++ serial ws schedule.order)

/-- The partition and all worker interleavings succeed on these ranges.
The resulting file agrees on every byte with the ordered specification. -/
theorem dispatch_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool) (s : Disk)
    (r : Request) (ready : Ready w d r) (schedule : Schedule (issued w be d s r)) :
    dispatch d s.bytes schedule = ((step w be d s r).1.bytes, true) := by
  have fits : ∀ a ∈ issued w be d s r, stop a ≤ d.size :=
    fun a ha => (issued_bound safe be s r ready a ha).1
  rw [dispatch, store_scheduled _ _ _ _ schedule.perm schedule.sorted _ _ schedule.parallel fits,
    commit_ok _ fits, issued_exact]

abbrev Scheduler := Nat → (ws : List Write) → Schedule ws

def scheduledRun (w : Nat) (be : Bool) (d : Layout) (choose : Scheduler) :
    Nat → Disk → List Request → Option (Disk × List Status)
  | _, s, [] => some (s, [])
  | i, s, r :: rs => do
    let (f, ok) := dispatch d s.bytes (choose i (issued w be d s r))
    if !ok then none else
      let (next, report) := step w be d s r
      let (final, reports) ← scheduledRun w be d choose (i+1) ⟨f, next.present⟩ rs
      return (final, report :: reports)

theorem scheduled_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (choose : Scheduler) (i : Nat) (s : Disk) (rs : List Request)
    (ready : ∀ r ∈ rs, Ready w d r) :
    scheduledRun w be d choose i s rs = some (execute w be d s rs) := by
  induction rs generalizing s i with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at ready
    simp only [scheduledRun, dispatch_exact safe be s r ready.1, Bool.not_true, Bool.false_eq_true,
      ite_false, ih _ _ ready.2]
    rfl

/-- Forecast even the bytes of obsolete tables and guard regions. This
only consumes logical plans and requests. It shares the queue format
with the file model, but never sees its bytes or its decisions. -/
def forecastWrites (w : Nat) (be : Bool) (d : Layout) : Decisions.Plan → List Request → List Write
  | _, [] => []
  | plan, r :: rs =>
    let result := Decisions.predict w be plan (command w d r)
    putAll (batch w be d r (Decisions.render w be result.1).image.table result.2) ++
      forecastWrites w be d result.1 rs

/-- Record emitted chunks in worker order followed by the conflict
set in original order for every request. -/
def trace (w : Nat) (be : Bool) (d : Layout) (choose : Scheduler) :
    Nat → Disk → List Request → List Write
  | _, _, [] => []
  | i, s, r :: rs =>
    let ws := issued w be d s r
    let plan := choose i ws
    (plan.workers ++ serial ws plan.order) ++ trace w be d choose (i+1) (step w be d s r).1 rs

theorem trace_exact (w : Nat) (be : Bool) (d : Layout) (choose : Scheduler)
    (i : Nat) (s : Disk) (rs : List Request) :
    queue s.bytes (trace w be d choose i s rs) = (execute w be d s rs).1.bytes := by
  induction rs generalizing i s with
  | nil => rfl
  | cons r rs ih =>
    let plan := choose i (issued w be d s r)
    rw [trace, queue_append, scheduled _ _ _ plan.perm plan.sorted _ _ plan.parallel, issued_exact]
    exact ih _ _

private theorem single_prediction {w : Nat} (hw : w = 4 ∨ w = 8) {d : Layout}
    (be : Bool) (s : Disk) (plan : Decisions.Plan)
    (valid : Decisions.Valid w plan) (start : reopen w be d s = Decisions.render w be plan)
    (r : Request) :
    let result := Decisions.predict w be plan (command w d r)
    attempt w be (production w) (reopen w be d s) (command w d r) =
      (Decisions.render w be result.1, result.2) ∧ Decisions.Valid w result.1 := by
  obtain ⟨eq, next⟩ := Decisions.checkpoint w hw be plan valid [command w d r]
  rw [start]
  simp only [run, Decisions.forecast, Prod.mk.injEq, List.cons.injEq] at eq
  exact ⟨Prod.ext eq.1 eq.2.1, next⟩

/-- The chronological writes affecting each byte agree exactly, even
when conflicting fields cause an arbitrary number of repeated updates. -/
theorem trace_events {w : Nat} (hw : w = 4 ∨ w = 8) {d : Layout}
    (safe : Safe w d) (be : Bool) (choose : Scheduler) (i : Nat)
    (s : Disk) (plan : Decisions.Plan)
    (valid : Decisions.Valid w plan) (start : reopen w be d s = Decisions.render w be plan)
    (rs : List Request) (ready : ∀ r ∈ rs, Ready w d r) (p : Nat) :
    events p (trace w be d choose i s rs) = events p (forecastWrites w be d plan rs) := by
  induction rs generalizing plan i s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at ready
    obtain ⟨eq, next⟩ := single_prediction hw be s plan valid start r
    have opened := step_exact safe be s r ready.1
    rw [eq] at opened
    let dispatchPlan := choose i (issued w be d s r)
    rw [trace, forecastWrites, events_append,
      scheduled_events _ _ dispatchPlan.perm dispatchPlan.sorted _ _ dispatchPlan.parallel, events_append,
      ih _ _ _ next opened ready.2, issued, eq]

/-- A final file byte is the last forecast event for its offset, or its
initial value if untouched. The old table need not be cleared on moves. -/
theorem byte_exact {w : Nat} (hw : w = 4 ∨ w = 8) {d : Layout}
    (safe : Safe w d) (be : Bool) (s : Disk) (plan : Decisions.Plan)
    (valid : Decisions.Valid w plan) (start : reopen w be d s = Decisions.render w be plan)
    (rs : List Request) (ready : ∀ r ∈ rs, Ready w d r) (p : Nat) :
    (execute w be d s rs).1.bytes p =
      (events p (forecastWrites w be d plan rs)).getLast?.getD (s.bytes p) := by
  rw [← trace_exact w be d (fun _ => defaultSchedule 4096) 0, last_byte,
    trace_events hw safe be _ _ s plan valid start rs ready]

theorem history_frame {w : Nat} (hw : w = 4 ∨ w = 8) {d : Layout}
    (safe : Safe w d) (be : Bool) (s : Disk) (plan : Decisions.Plan)
    (valid : Decisions.Valid w plan) (start : reopen w be d s = Decisions.render w be plan)
    (rs : List Request) (ready : ∀ r ∈ rs, Ready w d r) (p : Nat)
    (untouched : ∀ a ∈ forecastWrites w be d plan rs, p < a.offset ∨ stop a ≤ p) :
    (execute w be d s rs).1.bytes p = s.bytes p := by
  rw [byte_exact hw safe be s plan valid start rs ready, ← last_byte]
  exact frame _ _ _ untouched

/-- One theorem covering all physical schedules, all file offsets, all
biases and all field addresses over any finite sequence of attempts. -/
theorem scheduled_loader {w : Nat} (hw : w = 4 ∨ w = 8) {d : Layout}
    (safe : Safe w d) (be : Bool) (s : Disk) (plan : Decisions.Plan)
    (valid : Decisions.Valid w plan) (covered : Covered d plan)
    (start : reopen w be d s = Decisions.render w be plan)
    (rs : List Request) (ready : ∀ r ∈ rs, Ready w d r) :
    let predicted := Decisions.forecast w be plan (rs.map (command w d))
    let last := predicted.1
    ∃ final : Disk,
      (∀ choose, scheduledRun w be d choose 0 s rs = some (final, predicted.2)) ∧
      reopen w be d final = Decisions.render w be last ∧
      (∀ p, final.bytes p = (events p (forecastWrites w be d plan rs)).getLast?.getD (s.bytes p)) ∧
      (∀ p, (visits w be d final).count p = if p ∈ last.sites then 1 else 0) ∧
      ∀ bias, memory w be d (loadFile w be d bias final) =
        freshLoader w bias (freshInitial last.sites last.words) := by
  have h := history_loader hw safe be s plan valid covered start rs ready
  obtain ⟨log, reopened, _, counts⟩ := h 0
  refine ⟨(execute w be d s rs).1, ?_, reopened,
    byte_exact hw safe be s plan valid start rs ready, counts, fun bias => (h bias).2.2.1⟩
  intro choose
  rw [scheduled_exact safe be choose _ s rs ready, ← log]

/-! A finite implementation for replay. Materialize only the writes
per edit instead of repeatedly scanning an entire nested functional
store. No assumptions about write order or aliasing are needed. -/

def asFile (bytes : Array Nat) : File := fun i => bytes[i]?.getD 0

private def copyBytes (bytes : Array Nat) (o : Nat) : List Nat → Array Nat
  | [] => bytes
  | b :: bs => (copyBytes bytes (o+1) bs).setIfInBounds o b

/-- The first byte first. The compiler lends `copyBytes` its array, so that each
call would copy the whole of it. This one owns the array and changes it in place. -/
private def copyForward (bytes : Array Nat) (o : Nat) : List Nat → Array Nat
  | [] => bytes
  | b :: bs => copyForward (bytes.setIfInBounds o b) (o+1) bs

private theorem copy_set (bytes : Array Nat) (o k b : Nat) (bs : List Nat) (below : k < o) :
    copyBytes (bytes.setIfInBounds k b) o bs = (copyBytes bytes o bs).setIfInBounds k b := by
  induction bs generalizing o with
  | nil => rfl
  | cons c cs ih => rw [copyBytes,copyBytes,ih (o+1) (by omega),Array.setIfInBounds_comm _ _ (by omega)]

@[csimp] private theorem copy_forward : copyBytes = copyForward := by
  funext bytes o bs
  induction bs generalizing bytes o with
  | nil => rfl
  | cons b bs ih => rw [copyForward,← ih,copy_set _ _ _ _ _ (Nat.lt_succ_self o),copyBytes]

private theorem copy_size (bytes : Array Nat) (o : Nat) (bs : List Nat) :
    (copyBytes bytes o bs).size = bytes.size := by
  induction bs generalizing o with
  | nil => rfl
  | cons b bs ih => simp [copyBytes, ih]

private theorem set_at (bytes : Array Nat) (o b i : Nat) (ok : o < bytes.size) :
    asFile (bytes.setIfInBounds o b) i = if i = o then b else asFile bytes i := by
  by_cases h : i = o
  · subst i
    rw [asFile, Array.getElem?_setIfInBounds_self_of_lt ok]
    simp
  · simp [asFile, h, Ne.symm h]

private theorem copy_exact (bytes : Array Nat) (o : Nat) (bs : List Nat)
    (ok : o + bs.length ≤ bytes.size) :
    asFile (copyBytes bytes o bs) = applyWrite (asFile bytes) ⟨o,bs⟩ := by
  induction bs generalizing o with
  | nil =>
    funext i
    rw [unchanged _ _ _ (Nat.lt_or_ge i o)]
    rfl
  | cons b bs ih =>
    rw [List.length_cons] at ok
    funext i
    have tail : o + 1 + bs.length ≤ bytes.size := by
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact ok
    have head := Nat.le_trans (Nat.le_add_right (o+1) bs.length) tail
    rw [copyBytes, set_at _ _ _ _ (by rw [copy_size]; exact head), ih _ tail]
    by_cases e : i = o
    · subst i
      simp [applyWrite]
    · by_cases h : i < o
      · rw [ite_eq_right e, unchanged _ _ _ (.inl (Nat.lt_succ_of_lt h)), unchanged _ _ _ (.inl h)]
      · have le := Nat.le_of_not_lt h
        have lt := Nat.lt_of_le_of_ne le (Ne.symm e)
        have k : i - o = (i - (o+1)) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt lt)).symm
        simp only [ite_eq_right e, applyWrite, ite_eq_left le,
          ite_eq_left (show o+1 ≤ i from lt), k, List.getElem?_cons_succ]

def materialize (bytes : Array Nat) (ws : List Write) :=
  ws.foldl (fun f a => copyBytes f a.offset a.bytes) bytes

theorem materialize_exact (bytes : Array Nat) (ws : List Write)
    (fit : ∀ a ∈ ws, stop a ≤ bytes.size) :
    asFile (materialize bytes ws) = queue (asFile bytes) ws := by
  induction ws generalizing bytes with
  | nil => rfl
  | cons a ws ih =>
    rw [List.forall_mem_cons] at fit
    change asFile (materialize (copyBytes bytes a.offset a.bytes) ws) = _
    rw [ih _ (by rw [copy_size]; exact fit.2), copy_exact _ _ _ fit.1, queue_cons]

theorem materialize_step {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (bytes : Array Nat) (size : bytes.size = d.size) (present : Bool)
    (r : Request) (ready : Ready w d r)
    (plan : Schedule (issued w be d ⟨asFile bytes, present⟩ r)) :
    let s : Disk := ⟨asFile bytes, present⟩
    let ws := issued w be d s r
    asFile (materialize bytes (plan.workers ++ serial ws plan.order)) =
      (step w be d s r).1.bytes := by
  have ok : ∀ a ∈ issued w be d ⟨asFile bytes, present⟩ r, stop a ≤ bytes.size :=
    fun a ha => size.symm ▸ (issued_bound safe be ⟨asFile bytes, present⟩ r ready a ha).1
  dsimp only
  rw [materialize_exact _ _ (scheduled_bound _ _ _ _ plan.parallel ok),
    scheduled _ _ _ plan.perm plan.sorted _ _ plan.parallel]
  exact issued_exact w be d ⟨asFile bytes, present⟩ r

/-- Avoid recomputing earlier addend reads for every byte of every
later read. Each loader operation consumes the preceding finite array. -/
def loadArray (w : Nat) (be : Bool) (d : Layout) (bias : Nat)
    (bytes : Array Nat) (sites : List Nat) :=
  sites.foldl (fun f p =>
    materialize f [put w be d p (fetch w be (asFile f) (d.offset p) + bias)]) bytes

theorem loadArray_exact {w : Nat} {d : Layout} (safe : Safe w d) (be : Bool)
    (bias : Nat) (bytes : Array Nat) (size : bytes.size = d.size)
    (sites : List Nat) (mapped : ∀ p ∈ sites, p ∈ d.fields) :
    asFile (loadArray w be d bias bytes sites) =
      sites.foldl (relocateBytes w be d bias) (asFile bytes) := by
  induction sites generalizing bytes with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at mapped
    let a := put w be d p (fetch w be (asFile bytes) (d.offset p) + bias)
    have bound : ∀ z ∈ [a], stop z ≤ bytes.size := by
      simpa [stop, a, put, word, size] using safe.fieldFits p mapped.1
    change asFile (loadArray w be d bias (materialize bytes [a]) ps) = _
    rw [ih _ (by simp [materialize, copy_size, size]) mapped.2, materialize_exact _ _ bound]
    rfl

end Relr.FileHistory
