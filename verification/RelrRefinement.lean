import RelrScan

/-!
Publication over arbitrary sequences of full placements and incremental
rewrites. The physical side stores bytes. The independent reference sees
only requests and outcomes, including which attempts failed. A placement
supplies its complete site list and initial memory. A patch supplies its
mapping predicate and its space in bytes. Addresses denote independent
word slots as in RelrHistory.
-/

namespace Relr.Refinement

open History

inductive Command where
  | layout (sites : List Nat) (words : Memory) (reserved : Nat) (otherFit : Bool)
  | absent (words : Memory)
  | patch (gone : Nat → Bool) (records : List Record) (mapped : Nat → Bool) (capacity : Nat)

inductive Status where
  | published (bytes : Nat)
  | retry (hint : Nat)
  | unreadable
  | unmapped
  | tooLarge
  | missingTable
  | unsupported
  | invalid
  | unchanged
  deriving DecidableEq, Repr

structure State where
  image : Image
  present : Bool

/-- No tags is distinct from an existing table of length zero. -/
def empty (words : Memory) : State := ⟨⟨[], words⟩, false⟩

def canonicalEncoder (w : Nat) (sites : List Nat) : List Nat :=
  encode w (canonical sites)

/-- The reservation is in slots. A retry reports the size hint in bytes.
Only a successful placement changes tags, bytes or application words. -/
def place (w : Nat) (be : Bool) (enc : List Nat → List Nat)
    (i : State) (sites : List Nat) (m : Memory) (reserved : Nat) (otherFit : Bool) :
    State × Status :=
  if sites.all (fun p => p % 2 == 0 && decide (p < 256 ^ w)) then
    let data := enc sites
    if data.length ≤ reserved ∧ otherFit then
      let table := serialize w be (data ++ List.replicate (reserved - data.length) 1)
      (⟨⟨table, m⟩, true⟩, .published (w * reserved))
    else (i, .retry (w * max reserved data.length))
  else (i, .invalid)

/-- Packing is requested. Retained addresses and new records may repeat.
An incremental publication uses only the bytes it needs. -/
def rewrite (enc : List Nat → List Nat) (i : State) (gone : Nat → Bool)
    (rs : List Record) (mapped : Nat → Bool) (capacity : Nat) : State × Status :=
  let added := targets rs
  if i.present then
    match readIncremental i.image.table with
    | none => (i, .unreadable)
    | some old =>
      if added.all (fun p => decide (p < 256 ^ 8)) then
        if added.all mapped then
          let sites := old.filter (fun p => !gone p) ++ added
          let table := serialize 8 false (enc sites)
          if table.length ≤ capacity then
            (⟨⟨table, rs.foldl (write 8) i.image.words⟩, true⟩, .published table.length)
          else (i, .tooLarge)
        else (i, .unmapped)
      else (i, .invalid)
  else if added.isEmpty then (i, .unchanged) else (i, .missingTable)

def attempt (w : Nat) (be : Bool) (enc : List Nat → List Nat) (i : State) :
    Command → State × Status
  | .layout sites m n fit => place w be enc i sites m n fit
  | .absent m => (empty m, .published 0)
  | .patch gone rs mapped cap =>
    if w = 8 ∧ be = false then rewrite enc i gone rs mapped cap
    else (i, .unsupported)

def run (w : Nat) (be : Bool) (enc : List Nat → List Nat) :
    State → List Command → State × List Status
  | i, [] => (i, [])
  | i, cmd :: rest =>
    let (next, report) := attempt w be enc i cmd
    let (last, later) := run w be enc next rest
    (last, report :: later)

/-- The reference reads no table. A committed patch uses the last matching
addend per site, independently of the memory writes on the physical side. -/
def observe (w : Nat) (s : Fresh) (cmd : Command) : Status → Fresh
  | .published _ => match cmd with
    | .layout sites m _ _ => freshInitial sites m
    | .absent m => freshInitial [] m
    | .patch gone rs _ _ => freshStep w s ⟨gone, rs, 0, true⟩
  | _ => s

def reference (w : Nat) : Fresh → List Command → List Status → Fresh
  | s, cmd :: rest, report :: later => reference w (observe w s cmd report) rest later
  | s, _, _ => s

/-- A successful attempt reports exactly the new extent and yields a byte
stream. Every other outcome preserves the entire old physical state. -/
def Atomic (before : State) (result : State × Status) : Prop :=
  match result.2 with
  | .published n => result.1.image.table.length = n ∧ ∀ b ∈ result.1.image.table, b < 256
  | _ => result.1 = before

theorem atomic (w : Nat) (be : Bool) (enc : List Nat → List Nat) (i : State) (cmd : Command) :
    Atomic i (attempt w be enc i cmd) := by
  cases cmd with
  | absent => simp [attempt, Atomic, empty]
  | layout sites m n fit =>
    simp only [attempt, place]
    split
    · split
      · rename_i ok
        refine ⟨?_, validBytes _ _ _⟩
        simp only [byteSize, List.length_append, List.length_replicate, Nat.add_sub_of_le ok.1]
      · rfl
    · rfl
  | patch =>
    simp only [attempt, rewrite]
    split
    · split
      · split
        · rfl
        · split
          · split
            · split
              · exact ⟨rfl, validBytes _ _ _⟩
              · rfl
            · rfl
          · rfl
      · split <;> rfl
    · rfl

private theorem empty_agrees (w : Nat) (be : Bool) (m : Memory) :
    Agrees (wireCodec w be) (empty m).image (freshInitial [] m) := by
  have he : readWire w be [] = [] := by
    simp [readWire, readWords, decode, load]
  constructor <;> simp [empty, wireCodec, he, freshInitial]

private theorem agrees_place (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (i : State) (s : Fresh) (h : Agrees (wireCodec w be) i.image s)
    (sites : List Nat) (m : Memory) (n : Nat) (fit : Bool) :
    let r := place w be (canonicalEncoder w) i sites m n fit
    Agrees (wireCodec w be) r.1.image (observe w s (.layout sites m n fit) r.2) := by
  simp only [place]
  split
  · rename_i valid
    split
    · have ok : ∀ p ∈ canonical sites, p % 2 = 0 ∧ p < 256 ^ w := by
        simpa [List.all_eq_true, canonical_mem] using valid
      let padding := n - (canonicalEncoder w sites).length
      have decoded := wireRoundTrip w hw be (canonical sites) (canonical_sorted sites)
        (fun p hp => (ok p hp).1) (fun p hp => (ok p hp).2) padding
      change Agrees _ ⟨emit w be (canonical sites) padding, m⟩ (freshInitial sites m)
      constructor
      · simpa only [wireCodec, decoded] using canonical_sorted sites
      · simpa only [wireCodec, decoded] using (show ∀ p ∈ canonical sites, p % 2 = 0 from
          fun p hp => (ok p hp).1)
      · simpa only [wireCodec, decoded] using (show ∀ p ∈ canonical sites, p < 256 ^ w from
          fun p hp => (ok p hp).2)
      · simp [wireCodec, decoded, canonical_mem, freshInitial]
      · exact fun _ => rfl
    · exact h
  · exact h

private theorem agrees_rewrite (i : State) (s : Fresh) (h : Agrees (wireCodec 8 false) i.image s)
    (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (cap : Nat) :
    let r := rewrite (canonicalEncoder 8) i gone rs mapped cap
    Agrees (wireCodec 8 false) r.1.image (observe 8 s (.patch gone rs mapped cap) r.2) := by
  simp only [rewrite]
  split
  · split
    · exact h
    · rename_i old read
      have eq : readWire 8 false i.image.table = old := by
        rw [incrementalSpec] at read
        split at read
        · exact Option.some.inj read
        · contradiction
      subst old
      split
      · rename_i valid
        split
        · split
          · have fit : Fits (wireCodec 8 false) ⟨gone, rs, 0, true⟩ := by
              simpa [Fits, wireCodec, List.all_eq_true] using valid
            have updated := agrees_step 8 _ (wire_correct 8 (Or.inr rfl) false) h _ fit
            simpa [step, publish, wireCodec, emit, canonicalEncoder, observe] using updated
          · exact h
        · exact h
      · exact h
  · split <;> exact h

theorem agrees_attempt (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (i : State) (s : Fresh) (h : Agrees (wireCodec w be) i.image s) (cmd : Command) :
    let r := attempt w be (canonicalEncoder w) i cmd
    Agrees (wireCodec w be) r.1.image (observe w s cmd r.2) := by
  cases cmd with
  | absent m => exact empty_agrees w be m
  | layout sites m n fit => exact agrees_place w hw be i s h sites m n fit
  | patch gone rs mapped cap =>
    simp only [attempt]
    split
    · rename_i ok
      obtain ⟨rfl, rfl⟩ := ok
      exact agrees_rewrite i s h gone rs mapped cap
    · exact h

theorem agrees_run (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (cmds : List Command)
    (i : State) (s : Fresh) (h : Agrees (wireCodec w be) i.image s) :
    let r := run w be (canonicalEncoder w) i cmds
    Agrees (wireCodec w be) r.1.image (reference w s cmds r.2) := by
  induction cmds generalizing i s with
  | nil => exact h
  | cons cmd cmds ih =>
    simp only [run, reference]
    exact ih _ _ (agrees_attempt w hw be i s h cmd)

/-- Erasing a failed attempt leaves even the later outcomes unchanged. -/
theorem discard (w : Nat) (be : Bool) (enc : List Nat → List Nat) (i : State)
    (cmd : Command) (rest : List Command)
    (failed : ∀ n, (attempt w be enc i cmd).2 ≠ .published n) :
    run w be enc i (cmd :: rest) =
      ((run w be enc i rest).1, (attempt w be enc i cmd).2 :: (run w be enc i rest).2) := by
  have h := atomic w be enc i cmd
  have same : (attempt w be enc i cmd).1 = i := by
    unfold Atomic at h
    split at h
    · rename_i n eq
      exact False.elim (failed n eq)
    · exact h
  simp only [run, same]

private theorem retry_canonical (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (i : State) (xs ys : List Nat) (same : ∀ p, p ∈ xs ↔ p ∈ ys)
    (m m' : Memory) (reserved hint : Nat) (ok : Bool)
    (retry : (place w be (canonicalEncoder w) i xs m reserved ok).2 = .retry hint) :
    (place w be (canonicalEncoder w) i ys m' (hint / w) true).2 = .published hint := by
  have bound : 0 < w := by omega
  simp only [place] at retry
  split at retry
  · rename_i valid
    split at retry
    · contradiction
    · simp only [Status.retry.injEq] at retry
      subst hint
      have valid' : ys.all (fun p => p % 2 == 0 && decide (p < 256 ^ w)) = true := by
        simpa only [List.all_eq_true, same] using valid
      have eq : canonicalEncoder w xs = canonicalEncoder w ys :=
        congrArg (encode w) (canonical_ext same)
      simp [place, valid', Nat.mul_div_cancel_left _ bound, eq, Nat.le_max_right]
  · contradiction

/-- Eligibility is defined without running the checked decoder, materialising
a replacement byte stream or consulting the outcome of the attempt. -/
def canPatch (i : State) (gone : Nat → Bool) (rs : List Record)
    (mapped : Nat → Bool) (capacity : Nat) : Prop :=
  let bytes := i.image.table
  let kept := (readWire 8 false bytes).filter (fun p => !gone p)
  i.present = true ∧ bytes.length % 8 = 0 ∧
  readable none (readWords 8 false (bytes.length / 8) bytes) = true ∧
  (∀ p ∈ targets rs, p < 256 ^ 8 ∧ mapped p = true) ∧
  8 * (canonicalEncoder 8 (kept ++ targets rs)).length ≤ capacity

private theorem patch_canonical (i : State) (gone : Nat → Bool) (rs : List Record)
    (mapped : Nat → Bool) (cap : Nat) :
    (∃ n, (rewrite (canonicalEncoder 8) i gone rs mapped cap).2 = .published n) ↔
      canPatch i gone rs mapped cap := by
  simp only [rewrite, incrementalSpec, canPatch]
  split
  · rename_i present
    by_cases ok : i.image.table.length % 8 = 0 ∧
        readable none (readWords 8 false (i.image.table.length / 8) i.image.table) = true
    · simp only [ite_eq_left ok, List.all_eq_true, decide_eq_true_eq, byteSize]
      split
      · rename_i bound
        split
        · rename_i mappedAll
          have good : ∀ p ∈ targets rs, p < 256 ^ 8 ∧ mapped p = true :=
            fun p hp => ⟨bound p hp, mappedAll p hp⟩
          simp only [present, ok.1, ok.2, true_and]
          split <;> rename_i size <;> simp [size]
          exact good
        · rename_i unmapped
          simp [present, ok.1, ok.2]
          intro h
          exact False.elim (unmapped (fun p hp => (h p hp).2))
      · rename_i invalid
        simp [present, ok.1, ok.2]
        intro h
        exact False.elim (invalid (fun p hp => (h p hp).1))
    · simp [ite_eq_right ok, present]
      intro ha hb
      exact False.elim (ok ⟨ha, hb⟩)
  · rename_i absent
    split <;> simp [absent]

def sorted (xs : List Nat) := xs.mergeSort (fun a b => decide (a ≤ b))

private theorem sorted_valid (xs : List Nat) : (sorted xs).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) xs
  simpa [sorted] using h

private theorem sorted_canonical (xs : List Nat) : canonical (sorted xs) = canonical xs :=
  canonical_ext (by intro x; simp [sorted])

private theorem expand_bound (n c bits : Nat) :
    ∀ x ∈ expand 8 n c bits, x < c + n * 8 := by
  induction n generalizing c bits with
  | zero => simp [expand]
  | succ n ih =>
    intro x hx
    rw [expand] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := ih _ _ x hx
        omega
    · have := ih _ _ x hx
      omega

/-- Even a malformed old table cannot send an out-of-range site into the
encoder. Each accepted word checked the exclusive end of its window. -/
private theorem readable_bound (words : List Nat) (cur : Option Nat)
    (ok : readable cur words = true) : ∀ p ∈ load 8 (cur.getD 0) words, p < 2 ^ 64 := by
  induction words generalizing cur with
  | nil => simp [load]
  | cons word words ih =>
    by_cases direct : word % 2 = 0
    · simp [readable, direct] at ok
      simp only [load, ite_eq_left direct, List.forall_mem_cons]
      exact ⟨by omega, ih _ ok.2⟩
    · cases cur with
      | none => simp [readable, direct] at ok
      | some base =>
        simp [readable, direct] at ok
        simp only [load, ite_eq_right direct, Option.getD_some]
        intro x hx
        rcases List.mem_append.mp hx with hp | hp
        · have lt := expand_bound _ _ _ x hp
          simp only [slots] at lt
          omega
        · exact ih _ ok.2 x hp

theorem incremental_bound (bytes sites : List Nat) (ok : readIncremental bytes = some sites) :
    ∀ p ∈ sites, p < 2 ^ 64 := by
  rw [incrementalSpec] at ok
  split at ok
  · rename_i accepted
    rw [← Option.some.inj ok]
    exact readable_bound _ _ accepted.2
  · contradiction

/-- No enumeration of malformed encodings is needed. The attempted rewrite
calls its encoder only after checking the old cursor and the new targets. -/
private theorem rewrite_ext (f g : List Nat → List Nat)
    (eq : ∀ xs, (∀ p ∈ xs, p < 2 ^ 64) → f xs = g xs)
    (i : State) (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (cap : Nat) :
    rewrite f i gone rs mapped cap = rewrite g i gone rs mapped cap := by
  simp only [rewrite]
  cases old : readIncremental i.image.table with
  | none => rfl
  | some decoded =>
    by_cases valid : (targets rs).all (fun p => decide (p < 256 ^ 8)) = true
    · have bound : ∀ x ∈ targets rs, x < 2 ^ 64 := by
        simpa [List.all_eq_true] using valid
      have fit : ∀ x ∈ decoded.filter (fun p => !gone p) ++ targets rs, x < 2 ^ 64 := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact incremental_bound _ _ old x (List.mem_filter.mp h).1
        · exact bound x h
      simp only [eq _ fit]
    · simp only [ite_eq_right valid]

private theorem place_ext (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (f g : List Nat → List Nat) (eq : ∀ xs, (∀ p ∈ xs, p < 2 ^ 64) → f xs = g xs)
    (i : State) (sites : List Nat) (m : Memory) (reserved : Nat) (otherFit : Bool) :
    place w be f i sites m reserved otherFit = place w be g i sites m reserved otherFit := by
  by_cases valid : sites.all (fun p => p % 2 == 0 && decide (p < 256 ^ w)) = true
  · have limit : 256 ^ w ≤ 2 ^ 64 := by rcases hw with rfl | rfl <;> decide
    have fit : ∀ p ∈ sites, p < 2 ^ 64 := by
      intro p hp
      have h := List.all_eq_true.mp valid p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.lt_of_lt_of_le h.2 limit
    simp only [place, eq sites fit]
  · simp only [place, ite_eq_right valid]

/-- The wrapped-cursor scan sees the sorted input with duplicate multiplicity intact. -/
def production (w : Nat) (xs : List Nat) : List Nat := machineEncode w (sorted xs)

theorem production_eq (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (hf : ∀ p ∈ xs, p < 2 ^ 64) : production w xs = canonicalEncoder w xs := by
  have sortedFit : ∀ p ∈ sorted xs, p < 2 ^ 64 := by simpa [sorted] using hf
  rw [production, machineEncode_eq w hw _ (sorted_valid xs) sortedFit, sorted_canonical, canonicalEncoder]

theorem attempt_eq (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (i : State) (cmd : Command) :
    attempt w be (production w) i cmd = attempt w be (canonicalEncoder w) i cmd := by
  cases cmd with
  | absent => rfl
  | layout sites m n fit => exact place_ext w hw be _ _ (production_eq w hw) i sites m n fit
  | patch gone rs mapped cap =>
    simp only [attempt, rewrite_ext _ _ (production_eq w hw) i gone rs mapped cap]

/-- Byte-for-byte agreement, including padding, checks against the previous
image, rejection reasons and reservation hints. The starting image need
not be readable. This also applies to every prefix of a history. -/
theorem history_exact (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (i : State) (cmds : List Command) :
    run w be (production w) i cmds = run w be (canonicalEncoder w) i cmds := by
  induction cmds generalizing i with
  | nil => rfl
  | cons cmd cmds ih => simp only [run, attempt_eq w hw, ih]

/-- Any retry can reuse its size hint once other sizes fit and the set of
sites is unchanged. Order, multiplicities and memory contents may change. -/
theorem retry_fits (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (i : State) (xs ys : List Nat) (same : ∀ p, p ∈ xs ↔ p ∈ ys)
    (m m' : Memory) (reserved hint : Nat) (ok : Bool)
    (retry : (attempt w be (production w) i (.layout xs m reserved ok)).2 = .retry hint) :
    (attempt w be (production w) i (.layout ys m' (hint / w) true)).2 = .published hint := by
  rw [attempt_eq w hw] at retry ⊢
  exact retry_canonical w hw be i xs ys same m m' reserved hint ok retry

theorem patch_commits_iff (i : State) (gone : Nat → Bool) (rs : List Record)
    (mapped : Nat → Bool) (cap : Nat) :
    (∃ n, (attempt 8 false (production 8) i (.patch gone rs mapped cap)).2 = .published n) ↔
      canPatch i gone rs mapped cap := by
  simp only [attempt_eq 8 (Or.inr rfl)]
  exact patch_canonical i gone rs mapped cap

/-- Every final application word and visit count agrees with replaying
only successful requests in a reference with no codec. There are no
validity hypotheses on the commands, sizes or mapping predicates. -/
theorem history_loader (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (m : Memory) (cmds : List Command) (bias : Nat) :
    let r := run w be (production w) (empty m) cmds
    let s := reference w (freshInitial [] m) cmds r.2
    loader w bias (wireCodec w be) r.1.image = freshLoader w bias s ∧
      ∀ p, (readWire w be r.1.image.table).count p = if s.live p then 1 else 0 := by
  rw [history_exact w hw]
  exact agrees_load w bias (agrees_run w hw be cmds _ _ (empty_agrees w be m))

end Relr.Refinement
