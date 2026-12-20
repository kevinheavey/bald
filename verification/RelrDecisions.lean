import RelrRefinement

/-!
Predict the entire publication log from logical sites, without feeding
back a physical byte stream or the outcomes of physical attempts. The
logical machine uses the canonical slot codec to count words and predict
cursor overflow. It uses a pointwise last-record lookup for addends.
-/
namespace Relr.Decisions

open History Refinement

structure Plan where
  sites : List Nat
  padding : Nat
  words : Memory
  present : Bool

def initialPlan (m : Memory) : Plan := ⟨[], 0, m, false⟩

def entries (w : Nat) (s : Plan) :=
  canonicalEncoder w s.sites ++ List.replicate s.padding 1

/-- Used only to compare the two machines. The predictor never calls render. -/
def render (w : Nat) (be : Bool) (s : Plan) : State :=
  ⟨⟨serialize w be (entries w s), s.words⟩, s.present⟩

def Valid (w : Nat) (s : Plan) : Prop :=
  ∀ p ∈ s.sites, p % 2 = 0 ∧ p < 256 ^ w

def placement (w : Nat) (s : Plan) (xs : List Nat) (m : Memory) (n : Nat)
    (other : Bool) : Plan × Status :=
  let count := (encode w (canonical xs)).length
  if xs.all (fun p => p % 2 == 0 && decide (p < 256 ^ w)) then
    if count ≤ n ∧ other then (⟨xs, n - count, m, true⟩, .published (w * n))
    else (s, .retry (w * max n count))
  else (s, .invalid)

def patch (s : Plan) (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool)
    (capacity : Nat) : Plan × Status :=
  let added := targets rs
  if s.present then
    if readable none (entries 8 s) then
      if added.all (fun p => decide (p < 256 ^ 8)) then
        if added.all mapped then
          let xs := (canonical s.sites).filter (fun p => !gone p) ++ added
          let count := (encode 8 (canonical xs)).length
          if count ≤ capacity / 8 then
            let words := fun p => (latest 8 p rs).getD (s.words p)
            (⟨xs, 0, words, true⟩, .published (8 * count))
          else (s, .tooLarge)
        else (s, .unmapped)
      else (s, .invalid)
    else (s, .unreadable)
  else if added.isEmpty then (s, .unchanged) else (s, .missingTable)

def predict (w : Nat) (be : Bool) (s : Plan) : Command → Plan × Status
  | .layout xs m n fit => placement w s xs m n fit
  | .absent m => (initialPlan m, .published 0)
  | .patch gone rs mapped cap =>
    if w = 8 ∧ be = false then patch s gone rs mapped cap else (s, .unsupported)

def forecast (w : Nat) (be : Bool) : Plan → List Command → Plan × List Status
  | s, [] => (s, [])
  | s, cmd :: cmds =>
    let (next, status) := predict w be s cmd
    let later := forecast w be next cmds
    (later.1, status :: later.2)

/-- The checked decoder's previous input agrees with the logical sites
precisely when the literal and bitmap windows, including all padding,
have representable exclusive ends. This includes an empty table. -/
theorem checked_read (s : Plan) (h : Valid 8 s) :
    readIncremental (render 8 false s).image.table =
      if readable none (entries 8 s) then some (canonical s.sites) else none := by
  let xs := canonical s.sites
  have bounds : ∀ p ∈ xs, p % 2 = 0 ∧ p < 256 ^ 8 :=
    fun p hp => h p ((canonical_mem p _).mp hp)
  have fit : ∀ x ∈ entries 8 s, x < 256 ^ 8 := by
    intro x hx
    rcases List.mem_append.mp hx with site | pad
    · exact (packBounds 8 (Or.inr rfl) xs.length none xs
        (fun p hp => (bounds p hp).2)).2 x site
    · rw [(List.mem_replicate.mp pad).2]
      decide
  have decoded : readWire 8 false (render 8 false s).image.table = xs :=
    wireRoundTrip 8 (Or.inr rfl) false xs (canonical_sorted s.sites)
      (fun p hp => (bounds p hp).1) (fun p hp => (bounds p hp).2) s.padding
  rw [incrementalSpec, decoded]
  simp [render, byteSize, Nat.mul_div_cancel_left _ (by decide : 0 < 8),
    readSerialized 8 false (entries 8 s) fit, xs]

private def Matches (w : Nat) (be : Bool) (actual : State × Status)
    (expected : Plan × Status) : Prop :=
  actual = (render w be expected.1, expected.2) ∧ Valid w expected.1

private theorem layout_step (w : Nat) (be : Bool) (s : Plan) (h : Valid w s)
    (xs : List Nat) (m : Memory) (n : Nat) (other : Bool) :
    Matches w be (place w be (canonicalEncoder w) (render w be s) xs m n other)
      (placement w s xs m n other) := by
  simp only [place, placement, canonicalEncoder]
  split
  · rename_i ok
    by_cases fit : (encode w (canonical xs)).length ≤ n ∧ other = true <;>
      simp only [fit, ite_false]
    · exact ⟨rfl, by simpa [Valid, List.all_eq_true] using ok⟩
    · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩

private theorem replacement_valid (s : Plan) (h : Valid 8 s)
    (gone : Nat → Bool) (rs : List Record)
    (ok : (targets rs).all (fun p => decide (p < 256 ^ 8)) = true) :
    ∀ p ∈ (canonical s.sites).filter (fun p => !gone p) ++ targets rs,
      p % 2 = 0 ∧ p < 256 ^ 8 := by
  intro p hp
  rcases List.mem_append.mp hp with old | added
  · exact h p ((canonical_mem p s.sites).mp (List.mem_filter.mp old).1)
  · refine ⟨?_, of_decide_eq_true (List.all_eq_true.mp ok p added)⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp added
    have packedSite := (List.mem_filter.mp hr).2
    simp [packed] at packedSite
    exact packedSite.2

private theorem patch_step (s : Plan) (h : Valid 8 s)
    (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (cap : Nat) :
    Matches 8 false (rewrite (canonicalEncoder 8) (render 8 false s) gone rs mapped cap)
      (patch s gone rs mapped cap) := by
  have present : (render 8 false s).present = s.present := rfl
  have words : (render 8 false s).image.words = s.words := rfl
  have size : ∀ count, 8 * count ≤ cap ↔ count ≤ cap / 8 := by intro count; omega
  simp only [rewrite, patch, present, checked_read s h, words]
  split
  · cases readable none (entries 8 s) with
    | false => exact ⟨rfl, h⟩
    | true =>
      simp only [ite_true, canonicalEncoder, byteSize, size]
      split
      · rename_i ok
        split
        · split
          · have memory : rs.foldl (write 8) s.words =
                fun p => (latest 8 p rs).getD (s.words p) :=
              funext (fun p => writes_latest 8 p rs s.words)
            refine ⟨?_, replacement_valid s h gone rs ok⟩
            simp [render, entries, canonicalEncoder, memory]
          · exact ⟨rfl, h⟩
        · exact ⟨rfl, h⟩
      · exact ⟨rfl, h⟩
  · split <;> exact ⟨rfl, h⟩

private theorem attempt_step (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (s : Plan)
    (h : Valid w s) (cmd : Command) :
    Matches w be (attempt w be (production w) (render w be s) cmd) (predict w be s cmd) := by
  rw [attempt_eq w hw]
  cases cmd with
  | layout xs m n fit => exact layout_step w be s h xs m n fit
  | absent m => exact ⟨rfl, by simp [predict, Valid, initialPlan]⟩
  | patch gone rs mapped cap =>
    simp only [attempt, predict]
    split
    · rename_i ok
      obtain ⟨rfl, rfl⟩ := ok
      exact patch_step s h gone rs mapped cap
    · exact ⟨rfl, h⟩

/-- The predictor produces exactly one independent outcome per command. -/
theorem forecast_length (w : Nat) (be : Bool) (s : Plan) (cmds : List Command) :
    (forecast w be s cmds).2.length = cmds.length := by
  induction cmds generalizing s with
  | nil => rfl
  | cons cmd cmds ih => simp [forecast, ih]

/-- Starting at any valid checkpoint, the predictor determines every
decision, final tag presence, exact byte stream and application word. -/
theorem checkpoint (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (s : Plan) (h : Valid w s) (cmds : List Command) :
    let r := forecast w be s cmds
    run w be (production w) (render w be s) cmds = (render w be r.1, r.2) ∧ Valid w r.1 := by
  induction cmds generalizing s with
  | nil => exact ⟨rfl, h⟩
  | cons cmd cmds ih =>
    obtain ⟨step, valid⟩ := attempt_step w hw be s h cmd
    obtain ⟨later, last⟩ := ih _ valid
    simp only [run, forecast, step, later]
    exact ⟨trivial, last⟩

private theorem rendered_agrees (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (s : Plan)
    (h : Valid w s) :
    Agrees (wireCodec w be) (render w be s).image (freshInitial s.sites s.words) := by
  have ok : ∀ p ∈ canonical s.sites, p % 2 = 0 ∧ p < 256 ^ w :=
    fun p hp => h p ((canonical_mem p _).mp hp)
  have decoded : (wireCodec w be).read (render w be s).image.table = canonical s.sites :=
    wireRoundTrip w hw be _ (canonical_sorted s.sites)
      (fun p hp => (ok p hp).1) (fun p hp => (ok p hp).2) s.padding
  constructor
  · rw [decoded]
    exact canonical_sorted s.sites
  · rw [decoded]
    exact fun p hp => (ok p hp).1
  · rw [decoded]
    exact fun p hp => (ok p hp).2
  · simp [decoded, canonical_mem, freshInitial]
  · exact fun _ => rfl

/-- A valid checkpoint may have any amount of padding, including enough
to make a subsequent incremental read fail. Final memory and visit counts
still match the predicted sites and addends at every address. -/
theorem checkpoint_loader (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (s : Plan) (h : Valid w s) (cmds : List Command) (bias : Nat) :
    let actual := run w be (production w) (render w be s) cmds
    let expected := (forecast w be s cmds).1
    loader w bias (wireCodec w be) actual.1.image =
      freshLoader w bias (freshInitial expected.sites expected.words) ∧
      ∀ p, (readWire w be actual.1.image.table).count p = if p ∈ expected.sites then 1 else 0 := by
  obtain ⟨eq, valid⟩ := checkpoint w hw be s h cmds
  rw [eq]
  have observed := agrees_load w bias (rendered_agrees w hw be _ valid)
  simpa only [wireCodec, freshInitial, decide_eq_true_eq] using observed

/-- The complete result can be recovered from the requests alone. -/
theorem history_exact (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (m : Memory) (cmds : List Command) :
    let predicted := forecast w be (initialPlan m) cmds
    run w be (production w) (empty m) cmds = (render w be predicted.1, predicted.2) :=
  (checkpoint w hw be (initialPlan m) (by simp [Valid, initialPlan]) cmds).1

/-- The pointwise reference can use the independently predicted log.
Neither the physical bytes nor physical decisions are inputs to it. -/
theorem history_loader (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool)
    (m : Memory) (cmds : List Command) (bias : Nat) :
    let actual := run w be (production w) (empty m) cmds
    let predicted := forecast w be (initialPlan m) cmds
    let fresh := reference w (freshInitial [] m) cmds predicted.2
    actual.2 = predicted.2 ∧ actual.2.length = cmds.length ∧
      loader w bias (wireCodec w be) actual.1.image = freshLoader w bias fresh ∧
      ∀ p, (readWire w be actual.1.image.table).count p = if fresh.live p then 1 else 0 := by
  have result := Refinement.history_loader w hw be m cmds bias
  rw [history_exact w hw be] at result ⊢
  exact ⟨rfl, forecast_length w be (initialPlan m) cmds, result⟩

end Relr.Decisions
