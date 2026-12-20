import RelrDecisions

/-!
How many layouts can a changing RELR table force? Addresses, multiplicity,
values and even the number of distinct sites may change arbitrarily at
every retry. Other reasons to refuse a layout are counted separately.
-/
namespace Relr.Convergence
open History Refinement

structure Placement where
  sites : List Nat
  words : Memory
  otherFit : Bool

def size (w : Nat) (p : Placement) := (canonicalEncoder w p.sites).length

def Valid (w cap : Nat) (p : Placement) :=
  (canonical p.sites).length ≤ cap ∧ ∀ x ∈ p.sites, x % 2 = 0 ∧ x < 256 ^ w

def fits (w slots : Nat) (p : Placement) := decide (size w p ≤ slots) && p.otherFit

def cmd (slots : Nat) (p : Placement) : Command := .layout p.sites p.words slots p.otherFit

/-- Only the prefix through the first ready pass actually runs. The
reservation is carried in slots. Status.retry below uses bytes. -/
def requests (w slots : Nat) : List Placement → List Command
  | [] => []
  | p :: ps => cmd slots p :: (if fits w slots p then []
    else requests w (max slots (size w p)) ps)

def reports (w slots : Nat) : List Placement → List Status
  | [] => []
  | p :: ps => if fits w slots p then [.published (w * slots)]
    else .retry (w * max slots (size w p)) :: reports w (max slots (size w p)) ps

def winner (w slots : Nat) : List Placement → Option (Nat × Placement)
  | [] => none
  | p :: ps => if fits w slots p then some (slots, p)
    else winner w (max slots (size w p)) ps

def final (w : Nat) (be : Bool) (i : State) : Option (Nat × Placement) → State
  | none => i
  | some (n,p) =>
    ⟨⟨emit w be (canonical p.sites) (n - size w p), p.words⟩, true⟩

theorem bounded (w : Nat) (hw : w = 4 ∨ w = 8) {cap : Nat} (p : Placement)
    (valid : Valid w cap p) : size w p ≤ cap :=
  Nat.le_trans (reservation w hw _ (fun x hx => (valid.2 x ((canonical_mem _ _).mp hx)).2)) valid.1

/-- An exhausted prefix can include at most one RELR-only refusal per
remaining slot. The bound does not require the sets to grow monotonically. -/
theorem exhausted (w : Nat) (hw : w = 4 ∨ w = 8) (cap slots : Nat) (ps : List Placement)
    (valid : ∀ p ∈ ps, Valid w cap p) (lost : winner w slots ps = none) :
    ps.length ≤ cap - slots + (ps.filter (fun p => !p.otherFit)).length := by
  induction ps generalizing slots with
  | nil => simp
  | cons p ps ih =>
    rw [List.forall_mem_cons] at valid
    have limit := bounded w hw p valid.1
    rw [winner] at lost
    split at lost
    · contradiction
    · rename_i fail
      have count := ih _ valid.2 lost
      simp only [List.length_cons, List.filter_cons]
      cases h : p.otherFit <;> simp [h, fits] at fail ⊢ <;> omega

theorem settles (w : Nat) (hw : w = 4 ∨ w = 8) (cap slots : Nat) (ps : List Placement)
    (valid : ∀ p ∈ ps, Valid w cap p)
    (budget : cap - slots + (ps.filter (fun p => !p.otherFit)).length < ps.length) :
    ∃ result, winner w slots ps = some result := by
  cases h : winner w slots ps with
  | none => exact False.elim (Nat.not_lt_of_ge (exhausted w hw cap slots ps valid h) budget)
  | some r => exact ⟨r, rfl⟩

/-- Exact byte log and final state, including no publication if every
candidate is refused. The production-style paired scan is used in run. -/
theorem execution (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (i : State)
    (cap slots : Nat) (ps : List Placement) (valid : ∀ p ∈ ps, Valid w cap p) :
    run w be (production w) i (requests w slots ps) =
      (final w be i (winner w slots ps), reports w slots ps) := by
  rw [Refinement.history_exact w hw]
  induction ps generalizing slots with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at valid
    have ok : p.sites.all (fun x => x % 2 == 0 && decide (x < 256 ^ w)) := by
      simpa [List.all_eq_true] using valid.1.2
    have test : fits w slots p ↔ (canonicalEncoder w p.sites).length ≤ slots ∧ p.otherFit := by
      rw [fits, Bool.and_eq_true]
      exact and_congr decide_eq_true_iff Iff.rfl
    by_cases yes : fits w slots p
    · simp only [requests, winner, reports, ite_eq_left yes, run, cmd, attempt, place, ite_eq_left ok,
        ite_eq_left (test.mp yes)]
      rfl
    · simp only [requests, winner, reports, ite_eq_right yes, run, cmd, attempt, place, ite_eq_left ok,
        ite_eq_right (mt test.mpr yes), ih _ valid.2]
      rfl

theorem winner_valid (w cap slots : Nat) (ps : List Placement)
    (valid : ∀ p ∈ ps, Valid w cap p) {k : Nat} {q : Placement}
    (chosen : winner w slots ps = some (k,q)) :
    q ∈ ps ∧ Valid w cap q ∧ size w q ≤ k ∧ q.otherFit := by
  induction ps generalizing slots with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.forall_mem_cons] at valid
    rw [winner] at chosen
    split at chosen
    · rename_i ok
      cases chosen
      exact ⟨by simp, valid.1, by simpa [fits] using ok⟩
    · obtain ⟨mem, rest⟩ := ih _ valid.2 chosen
      exact ⟨List.mem_cons_of_mem _ mem, rest⟩

/-- A sufficient finite pass budget buys a specific ready placement.
Even when the final size ties an earlier pass, only that placement's
bytes, memory and loader visits are observable. -/
theorem settled_loader (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (i : State)
    (cap slots : Nat) (ps : List Placement) (valid : ∀ p ∈ ps, Valid w cap p)
    (budget : cap - slots + (ps.filter (fun p => !p.otherFit)).length < ps.length) :
    let result := run w be (production w) i (requests w slots ps)
    ∃ n p, winner w slots ps = some (n,p) ∧ p ∈ ps ∧ p.otherFit ∧
      result.1.present ∧ result.1.image.table.length = w*n ∧
      result.2 = reports w slots ps ∧
      (∀ bias, loader w bias (wireCodec w be) result.1.image =
        freshLoader w bias (freshInitial p.sites p.words)) ∧
      ∀ q, (readWire w be result.1.image.table).count q = if q ∈ p.sites then 1 else 0 := by
  obtain ⟨⟨n,p⟩, chosen⟩ := settles w hw cap slots ps valid budget
  obtain ⟨mem, vp, fit, other⟩ := winner_valid w cap slots ps valid chosen
  have boundedSites : ∀ q ∈ canonical p.sites, q % 2 = 0 ∧ q < 256 ^ w :=
    fun q h => vp.2 q ((canonical_mem _ _).mp h)
  have bytes := settled w hw be _ (canonical_sorted p.sites)
    (fun q h => (boundedSites q h).1) (fun q h => (boundedSites q h).2) n fit
  let img := (final w be i (some (n,p))).image
  have back : (wireCodec w be).read img.table = canonical p.sites := bytes.2.2
  have correct : Agrees (wireCodec w be) img (freshInitial p.sites p.words) := by
    constructor
    · rw [back]
      exact canonical_sorted _
    · rw [back]
      exact fun q h => (boundedSites q h).1
    · rw [back]
      exact fun q h => (boundedSites q h).2
    · simp [back, freshInitial, canonical_mem]
    · exact fun _ => rfl
  rw [execution w hw be i cap slots ps valid, chosen]
  refine ⟨n,p,rfl,mem,other,rfl,bytes.1,rfl,fun bias => (agrees_load w bias correct).1,?_⟩
  simpa only [wireCodec, freshInitial, decide_eq_true_eq] using (agrees_load w 0 correct).2

end Relr.Convergence
