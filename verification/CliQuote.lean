import CliGroups

/-! Deciding response-file syntax before reading any response file.
Use the last valid visible request. Assume separate forms own a value,
even if that value is invalid. COFF accepts only the double-dash joined
form. The initial mode can be undecided on a non-Windows host. -/
open CliGroups
namespace CliQuote

def candidate (w : String) : Bool :=
  ["--rsp-quoting", "-rsp-quoting", "--rsp-quoting=posix", "-rsp-quoting=posix",
    "--rsp-quoting=windows", "-rsp-quoting=windows"].contains w

def fromValue : Option String → Option Bool
  | none => none
  | some s => if s = "posix" then some false else if s = "windows" then some true else none

def request (coff : Bool) (g : Group) : Option Bool :=
  if g.head = "--rsp-quoting=posix" then some false
  else if g.head = "--rsp-quoting=windows" then some true
  else if coff then none
  else if g.head = "-rsp-quoting=posix" then some false
  else if g.head = "-rsp-quoting=windows" then some true
  else if g.head = "--rsp-quoting" ∨ g.head = "-rsp-quoting" then
    fromValue g.values.head?
  else none

def latest (coff : Bool) (groups : List Group) :=
  (groups.filterMap (request coff)).getLast?

theorem cons (coff : Bool) (g : Group) (gs : List Group) :
    latest coff (g :: gs) = (latest coff gs).or (request coff g) := by
  unfold latest
  rw [List.filterMap_cons]
  cases request coff g <;> cases gs.filterMap (request coff) <;> rfl

theorem silent (coff : Bool) (g : Group) (no : candidate g.head = false) :
    request coff g = none := by
  simp [candidate] at no
  simp [request, no.1, no.2.1, no.2.2.1, no.2.2.2.1, no.2.2.2.2.1, no.2.2.2.2.2]

def setting (coff : Bool) (width : Arity) (ws : List String) :=
  latest coff (split width ws).options

theorem step (coff : Bool) (width : Arity) (w : String) (ws : List String) (head : w ≠ "--") :
    setting coff width (w :: ws) =
      let n := width w ws.head?
      (setting coff width (ws.drop n)).or (request coff ⟨w, ws.take n⟩) := by
  unfold setting
  rw [split, ite_eq_right head]
  exact cons _ _ _

theorem quiet (coff : Bool) (width : Arity) (ws : List String)
    (no : ∀ x ∈ ws, candidate x = false) : setting coff width ws = none := by
  cases hw : ws with
  | nil => simp [setting, split, latest]
  | cons w xs =>
    rw [hw] at no
    by_cases last : w = "--"
    · simp [last, setting, split, latest]
    · rw [step coff width w xs last]
      dsimp only
      rw [silent _ _ (no w (by simp)), quiet coff width (xs.drop (width w xs.head?))
        (fun x h => no x (List.mem_cons_of_mem _ (List.mem_of_mem_drop h)))]
      rfl
termination_by ws.length
decreasing_by simp [hw]; omega

/-- The Rust early pass stops one word past the last possible control.
That extra word suffices for every lookahead and separate quoting value,
even for a head with many operands or a truncated group. -/
theorem through (coff : Bool) (width : Arity) (ws : List String) (k : Nat)
    (no : ∀ x ∈ ws.drop k, candidate x = false) :
    setting coff width (ws.take (k + 1)) = setting coff width ws := by
  cases hw : ws with
  | nil => rfl
  | cons w xs =>
    rw [hw] at no
    cases k with
    | zero =>
      rw [quiet coff width _ (fun x h => no x (by simpa using List.mem_of_mem_take h)),
        quiet coff width _ (by simpa using no)]
    | succ k =>
      simp only [List.take_succ_cons]
      by_cases last : w = "--"
      · simp [last, setting, split]
      rw [step _ _ _ _ last, step _ _ _ _ last]
      have peek : (xs.take (k+1)).head? = xs.head? := by cases xs <;> rfl
      have same (n : Nat) : request coff ⟨w, (xs.take (k+1)).take n⟩ =
          request coff ⟨w, xs.take n⟩ := by
        cases xs <;> cases n <;> rfl
      simp only [peek, same, List.drop_take]
      let n := width w xs.head?
      have tail : ∀ x ∈ xs.drop k, candidate x = false := by simpa using no
      by_cases small : n ≤ k
      · have agree := through coff width (xs.drop n) (k-n)
          (by rw [List.drop_drop, Nat.add_sub_of_le small]; exact tail)
        rw [show k-n+1 = k+1-n by omega] at agree
        rw [agree]
      · have clean : ∀ x ∈ xs.drop n, candidate x = false := by
          intro x mem
          apply tail x
          apply List.mem_of_mem_drop (i := n-k)
          rwa [List.drop_drop, Nat.add_sub_of_le (by omega)]
        rw [quiet coff width _ (fun x h => clean x (List.mem_of_mem_take h)), quiet coff width _ clean]
termination_by ws.length
decreasing_by simp [hw]; omega

/-- Position just after the final candidate, or zero if none exists.
MSVC or environment controls can extend the prefix. -/
def limit (extra : String → Bool) (ws : List String) : Nat :=
  ws.length - ws.reverse.findIdx (fun w => candidate w || extra w)

theorem suffix (extra : String → Bool) (ws : List String) :
    ∀ w ∈ ws.drop (limit extra ws), candidate w = false := by
  intro w mem
  have seen : w ∈ ws.reverse.take (ws.reverse.findIdx fun x => candidate x || extra x) := by
    rw [List.take_reverse, List.mem_reverse]
    exact mem
  have clean := List.false_of_mem_take_findIdx seen
  exact (Bool.or_eq_false_iff.mp clean).1

inductive SyntaxMode where
  | posix | windows | undecided
  deriving DecidableEq, Repr

def initial (hostWindows msvc explicit gnu : Bool) (asked : Option Bool) : SyntaxMode × Bool :=
  let windows := hostWindows || msvc
  let mode :=
    match asked with
    | some b => if b then SyntaxMode.windows else .posix
    | none => if windows then .windows else if explicit then .posix else .undecided
  (mode, gnu && !windows && mode != .windows)

theorem explicit_wins (hostWindows msvc explicit gnu b : Bool) :
    (initial hostWindows msvc explicit gnu (some b)).1 = if b then .windows else .posix := rfl

theorem exclusive (hostWindows msvc explicit gnu : Bool) (requested : Option Bool)
    (active : (initial hostWindows msvc explicit gnu requested).2) :
    gnu ∧ ¬hostWindows ∧ ¬msvc ∧ (initial hostWindows msvc explicit gnu requested).1 ≠ .windows := by
  simp [initial] at active ⊢
  exact ⟨active.1.1, active.1.2.1, active.1.2.2, active.2⟩

end CliQuote
