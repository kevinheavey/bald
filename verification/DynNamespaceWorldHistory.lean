import DynNamespaceWorldProofs

/-! The effect of an arbitrary interleaving at any operation index.
A failing or unrelated operation cannot alter the observed space. -/
namespace Relr.Dynamic.Namespace.World

variable {inv : Inventory} {id : Nat} {w u : Table inv} {cmd : Command}
    {r : Reply inv} {cmds : List Command} {log : Log inv} {i j : Nat}

def Reply.touches (r : Reply inv) (n : Nat) :=
  match r with
  | .denied _ | .localResult _ (.failed _) _ => false
  | .localResult k _ _ => k == n

theorem stable (ok : step w cmd = .ok (r,u)) (other : r.touches id = false) : u id = w id := by
  cases r with
  | denied => rw [(denied ok).1]
  | localResult k e t =>
    by_cases ne : k = id
    · subst k
      cases e <;> simp [Reply.touches] at other
      rw [failed ok]
    exact isolated ok ne

def after (w : Table inv) (xs : Log inv) : Nat → Table inv
  | 0 => w
  | n+1 => (xs[n]?.map Prod.snd).getD w

theorem length (ok : run w cmds = .ok log) : log.length = cmds.length := by
  induction cmds generalizing w log with
  | nil => cases ok; rfl
  | cons op ops ih =>
    rw [run] at ok
    obtain ⟨_,_,rs⟩ := Dir.bound ok
    obtain ⟨_,tail,eq⟩ := Dir.bound rs
    cases eq
    simp [ih tail]

private theorem cons {p : Reply inv} (bound : i ≤ log.length) :
    after w ((p,u)::log) (i+1) = after u log i := by
  cases i with
  | zero => rfl
  | succ i =>
    have lt := Nat.lt_of_succ_le bound
    simp [after,List.getElem?_eq_getElem lt]

theorem atIndex (ok : run w cmds = .ok log) (bound : i < log.length) :
    ∃ cmd r, cmds[i]? = some cmd ∧ log[i]? = some (r,after w log (i+1)) ∧
      step (after w log i) cmd = .ok (r,after w log (i+1)) := by
  induction cmds generalizing w log i with
  | nil => cases ok; simp at bound
  | cons cmd cmds ih =>
    rw [run] at ok
    obtain ⟨⟨r,t⟩,first,rs⟩ := Dir.bound ok
    obtain ⟨tail,rest,eq⟩ := Dir.bound rs
    cases eq
    cases i with
    | zero => exact ⟨cmd,r,rfl,rfl,first⟩
    | succ i =>
      have lt := Nat.lt_of_succ_lt_succ bound
      rw [cons (Nat.le_of_lt lt),cons (Nat.succ_le_of_lt lt)]
      exact ih rest lt

theorem interval (ok : run w cmds = .ok log) (ord : i ≤ j) (bound : j ≤ log.length)
    (unrelated : ∀ k, i ≤ k → k < j → ∀ item ∈ log[k]?, item.1.touches id = false) :
    after w log j id = after w log i id := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero ord]
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
    obtain ⟨_,_,_,row,h⟩ := atIndex ok (Nat.lt_of_succ_le bound)
    rw [stable h (unrelated j (by omega) (by omega) _ row)]
    exact ih (by omega) (by omega) (fun k p q => unrelated k p (by omega))

/-- Even if dlmopen has recycled the ID and the same file has the
same numerical addresses, an earlier handle generation cannot be used. -/
theorem stale {key : NameBytes} {flags : Flags} {s : Space inv id} {q : Lookup.Query}
    (created : step w (.create key flags) = .ok (.localResult id .opened s,u))
    (old : q.generation ≤ serial w id) (e : Event) (next : State s.files) :
    Namespace.step s.state (.lookup q) ≠ .ok (e,next) := by
  intro ok
  have generations := (reusable created).2.2.2.2.2
  cases (validated ok).1 with
  | lookup mapped current _ =>
    have fresh := generations _ (List.mem_of_find?_eq_some mapped)
    omega

end Relr.Dynamic.Namespace.World
