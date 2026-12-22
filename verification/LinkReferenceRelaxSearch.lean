/-! Finite search shared by instruction widths and direct GOT references.
Each row lists the choices at one site. A none entry retains its input
form. Visit shorter forms first, carrying the best complete layout seen
so far. Only the current path and winner need to be retained. -/
namespace LinkReference.RelaxSearch

abbrev Score := Int × Nat

def covers (a b : Score) : Bool :=
  a.1 > b.1 || (a.1 == b.1 && a.2 ≥ b.2)

variable {α β : Type}

def add (o : Option α) (acc : List α) : List α :=
  match o with
  | none => acc
  | some a => a :: acc

inductive Plan (options : α → List (Option α)) : List α → List α → List α → Prop where
  | leaf {acc} : Plan options [] acc acc
  | step {o row rows acc result} :
      o ∈ options row → Plan options rows (add o acc) result → Plan options (row::rows) acc result

structure Problem (α β : Type) where
  options : α → List (Option α)
  run : List α → Option β
  score : β → Score
  limit : List α → List α → Option Score := fun _ _ => none
  /-- A necessary condition for completing a partial assignment.
  Unlike a score bound, it can prune before the first success. -/
  possible : List α → List α → Bool := fun _ _ => true

namespace Problem

variable (p : Problem α β)

def prefer (best other : Option β) : Option β :=
  match best, other with
  | some a, some b => if covers (p.score a) (p.score b) then best else other
  | none, _ => other
  | _, none => best

def done (rows : List α) (acc : List α) (best : Option β) : Bool :=
  best.any fun b => (p.limit rows acc).any (covers (p.score b))

def search : List α → List α → Option β → Option β
  | [], acc, best => if p.possible [] acc then p.prefer best (p.run acc) else best
  | row :: rows, acc, best =>
    if !p.possible (row :: rows) acc || p.done (row :: rows) acc best then best
    else (p.options row).foldl (fun b o => search rows (add o acc) b) best

def maximize (rows : List α) := p.search rows [] none

def Bounded :=
  ∀ rows acc limit, p.limit rows acc = some limit →
    ∀ result, Plan p.options rows acc result → ∀ out, p.run result = some out →
      covers limit (p.score out)

def Feasible (rows : List α) (acc : List α) (out : β) :=
  ∃ result, Plan p.options rows acc result ∧ p.run result = some out

def Necessary :=
  ∀ rows acc x, p.Feasible rows acc x → p.possible rows acc

def Best (valid : β → Prop) (result : Option β) :=
  (∀ x, result = some x → valid x) ∧
    ∀ x, valid x → ∃ y, result = some y ∧ covers (p.score y) (p.score x)

end Problem
end LinkReference.RelaxSearch
