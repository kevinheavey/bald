import CoreLink

/-! Decide which files of a command line take part. A pool is a list of
candidates that are looked through together: the members of an archive, or a
single file. A group is a list of pools, as between `--start-group` and
`--end-group`. Pools and groups are searched again as long as the files that were
loaded ask for something new. A format says
when it wants a candidate and what loading one does. A file that must be
linked is simply always wanted. -/
namespace CoreLink

structure Search (σ μ : Type) where
  wants : σ → μ → Bool
  load : σ → μ → Result σ
  /-- With this candidate, somebody asks for a name that nobody asked for before. Only then is anything searched again. -/
  grows : σ → μ → Bool := fun _ _ => true
  /-- The names of a candidate that need nothing now. As long as the search of its pool lasts, nobody looks at them again. -/
  closed : σ → μ → List String := fun _ _ => []
  /-- The candidate is only wanted for some of these names. -/
  stale : List String → σ → μ → Bool := fun _ _ _ => false

namespace Search
variable {σ μ : Type} (x : Search σ μ)

/-- A candidate and its closed names. -/
abbrev Look (μ : Type) := μ × List String

/-- Whether to load a candidate with these closed names. -/
def takes (s : σ) (l : Look μ) : Bool := x.wants s l.1 && !x.stale l.2 s l.1

/-- Look at each candidate once, in order. `left` holds those passed over,
last first, and `more` says whether something new was asked for. -/
def sweep (s : σ) (more : Bool) : List (Look μ) → List (Look μ) → Result (σ × List (Look μ) × Bool)
  | [], left => .ok (s,left.reverse,more)
  | l::ls, left =>
    if x.takes s l then
      match x.load s l.1 with
      | .ok t => sweep t (more || x.grows s l.1) ls left
      | .error e => .error e
    else sweep s more ls ((l.1,l.2 ++ x.closed s l.1)::left)

/-- Look through one pool until a whole pass asks for nothing new. -/
def exhaust (s : σ) (pool : List (Look μ)) : Result (σ × List μ × Bool) :=
  match x.sweep s false pool [] with
  | .error e => .error e
  | .ok (t,rest,more) => if more && rest.length < pool.length then
      match exhaust t rest with
      | .error e => .error e
      | .ok (u,rest,_) => .ok (u,rest,true)
    else .ok (t,rest.map (·.1),more)
termination_by pool.length
decreasing_by simp_all

/-- Exhaust each pool in turn. -/
def round (s : σ) : List (List μ) → Result (σ × List (List μ) × Bool)
  | [] => .ok (s,[],false)
  | pool::pools =>
    match x.exhaust s (pool.map (·,[])) with
    | .error e => .error e
    | .ok (s,rest,a) =>
      match round s pools with
      | .error e => .error e
      | .ok (s,pools,b) => .ok (s,rest::pools,a || b)

def count (pools : List (List μ)) : Nat := (pools.map List.length).sum

/-- Repeat rounds until one asks for nothing new. A single pool was searched often enough. A group of one archive needs an empty pool
besides, which tells it from an archive alone. -/
def settle (s : σ) (pools : List (List μ)) : Result (σ × List (List μ)) :=
  match x.round s pools with
  | .error e => .error e
  | .ok (t,rest,more) => if more && 1 < pools.length && count rest < count pools then settle t rest else .ok (t,rest)
termination_by count pools
decreasing_by simp_all

/-- Groups are settled in order, and never searched again. -/
def run (s : σ) (groups : List (List (List μ))) : Result σ :=
  groups.foldlM (fun s pools => do return (← x.settle s pools).1) s

/-- `ms` were loaded one after another, each when it was wanted. -/
inductive Loads : σ → List μ → σ → Prop
  | none (s : σ) : Loads s [] s
  | more {s t u : σ} {m : μ} {ms : List μ} (wanted : x.wants s m = true) (loaded : x.load s m = .ok t)
      (rest : Loads t ms u) : Loads s (m::ms) u

variable {x}

theorem Loads.trans {s t u : σ} {ms ns : List μ} (a : x.Loads s ms t) (b : x.Loads t ns u) :
    x.Loads s (ms++ns) u := by
  induction a with
  | none => exact b
  | more w l _ ih => exact .more w l (ih b)

end Search
end CoreLink
