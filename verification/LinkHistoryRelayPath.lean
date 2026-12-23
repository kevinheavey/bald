import LinkHistoryRelayDecode

/-! Compare paths by the sequence of exported definitions and the
complete loaded leaf. The wrappers themselves can have different
instruction displacements, addresses and binding mechanisms. -/
namespace LinkHistoryDynamic.Relay
open LinkReference.Dynamic LinkReference.Dynamic.Compare Relr.Dynamic

structure Route where
  via : List Scope.Key
  leaf : Code.Function
  deriving DecidableEq

variable {src : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} [c : Code.Caller src files] {g : Loaded src files}

inductive Path (g : Loaded src files) : Frame → Route → Prop where
  | done {f} (ok : Present g f) (leaf : wrapper f.fn.body = none) : Path g f ⟨[],f.fn⟩
  | through {f t r k} (ok : Present g f) (step : Step g f t k) (rest : Path g t r) :
      Path g f ⟨Scope.key f.sym :: r.via,r.leaf⟩

def chase (g : Loaded src files) :
    Nat → (f : Frame) → Present g f → Except String {r : Route // Path g f r}
  | 0, _, _ => throw "nested call depth exceeded"
  | fuel+1, f, h => do
    match shape : wrapper f.fn.body with
    | none => return ⟨_,.done h shape⟩
    | some k =>
      let ⟨t,ready,step⟩ ← next g f h k shape
      let ⟨r,rest⟩ ← chase g fuel t ready
      return ⟨⟨Scope.key f.sym :: r.via,r.leaf⟩,.through h step rest⟩

def Entered (g : Loaded src files) (base : Nat) (op : c.Op) (r : Route) : Prop :=
  ∃ e f, Bound g g.main e f ∧ Path g f r ∧ ∀ calls,
    c.decode g.main (fetch g.main (g.after g.main calls).mem) base op = .ok e

def check (g : Loaded src files) (base : Nat) (op : c.Op) :
    Except String {r : Route // Entered g base op r} := do
  match reached : c.decode g.main (fetch g.main g.main.mem) base op with
  | .error e => throw e
  | .ok e =>
    let ⟨f,ready,bound⟩ ← imported g g.main (rootInScope g) e
    let ⟨r,path⟩ ← chase g 64 f ready
    return ⟨r,e,f,bound,path,by
      intro calls
      rw [fetchObjectAfter g (rootInScope g)]
      exact reached⟩

def observe (g : Loaded src files) (base : Nat) :=
  c.operands.mapM fun op => Subtype.val <$> check g base op

theorem entered {base i : Nat} {op r routes} (ok : observe g base = .ok routes)
    (site : c.operands[i]? = some op) (found : routes[i]? = some r) :
    Entered g base op r := by
  obtain ⟨row,eq,checked⟩ := (Dir.mapped ok).2 _ _ site
  rw [found] at eq
  cases eq
  cases h : check g base op with
  | error => simp [h,Functor.map,Except.map] at checked
  | ok a =>
    rw [h] at checked
    cases checked
    exact a.property

end LinkHistoryDynamic.Relay
