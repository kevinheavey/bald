import DynScriptPlan

/-! INSERT changes output order after matching. Freeze the slots claimed
by a command before moving it across an overlapping section rule. -/
namespace Relr.Dynamic.Script.Insert
open Relr.Dynamic Script

structure Move where
  names : List String
  anchor : String
  before : Bool
  deriving Repr

def slot (x : Merge.Input) := (x.file,x.index)

def restrictTo (xs : List Merge.Input) : Action → Action
  | .select s =>
    let hits := xs.filter fun x => accepts x (.select s)
    .select {s with scope := some (.residual (hits.map slot))}
  | a => a

def assignInputs : List Merge.Input → List Command → List Command
  | _,[] => []
  | xs,c::cs =>
    {c with body := c.body.map (restrictTo xs)} ::
      assignInputs (xs.filter fun x => !claims c x) cs

def belongs (m : Move) (c : Command) :=
  c.assignment.isNone && m.names.contains c.name

def anchor (m : Move) (c : Command) :=
  c.assignment.isNone && m.anchor == c.name

def applyMove (cs : List Command) (m : Move) : Option (List Command) := do
  let (moving,fixed) := cs.partition (belongs m)
  guard (!m.names.isEmpty && moving.map Command.name == m.names)
  let i := fixed.findIdx (anchor m)
  guard (i < fixed.length)
  let pos := if m.before then i else i+1
  return fixed.take pos ++ moving ++ fixed.drop pos

def order (xs : List Merge.Input) (cs : List Command) (moves : List Move) :=
  if moves.isEmpty then some cs else moves.foldlM applyMove (assignInputs xs cs)

/-- A moved rule still requires an original match in the pool reaching
that command, including any file exclusions. -/
theorem eligible {xs : List Merge.Input} {s : Selector} {x : Merge.Input}
    (unique : ∀ y ∈ xs, slot y = slot x → y = x)
    (ok : accepts x (restrictTo xs (.select s))) :
    x ∈ xs ∧ accepts x (.select s) := by
  simp only [restrictTo,accepts,Bool.and_eq_true,List.contains_iff_mem,List.mem_map,
    List.mem_filter] at ok
  obtain ⟨y,⟨mem,hit⟩,same⟩ := ok.1
  cases unique y mem same
  exact ⟨mem,hit⟩

theorem moved {cs ds : List Command} {m : Move} (ok : applyMove cs m = some ds) :
    ds.Perm cs := by
  simp only [applyMove,List.partition_eq_filter_filter,bind_ok] at ok
  obtain ⟨_,_,_,_,done⟩ := ok
  cases done
  let part := cs.filter (belongs m)
  let rest := cs.filter (fun c => !belongs m c)
  have perm (i : Nat) : (rest.take i ++ part ++ rest.drop i).Perm cs := by
    have swap := (List.perm_append_comm (l₁ := rest.take i) (l₂ := part)).append_right (rest.drop i)
    rw [List.append_assoc part,List.take_append_drop] at swap
    exact swap.trans (List.filter_append_perm (belongs m) cs)
  exact perm _

theorem conserved {xs : List Merge.Input} {cs ds : List Command} {moves : List Move}
    (ok : order xs cs moves = some ds) :
    (ds.map Command.name).Perm (cs.map Command.name) := by
  unfold order at ok
  split at ok
  · cases ok; exact .refl _
  rename_i nonempty
  clear nonempty
  have unchanged : (assignInputs xs cs).map Command.name = cs.map Command.name := by
    clear ok
    induction cs generalizing xs with
    | nil => rfl
    | cons c cs ih => simp [assignInputs,ih]
  rw [← unchanged]
  generalize assignInputs xs cs = start at *
  clear unchanged
  induction moves generalizing start with
  | nil => cases ok; exact .refl _
  | cons m ms ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,step,rest⟩ := bind_ok.mp ok
    exact (ih _ rest).trans ((moved step).map Command.name)

end Relr.Dynamic.Script.Insert
