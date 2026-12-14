import LinkBinding
import LinkRepair
import LinkResolveTargets

/-!
A strict revision using the lifted Rust binder for misses and diagnostics
and the lifted Rust relocation writer for both patch and full construction.
Source ordering, layout proposals and dependency validation come from the
Lean planner. The equality includes the decision and new cache.
-/
namespace LinkBindingRepair
open LinkPlan LinkResolve LinkLayout

-- LLD mode with strict duplicates. The extraction flag does not affect
-- ordinary ordered definitions (LinkBinding.run_exact).
def policy : LinkBinding.Policy := ⟨true,false,fun _ => false⟩

def cachedMir (i : Input) (c : Cache) (k : Nat) : Option Defn :=
  match c.find? (usable i k) with
  | some r => r.result
  | none => LinkBinding.winner policy i k

theorem cached_eq (i : Input) (c : Cache) : cachedMir i c = cached i c := by
  funext k
  simp only [cachedMir, cached, LinkBinding.winners]
  rfl

def updateMir (s : Source) (c : Cache) : Cache :=
  ((sites s (cachedMir s.input c)).filterMap Site.key).eraseDups.map fun k =>
    ⟨k,candidates s.input k,LinkBinding.winner policy s.input k⟩

theorem update_eq (s : Source) (c : Cache) : updateMir s c = update s c := by
  simp only [updateMir, update, record, cached_eq, LinkBinding.winners]
  rfl

def covers (s : Source) (l : Layout) (r : Resolve) : Bool :=
  let ids := l.map Base.id
  decide ids.Nodup && (sites s r).all fun a =>
    ids.contains a.owner && match a.key with
      | none => a.kind == .literal
      | some k => a.kind != .literal && (r k).any (fun d => ids.contains d.sectionId)

def construct (s : Source) (l : Layout) (size : Nat) (old : Image) (r : Resolve) :
    Option Output := do
  guard (covers s l r)
  let image ← LinkRepair.repairs old size (plan s l r)
  return ⟨l,image⟩

def patchMir (st : State) (j : Revision) :=
  construct j.source j.proposed j.size st.out.image
    (cachedMir j.source.input (j.external ++ st.cache))

theorem patch_eq (st : State) (j : Revision) : patchMir st j = patch st j := by
  simp only [patchMir, construct, patch, cached_eq, cached_exact, lookup_oracle, LinkRepair.repairs_eq]
  rfl

def blank : Image := ⟨0,[],fun _ => 0⟩

def rebuildMir (s : Source) (l : Layout) (size : Nat) :=
  construct s l size blank (LinkBinding.winner policy s.input)

private theorem blank_reuse : reuse blank = fun _ => false := by
  funext f
  have positive : 0 < f.width := by
    unfold Field.width
    cases f.kind.form <;> decide
  have large : ¬f.file + f.width ≤ 0 := by omega
  simp [blank, reuse, large]

theorem rebuild_eq (s : Source) (l : Layout) (n : Nat) :
    rebuildMir s l n = rebuild s l n := by
  simp only [rebuildMir, construct, rebuild, LinkBinding.winners, lookup_oracle,
    LinkRepair.repairs_eq, repair, blank_reuse, LinkLayout.fresh]
  rfl

def stepMir (st : State) (j : Revision) : Route × State :=
  if LinkBinding.accepted policy j.source.input then
    let next := updateMir j.source (j.external ++ st.cache)
    match (if j.reuse then patchMir st j else none) with
    | some out => (.patch, ⟨out,next⟩)
    | none =>
      match rebuildMir j.source j.fallback j.fullSize with
      | some out => (.full, ⟨out,next⟩)
      | none => (.refused,st)
  else (.refused,st)

theorem step_eq (st : State) (j : Revision) : stepMir st j = step st j := by
  simp only [stepMir, step, LinkBinding.accepted_eq policy rfl, update_eq, patch_eq, rebuild_eq]
  rfl

def runMir : State → List Revision → List (Route × State)
  | _, [] => []
  | st, j::js => stepMir st j :: runMir (stepMir st j).2 js

theorem all_revisions (init : State) (jobs : List Revision) :
    History init jobs (runMir init jobs) := by
  induction jobs generalizing init with
  | nil => exact .nil _
  | cons j js ih =>
    rw [runMir, step_eq]
    exact .cons (step_exact init j) (ih _)

variable {os : List Object} {a : Site} {k : Nat}

theorem targets (st : State) (j : Revision)
    (accepted : (stepMir st j).1 ≠ .refused)
    (t : Trace j.source.input.regular j.source.input.archive os)
    (useSite : Active j.source os a) (name : a.key = some k)
    (demand : ⟨k, false⟩ ∈ os.bind Object.refs ∨ ordered os k ≠ []) :
    ∃ d, Chosen (ordered os k) d ∧
      (∀ e, Chosen (ordered os k) e → e = d) ∧ Targets j.source (stepMir st j).2.out a d := by
  rw [step_eq] at accepted ⊢
  exact step_targets st j accepted t useSite name demand

end LinkBindingRepair
