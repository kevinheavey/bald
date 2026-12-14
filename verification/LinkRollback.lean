import LinkRollbackMir
import LinkTransaction

/-! Effects on a single ordinary executable, including failure while
installing another output. File values can include both identity and bytes.
A working file and the backup are private. On successful atomic exchange
the working name becomes the backup. We distinguish these roles here. -/
namespace LinkRollback

structure Names (α : Type) where
  visible : Option α
  saved : Option α
  deriving DecidableEq

variable {α : Type}

/-- Apply successful operations, with no effect on syscall errors. The
fallback's final compensation result is discarded by Rust. -/
def operate (new : α) (undo : Bool) (s : Names α) : Event → Names α
  | .swapped => ⟨some new,s.visible⟩
  | .moved => ⟨none,s.visible⟩
  | .installed => ⟨some new,s.saved⟩
  | .undo => if undo then ⟨s.saved,none⟩ else s
  | .vanished => ⟨none,s.saved⟩
  | _ => s

def swap (old : Option α) (new : α) (undo : Bool) (w : Trace) :=
  w.foldl (operate new undo) ⟨old,none⟩

def installed (w : Trace) := w.contains .saved || w.contains .vacant

/-- An empty trace means the loop never reached this item. There is no
concurrent removal during installation and a NotFound result followed by
an install really describes an empty name. Undo must succeed if attempted. -/
def Stable (old : Option α) (undo : Bool) (w : Trace) : Prop :=
  .vanished ∉ w ∧ (.statError ∈ w → .install ∈ w → old = none) ∧ (.undo ∈ w → undo)

theorem swap_exact (old : Option α) (new : α) (undo : Bool) :
    ∀ w ∈ [] :: Mir.swap, Stable old undo w →
      swap old new undo w =
        if installed w then ⟨some new,old⟩ else ⟨old,none⟩ := by
  cases old <;> cases undo <;>
    simp [Mir.swap, Stable, swap, operate, installed, List.contains, List.elem, List.foldl]

/-- In the two-rename fallback, the old file can still be present at
the backup path after two consecutive rename failures. No displaced
output was returned to the caller to register for rollback. -/
def fallbackFailure : Trace :=
  [.stat,.exists,.exchange,.err,.aside,.moved,.install,.err,.undo,.failed]

theorem stranded (old new : α) :
    fallbackFailure ∈ Mir.swap ∧ installed fallbackFailure = false ∧
    swap (some old) new false fallbackFailure = ⟨none,some old⟩ ∧
    swap (some old) new true fallbackFailure = ⟨some old,none⟩ := by
  exact ⟨by decide,rfl,rfl,rfl⟩

structure Outcome (α : Type) extends Names α where
  failed : Bool
  deriving DecidableEq

/-- Failures and interference after successful installation. A foreign
file at the visible or saved name has a different identity. Missing
outputs and missing backups are distinguished. -/
inductive Change (α : Type) where
  | quiet | gone | occupied (x : α) | backup (x : Option α)
  | removeError | linkError | unlinkError

def link (old : α) (w : Trace) (unlinkOk : Bool) : Outcome α :=
  if w.contains .linked then
    ⟨⟨some old, if w.contains .unlink && unlinkOk then none else some old⟩,!unlinkOk⟩
  else ⟨⟨none,some old⟩,true⟩

def restore (old : α) (linkOk unlinkOk : Bool) :=
  let path := Mir.restore.find? (fun w => w.contains .linked == linkOk)
  link old (path.getD []) unlinkOk

theorem restore_exact (old : α) :
    restore old false true = ⟨⟨none,some old⟩,true⟩ ∧
    restore old true false = ⟨⟨some old,some old⟩,true⟩ ∧
    restore old true true = ⟨⟨some old,none⟩,false⟩ := by
  exact ⟨rfl,rfl,rfl⟩

/-- Rollback of the published item. An occupied destination blocks
restoration. If the original was already removed there is no unlink
to perform. The saved entry is checked separately. -/
def reverse (s : Names α) (change : Change α) : Outcome α :=
  match change with
  | .occupied x => ⟨⟨some x,s.saved⟩,true⟩
  | .removeError => ⟨s,true⟩
  | _ =>
    match s.saved with
    | none => ⟨⟨none,none⟩,false⟩
    | some old =>
      match change with
      | .backup x => ⟨⟨none,x⟩,true⟩
      | .linkError => restore old false true
      | .unlinkError => restore old true false
      | _ => restore old true true

theorem occupied (s : Names α) (foreign : α) :
    reverse s (.occupied foreign) = ⟨⟨some foreign,s.saved⟩,true⟩ := rfl

theorem missing (s : Names α) :
    reverse s .gone = reverse s .quiet := by
  cases s with
  | mk v b => cases b <;> rfl

/-- The Linux hard-link operation refines the single-item transaction
projection on its normal restoration trace. -/
theorem refines (old new : α) :
    ∀ remove ∈ LinkTransaction.Mir.remove, .removeOutput ∈ remove →
    ∀ put ∈ LinkTransaction.Mir.restore, .restore ∈ put →
      (reverse ⟨some new,some old⟩ .quiet).visible =
        LinkTransaction.applyRollback (some new) (some (old,put)) remove := by
  intro _ _ _ put _ restore
  simp [LinkTransaction.applyRollback,restore]
  rfl

/-- The commit flag includes later calls after installing this item.
A refused sibling can precede it (empty trace) or follow it. -/
structure Request (α : Type) where
  new : α
  reuse : Bool
  trace : Trace
  undo : Bool
  commit : Bool

def initial (old : Option α) (r : Request α) := if r.reuse then none else old

def staged (old : Option α) (r : Request α) :=
  swap (initial old r) r.new r.undo r.trace

def finish (old : Option α) (r : Request α) (change : Change α) : Outcome α :=
  let state := staged old r
  if installed r.trace then
    if r.commit then ⟨state,false⟩ else reverse state change
  else ⟨state,false⟩

def Good (old : Option α) (r : Request α) :=
  r.trace ∈ [] :: Mir.swap ∧ Stable (initial old r) r.undo r.trace ∧
    (r.commit → installed r.trace)

theorem finish_exact {old : Option α} {r : Request α} (good : Good old r) :
    finish old r .quiet =
      if r.commit then ⟨⟨some r.new,initial old r⟩,false⟩
      else ⟨⟨initial old r,none⟩,false⟩ := by
  unfold finish staged
  rw [swap_exact _ _ _ _ good.1 good.2.1]
  by_cases h : r.commit
  · simp [h,good.2.2 h]
  · cases installed r.trace <;> cases initial old r <;> simp [h] <;> rfl

/-- Every successful rollback of a published item really restores its
predecessor. This includes missing paths. Removal errors, changed
identities and cleanup errors are not silently counted as successes. -/
theorem reverse_ok (s : Names α) (change : Change α)
    (ok : (reverse s change).failed = false) :
    reverse s change = ⟨⟨s.saved,none⟩,false⟩ := by
  cases s with
  | mk v b =>
    cases b <;> cases change <;> first | rfl | contradiction

/-- A failed rollback can leave the new generation visible if removal
failed. A failed hard link leaves the old generation at its backup only.
A failed unlink after a successful hard link leaves two names for the
same generation. The failure bit alone does not decide visibility. -/
theorem errors (x y : α) :
    reverse ⟨some y,some x⟩ .removeError = ⟨⟨some y,some x⟩,true⟩ ∧
    reverse ⟨some y,some x⟩ .linkError = ⟨⟨none,some x⟩,true⟩ ∧
    reverse ⟨some y,some x⟩ .unlinkError = ⟨⟨some x,some x⟩,true⟩ := by
  exact ⟨rfl,rfl,rfl⟩

theorem finish_ok {old : Option α} {r : Request α} (good : Good old r) (change : Change α)
    (ok : (finish old r change).failed = false) :
    finish old r change = finish old r .quiet := by
  rw [finish_exact good]
  unfold finish staged at ok ⊢
  rw [swap_exact _ _ _ _ good.1 good.2.1] at ok ⊢
  by_cases h : r.commit
  · simp [h,good.2.2 h]
  · cases p : installed r.trace <;> simp [h,p] at ok ⊢
    exact reverse_ok _ _ ok

/-- Sibling failures do not have to be atomic across a group. If a
failed transaction rolls back successfully, every stable fresh-inode
output in that group has its old value, whether installed or still
pending. Each reused output is absent. -/
def batch (items : List (Option α × Request α × Change α)) :=
  items.map fun (old,r,c) => (finish old r c).visible

theorem failed_batch (items : List (Option α × Request α × Change α))
    (refused : ∀ item ∈ items, Good item.1 item.2.1 ∧ item.2.1.commit = false ∧
      (finish item.1 item.2.1 item.2.2).failed = false) :
    batch items = items.map (fun item => initial item.1 item.2.1) := by
  apply List.map_congr_left
  rintro ⟨old,r,c⟩ mem
  obtain ⟨good,failed,ok⟩ := refused _ mem
  change (finish old r c).visible = initial old r
  have h : r.commit = false := failed
  rw [finish_ok good c ok, finish_exact good]
  simp [h]

def run : Option α → List (Request α) → Option α
  | old, [] => old
  | old, r :: rs => run (finish old r .quiet).visible rs

def Clean : Option α → List (Request α) → Prop
  | _, [] => True
  | old, r :: rs => Good old r ∧ Clean (finish old r .quiet).visible rs

/-- A committing link replaces the visible file. A failed link that
consumed it by reusing its inode withdraws it. All intervening failures
on fresh inodes are invisible to the output history. -/
def action (r : Request α) : Option (Option α) :=
  if r.commit then some (some r.new) else if r.reuse then some none else none

theorem history (old : Option α) (rs : List (Request α)) (h : Clean old rs) :
    run old rs = (rs.reverse.findSome? action).getD old := by
  induction rs generalizing old with
  | nil => rfl
  | cons r rs ih =>
    rw [Clean] at h
    rw [run, ih _ h.2, finish_exact h.1, List.reverse_cons, List.findSome?_append]
    cases rs.reverse.findSome? action <;> cases hc : r.commit <;> cases hr : r.reuse <;>
      simp [action,initial,hc,hr]

end LinkRollback
