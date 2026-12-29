import DriverProductionObserveCalls

/-! The no-group arm of bald-resolve-comdat, including the two steps
after the initial masks. The expensive branches are parameters. No
ordering, termination or success property of those branches is used. -/
namespace LinkReference.Equivalence.DriverComdatPrep
open LinkRoutes DriverProductionObserve

abbrev Mask := Option (List Bool)

structure Discards where
  masks : List Mask
  droppedBytes : List (Option UInt64)
  orphans : List (Nat × Nat)
  deriving DecidableEq

def untouched (n : Nat) : Discards :=
  ⟨List.replicate n none,List.replicate n none,[]⟩

/-- Observations of one occurrence. Count all groups, even non-COMDAT
groups. Bit 3 of SectionFeatures is the legacy linkonce flag. -/
structure Header where
  groups : Nat
  features : Nat
  mayFollow : Bool

def Plain (h : Header) : Prop := h.groups = 0 ∧ h.features.testBit 3 = false

variable {α ε : Type}

structure Branches (α ε : Type) where
  grouped : List α → Except ε Discards
  legacy : List α → List Mask → List Mask
  followers : α → List Bool → List Bool × Option UInt64 × Bool
  orphans : List α → List Mask → List Nat → List (Nat × Nat)

variable (view : α → Header) (b : Branches α ε)

/-- The third component records whether lost_followers changed. In
particular even a file with link-order sections skips an absent mask. -/
def follow (u : α) (m : Mask) : Mask × Option UInt64 × Bool :=
  match m with
  | none => (none,none,false)
  | some bits =>
    if (view u).mayFollow then
      let p := b.followers u bits
      (some p.1,p.2)
    else (m,none,false)

def finish (us : List α) (ms : List Mask) : Discards :=
  let rows := List.zipWith (follow view b) us ms
  let masks := rows.map Prod.fst
  let changed := rows.zipIdx.filterMap fun (row,i) => if row.2.2 then some i else none
  ⟨masks,rows.map (·.2.1),if changed.isEmpty then [] else b.orphans us masks changed⟩

def post (us : List α) (ms : List Mask) : Discards :=
  let legacy := if us.all (fun u => !(view u).features.testBit 3) then ms else b.legacy us ms
  finish view b us legacy

/-- Mask projection after the beside call. The initial dropped byte
counts in this branch are unknown, unlike file_mask's known zero. -/
def dedup (us : List α) : Except ε Discards :=
  if us.all (fun u => (view u).groups == 0) then
    .ok (post view b us (List.replicate us.length none))
  else b.grouped us

theorem absent (us : List α) :
    finish view b us (List.replicate us.length none) = untouched us.length := by
  have rows : List.zipWith (follow view b) us (List.replicate us.length none) =
      List.replicate us.length (none,none,false) := by
    induction us with
    | nil => rfl
    | cons u us ih => simp only [List.length_cons,List.replicate_succ,List.zipWith_cons_cons,ih,follow]
  have empty : ((List.replicate us.length ((none,none,false) : Mask × Option UInt64 × Bool)).zipIdx.filterMap
      fun (row,i) => if row.2.2 then some i else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨row,i⟩ mem
    have h := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    rw [(List.mem_replicate.mp h).2]
    rfl
  simp [finish,rows,empty,untouched]

variable {view} {us : List α}

/-- Interface to DriverBindTables.Pass.noLoss (via
DriverPassKeep.Ungrouped.noMask) and Published.size. β is the translated
Vec and deref is its slice projection. No assumption about the result
of either post-pass, or the contents of any allocated vector. -/
theorem published {β γ : Type} (deref : β → γ) (bits : β → List Bool)
    (ms : List (Option β)) (size : ms.length = us.length)
    (noLoss : ∀ a : Nat, (match ms[a]? with
      | some (some v) => some (deref v)
      | _ => none) = none)
    (clear : ∀ u ∈ us, (view u).features.testBit 3 = false) :
    post view b us (ms.map (Option.map bits)) = untouched us.length := by
  have eq : ms = List.replicate us.length none := by
    apply List.ext_getElem (by simp [size])
    intro i hi _
    have h := noLoss i
    rw [List.getElem?_eq_getElem hi] at h
    rw [List.getElem_replicate]
    cases e : ms[i] with
    | none => rfl
    | some v => rw [e] at h; cases h
  have names : us.all (fun u => !(view u).features.testBit 3) = true :=
    List.all_eq_true.mpr fun u m => by simp [clear u m]
  rw [post,ite_eq_left names,eq,List.map_replicate]
  exact absent view b us

theorem fast (h : ∀ u ∈ us, Plain (view u)) :
    dedup view b us = .ok (untouched us.length) := by
  have groups : us.all (fun u => (view u).groups == 0) = true :=
    List.all_eq_true.mpr fun u m => beq_iff_eq.mpr (h u m).1
  have names : us.all (fun u => !(view u).features.testBit 3) = true :=
    List.all_eq_true.mpr fun u m => by simp [(h u m).2]
  simp only [dedup,post,groups,names,ite_true,absent]

def kept (ms : List Mask) (a k : Nat) : Bool :=
  !((ms[a]?.join).any fun bits => bits.getD k false)

theorem allKept (n : Nat) : kept (untouched n).masks = fun _ _ => true := by
  funext a k
  simp only [kept,untouched,List.getElem?_replicate]
  split <;> rfl

/-- A table may retain just the masks. Copying the masks is
independent of how any of the bits were computed. -/
structure Projection (T : Types) (ε : Type) where
  header : T.Object → Header
  branches : T.Settings → Branches T.Object ε
  pack : Discards → T.Dropped
  masks : T.Dropped → List Mask
  copy : ∀ d, d.masks.length ≤ 64 → (∀ m ∈ d.masks, ∀ bits, m = some bits → bits.length ≤ 64) →
    masks (pack d) = d.masks

variable {T : Types} (q : Projection T ε) (t : Calls T)

def table : Calls T :=
  {t with
    comdat := fun x xs => (dedup q.header (q.branches x) xs).toOption.map q.pack
    kept := fun d => kept (q.masks d)}

variable {xs : List T.Object} {x : T.Settings}

def dropped (xs : List T.Object) := q.pack (untouched xs.length)

theorem prepareMask (plain : ∀ u ∈ xs, Plain (q.header u)) (few : xs.length ≤ 64) :
    (table q t).comdat x xs = some (dropped q xs) ∧
    (table q t).kept (dropped q xs) = fun _ _ => true := by
  constructor
  · change (dedup _ _ _).toOption.map _ = _
    rw [fast _ plain]
    rfl
  · change kept (q.masks (q.pack (untouched xs.length))) = _
    rw [q.copy,allKept]
    · simpa [untouched] using few
    · intro m mem bits eq
      cases ((List.mem_replicate.mp mem).2.symm.trans eq)

#print axioms absent
#print axioms published
#print axioms fast
#print axioms allKept
#print axioms prepareMask
end LinkReference.Equivalence.DriverComdatPrep
