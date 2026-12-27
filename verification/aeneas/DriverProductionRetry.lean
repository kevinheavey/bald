import DriverLastHint
import DriverRouteEvidence
import RelrLayout

/-! First pass of a scriptless GNU x86-64 link, after successful fallible
calls. The RELR decision is extracted by check-relr-aeneas.sh (Layout).
The caller in bald-layout-settle, the early exit of extend_far_targets
and the field copies from collect are interpreted here. An unhandled
case delegates to the original driver, including its actual hint. -/
namespace DriverProductionRetry
open Aeneas Aeneas.Std Result
open DriverLastHint SystemLink.Stages LinkRoutes
open LinkReference.Equivalence (Between)
open LinkReference.Equivalence.DriverRouteEvidence (noRelaxable noRelaxable_of_scans)

/-- Raw observations at the first settlement. A proof, when present,
supplies the residual test of unwind::needed after count_estimated.
Ranges are the successful GNU recount before projecting to its length.
An absent header bypasses both the width walk and the recount. -/
structure Fields where
  image : LayoutImage
  info : Option Unit
  generated : Option Unit
  header : Option Nat
  omitted : Bool
  estimated : Bool
  proof : Option Bool
  ranges : List (Nat × Nat)
  reserved : Nat
  relax : Bool
  scans : List Bool
  wide : Bool

def needed (x : Fields) : Bool :=
  x.header.isSome && !x.omitted &&
    (x.estimated || x.proof.getD (x.reserved != 0))

def report (x : Fields) : Report where
  image := x.image
  dynamicInfo := x.info.isSome
  generatedPltUnwind := x.generated.isSome
  rows := if needed x then some x.ranges.length else none
  reserved := x.reserved
  relax := x.relax
  noRelaxableAddresses := noRelaxable x.scans
  wideSymbols := x.wide

/-- The x86 shortcut is independent of symbol flags when the merged
scans record no relaxable GOT addresses. A high marker counts even if
empty. On the low branch the span is bounded by the high endpoint. -/
def high (x : Fields) : Bool :=
  x.image.places.any fun p => decide (limit ≤ p.addr + p.size)

def walk (x : Fields) : Bool :=
  x.relax && !noRelaxable x.scans && (high x || x.wide)

theorem high_eq (x : Fields) : high x = !small (report x) := by
  apply Bool.eq_iff_iff.mpr
  simp [high,small,report,Array.any_eq_true]

/-- The fast subdomain deliberately excludes even a high image for
which GOT needs no walk. Hand those cases to the full implementation.
The result distinguishes deferral from finality. The resize callback
receives the reservation returned by settle and the actual GNU count. -/
inductive Action (H : Type) where
  | defer
  | finish
  | again (hint : H)

variable {H : Type}

def step (q : Setting) (x : Fields) (resize : Std.U64 → Nat → H) : Result (Action H) :=
  if q.shared || q.moves || x.info.isSome || x.generated.isSome || high x || walk x then
    ok .defer
  else do
    let size ← layout.EntrySize.of .X86_64
    let fit := !needed x || x.ranges.length == x.reserved
    let (pass,prior) ← layout.actual 0#u64 none size fit
    match pass with
    | .Ready _ => ok .finish
    | .Retry => ok (.again (resize prior x.ranges.length))

def resume (slow : Option H) : Action H → Option H
  | .defer => slow
  | .finish => none
  | .again h => some h

theorem decision (q : Setting) (x : Fields) (resize : Std.U64 → Nat → H) :
    step q x resize = ok (if fast q (report x) then
      if needed x && x.ranges.length != x.reserved then .again (resize 0#u64 x.ranges.length)
      else .finish
    else .defer) := by
  have skip : (q.shared || q.moves || x.info.isSome || x.generated.isSome || high x || walk x) =
      !fast q (report x) := by
    rw [walk,high_eq]
    change _ = !(!q.shared && !q.moves && !x.info.isSome && !x.generated.isSome &&
      small (report x) && (!x.relax || noRelaxable x.scans || !x.wide))
    generalize small (report x) = low
    cases low <;> cases x.relax <;> cases noRelaxable x.scans <;> simp
  have width : layout.EntrySize.of .X86_64 = ok 8#u64 := by
    simp [layout.EntrySize.of,layout.bald_elf_types.Arch.word_size,layout.bald_elf_types.Arch.is_32bit]
  unfold step
  rw [skip]
  by_cases eq : x.ranges.length = x.reserved <;> cases fast q (report x) <;>
    cases needed x <;> simp [eq,width,Relr.Extracted.absent]

theorem rule (q : Setting) (x : Fields) (resize : Std.U64 → Nat → H) (slow : Option H) :
    (do let act ← step q x resize; ok (resume slow act)) =
      ok (retry q (report x) (resize 0#u64) slow) := by
  rw [decision]
  unfold retry
  cases fast q (report x) <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rw [bind_ok]; rfl
  change _ = ok (match (if needed x then some x.ranges.length else none) with
    | some n => if n = x.reserved then none else some (resize 0#u64 n)
    | none => none)
  by_cases eq : x.ranges.length = x.reserved <;> cases h : needed x <;> simp [eq] <;> rfl

variable {i : Between} {c : Calls i.types} {p : Program i.types}

/-- Interface for an existing driver. Only handled executions of the
translated decision constrain next. The slow code is unconstrained. -/
structure Callees (c : Calls i.types) (p : Program i.types) where
  setting : Setting
  read : i.types.Addresses → Fields
  resize : i.types.Addresses → Std.U64 → Nat → i.types.Hints
  copy : ∀ a act, step setting (read a) (resize a) = ok act → act ≠ .defer →
    c.next p.settings p.files p.binding c.first a = resume none act

def policy (k : Callees c p) : Policy c p where
  setting := k.setting
  report a := report (k.read a)
  resize a := k.resize a 0#u64
  slow a := c.next p.settings p.files p.binding c.first a
  rule a := by
    have h := rule k.setting (k.read a) (k.resize a) (c.next p.settings p.files p.binding c.first a)
    obtain ⟨act,e⟩ : ∃ act, step k.setting (k.read a) (k.resize a) = ok act :=
      ⟨_,decision _ _ _⟩
    simp only [e,bind_ok,ok.injEq] at h
    cases act with
    | defer => exact h
    | finish | again => exact (k.copy _ _ e (by intro contra; cases contra)).trans h

/-- Install the first-round adapter on existing driver types. Delegate
every later hint and every unhandled first pass to the original next.
No equality test on hints is needed in the translated callee. -/
structure Inputs (i : Between) where
  /-- Restrict installation to fresh scriptless GNU x86-64 jobs. -/
  handles : i.types.Settings → List i.types.Object → i.types.Binding → Bool
  setting : i.types.Settings → Setting
  read : i.types.Settings → List i.types.Object → i.types.Binding → i.types.Addresses → Fields
  resize : i.types.Settings → List i.types.Object → i.types.Binding → i.types.Addresses → Std.U64 → Nat → i.types.Hints

def dispatch (r : Result (Action H)) (old : Unit → Option H) : Option H :=
  match r.match with
  | .ok .finish => none
  | .ok (.again h) => some h
  | _ => old ()

noncomputable def install (d : Inputs i) (c : Calls i.types) : Calls i.types := by
  classical
  exact {c with
    next := fun q fs b h a =>
      if h = c.first ∧ d.handles q fs b then
        dispatch (step (d.setting q) (d.read q fs b a) (d.resize q fs b a)) (fun _ => c.next q fs b h a)
      else c.next q fs b h a}

theorem later (d : Inputs i) (h : i.types.Hints) (ne : h ≠ c.first) :
    (install d c).next p.settings p.files p.binding h = c.next p.settings p.files p.binding h := by
  funext a
  unfold install
  exact ite_eq_right (fun hit => ne hit.1)

theorem excluded (d : Inputs i) (off : d.handles p.settings p.files p.binding = false) :
    (install d c).next p.settings p.files p.binding = c.next p.settings p.files p.binding := by
  funext h a
  simp [install,off]

noncomputable def linked (d : Inputs i) (c : Calls i.types) (p : Program i.types)
    (on : d.handles p.settings p.files p.binding = true) : Callees (install d c) p where
  setting := d.setting p.settings
  read := d.read p.settings p.files p.binding
  resize := d.resize p.settings p.files p.binding
  copy := by
    intro a act e used
    cases act with
    | defer => contradiction
    | finish | again => simp only [install,on,and_self,ite_true,e]; rfl

theorem delegated (d : Inputs i) (a : i.types.Addresses)
    (outside : fast (d.setting p.settings) (report (d.read p.settings p.files p.binding a)) = false) :
    (install d c).next p.settings p.files p.binding c.first a =
      c.next p.settings p.files p.binding c.first a := by
  by_cases on : d.handles p.settings p.files p.binding = true
  · simp only [install,on,and_self,ite_true,decision,outside,Bool.false_eq_true,ite_false]
    rfl
  · rw [excluded d (Bool.eq_false_iff.mpr on)]

/-- A genuine GNU recount mismatch relays exactly the resize result,
including a zero recount. No injectivity or sentinel hint is required. -/
theorem recount (k : Callees c p) (a : i.types.Addresses)
    (quick : fast k.setting (report (k.read a)) = true)
    (count : needed (k.read a) = true)
    (changed : (k.read a).ranges.length ≠ (k.read a).reserved) :
    c.next p.settings p.files p.binding c.first a =
      some (k.resize a 0#u64 (k.read a).ranges.length) := by
  apply k.copy a (.again _)
  · rw [decision]; simp [quick,count,changed]
  · intro e; cases e

/-- Raw facts left after the caller has assigned the sections. The
absent-header case needs no assumption about ranges or reservation. -/
structure First (q : Setting) (x : Fields) : Prop where
  exe : q.shared = false
  fixed : q.moves = false
  staticInfo : x.info = none
  noPlan : x.generated = none
  low : ∀ t ∈ x.image.places, t.addr + t.size < limit
  clear : ∀ b ∈ x.scans, b = false
  rows : x.header = none ∨ x.omitted = true ∨ x.ranges.length = x.reserved

variable {q : Setting} {x : Fields}

theorem First.ordinary (h : First q x) : Ordinary q (report x) := by
  refine ⟨h.exe,h.fixed,by simp [report,h.staticInfo],by simp [report,h.noPlan],h.low,?_,?_⟩
  · simp [report,noRelaxable_of_scans h.clear]
  · intro n e
    rcases h.rows with absent | omitted | same
    · simp [report,needed,absent] at e
    · simp [report,needed,omitted] at e
    · simp only [report] at e
      split at e <;> simp_all [report]

theorem First.finish (h : First q x) (resize : Std.U64 → Nat → H) :
    noRelaxable x.scans = true ∧ walk x = false ∧ step q x resize = ok .finish := by
  have clear := noRelaxable_of_scans h.clear
  have low : small (report x) = true := by
    simpa only [small,report,Array.all_eq_true_iff_forall_mem,decide_eq_true_eq] using h.low
  have path : fast q (report x) = true := by
    unfold fast
    rw [low]
    simp [report,h.exe,h.fixed,h.staticInfo,h.noPlan,clear]
  refine ⟨clear,by simp [walk,clear],?_⟩
  rw [decision,path]
  rcases h.rows with absent | omitted | same
  · simp [needed,absent]
  · simp [needed,omitted]
  · simp [same]

theorem terminal (k : Callees c p) (a : i.types.Addresses)
    (h : First k.setting (k.read a)) :
    c.next p.settings p.files p.binding c.first a = none := by
  exact k.copy a .finish (h.finish (k.resize a)).2.2 (by intro e; cases e)

#print axioms excluded
#print axioms delegated
#print axioms later
#print axioms linked
#print axioms recount
#print axioms First.ordinary
#print axioms First.finish
#print axioms terminal
#print axioms high_eq
#print axioms decision
#print axioms rule
#print axioms policy
end DriverProductionRetry
