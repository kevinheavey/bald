import RelrSparseRoute
import RelrResolve
import RelrIdentity

/-! Compose the RELR and RELA stages. A refused edit publishes nothing.
A packed-only success commits the packed state and its queue exactly once. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Mixed
open decode Edit Reader Replay

abbrev Raw := core.result.Result (alloc.vec.Vec Rela × Option Edit.Extent) String × State × Writes

def predictRows (img : Image) (b : Snapshot) (e : Bound) (r : Report) : Publication :=
  match r.1 with
  | .Err _ => .rejected
  | .Ok (new, _) =>
    match attempt img b e new with
    | some (a, q) => .written a (r.2.2 ++ q)
    | none => whole img b.area e new r.2.2

noncomputable def applyRows (img : Image) (b : Snapshot) (e : Bound) (out : Raw) :
    Result Publication := do
  match out.1 with
  | .Err _ => ok .rejected
  | .Ok (new, _) =>
    let routed ← dispatch img b e new.deref out.2.2
    match routed.1 with
    | some a => ok (.written a (queue routed.2))
    | none => replaceRows img b.area e new.deref routed.2

def Fits (img : Image) (b : Snapshot) (e : Bound) (r : Report) : Prop :=
  ∀ new ext, r.1 = .Ok (new, ext) →
    SparseRoom img b e new r.2.2 ∧ (attempt img b e new = none → WholeRoom img e new r.2.2)

theorem rows (img : Image) (b : Snapshot) (e : Bound) (out : Raw)
    (fits : FileOffsets img.parsed.elf) (safe : TagRoom img)
    (cap : Changes.TableRoom (lazyRows e.plan.plt)) (room : Fits img b e (report out)) :
    applyRows img b e out = ok (predictRows img b e (report out)) := by
  obtain ⟨result, st, w⟩ := out
  cases result with
  | Err => rfl
  | Ok pair =>
    obtain ⟨new, ext⟩ := pair
    obtain ⟨sparse, retry⟩ := room new.val ext rfl
    obtain ⟨⟨area, u⟩, run, eq⟩ := returned
      (routeEq img b e new.deref w safe (by simpa [alloc.vec.Vec.deref, report] using sparse))
    have values : new.deref.val = new.val := by simp [alloc.vec.Vec.deref]
    rw [values] at eq
    change (area, queue u) = routed (queue w) (attempt img b e new.val) at eq
    simp only [applyRows, run, bind_ok, predictRows, report]
    cases h : attempt img b e new.val with
    | none =>
      rw [h, routed, Prod.mk.injEq] at eq
      obtain ⟨rfl, q⟩ := eq
      have need : WholeRoom img e new.deref.val (queue u) := by rw [q, values]; exact retry h
      simpa [q, values] using wholeEq img b.area e new.deref u fits safe cap need
    | some result =>
      obtain ⟨a, q⟩ := result
      rw [h, routed, Prod.mk.injEq] at eq
      simp [eq.1, eq.2]

#print axioms rows

inductive Attempt where
  | invalidElf
  | rejectedPlan
  | edited (packed : Report) (outcome : Publication)

def predictOne (b : Snapshot) (e : Bound) : Attempt :=
  let r := Replay.predictOne b.packed e.toRequest
  .edited r (predictRows (imageFromBytes b.packed.input) b e r)

def commit (b : Snapshot) : Attempt → Option (State × Area × Queue)
  | .edited r (.packedOnly q) => some (r.2.1, b.area, q)
  | .edited r (.written a q) => some (r.2.1, a, q)
  | _ => none

def advance (b : Snapshot) (r : Attempt) : Snapshot :=
  match commit b r with
  | none => b
  | some (layout, area, q) => ⟨⟨save b.packed.input q, layout⟩, area⟩

def store (b : Snapshot) (r : Attempt) : Result Snapshot := do
  match commit b r with
  | none => ok b
  | some (layout, area, q) =>
    let file ← Mapped.execute b.packed.input (writes q)
    ok ⟨⟨file, layout⟩, area⟩

def Writable (b : Snapshot) (r : Attempt) : Prop :=
  ∀ layout a q, commit b r = some (layout, a, q) → Allowed b.packed.input q

theorem storeEq (b : Snapshot) (r : Attempt) (h : Replay.Ready b.packed) (bounds : Writable b r) :
    store b r = ok (advance b r) := by
  have small := h.1.small
  unfold store advance
  cases eq : commit b r with
  | none => rfl
  | some pair =>
    obtain ⟨st, a, q⟩ := pair
    simp [mappedStore b.packed.input q (by omega) (fun w hw => (bounds st a q eq w hw).1)]

theorem nextReady (b : Snapshot) (r : Attempt) (h : Replay.Ready b.packed)
    (bounds : Writable b r) : Replay.Ready (advance b r).packed := by
  unfold advance
  split
  · exact h
  · rename_i st a q yes
    exact ⟨preserved _ _ h.1 (bounds st a q yes), by simpa using h.2⟩

def EditBounds (b : Snapshot) (e : Bound) : Prop :=
  let s := b.packed.input
  AreaRoom b.packed.layout ∧
    (∀ slots xs, ReaderSpec.table s.val.length (file s) = .found slots xs →
      EditRoom slots xs.length e.rows.val.length e.prior.bytes.val.length) ∧
    Fits (imageFromBytes s) b e (Replay.predictOne b.packed e.toRequest) ∧
    Writable b (predictOne b e)

noncomputable def edit (b : Snapshot) (e : Bound) : Result (Attempt × Snapshot) := do
  let opened ← reopen b.packed.input
  match opened with
  | none => ok (.invalidElf, b)
  | some img =>
    let out ← decode.rewrite e.gn img b.packed.layout e.g e.rows e.kind e.asked e.prior
    let result ← applyRows img b e out
    let r := Attempt.edited (report out) result
    let next ← store b r
    ok (r, next)

theorem editEq (b : Snapshot) (e : Bound) (start : Replay.Ready b.packed) (limits : EditBounds b e)
    (cap : Changes.TableRoom (lazyRows e.plan.plt)) :
    edit b e = ok (predictOne b e, advance b (predictOne b e)) := by
  obtain ⟨areas, room, fit, bounds⟩ := limits
  obtain ⟨_, opened, image, rfl, action⟩ := returned
    (rewriteFile e.gn e.g e.gone e.correct b.packed.input start.1 start.2 b.packed.layout
      areas e.rows e.kind e.asked e.prior room)
  obtain ⟨out, executed, eq⟩ := returned action
  change report out = Replay.predictOne b.packed e.toRequest at eq
  have ready := checkpointReady _ start.1 start.2
  have cold := coldRead _ ready.small ready.ph ready.dyn
  rw [opened, WP.spec_ok, Option.some.injEq] at cold
  subst image
  rw [← eq] at fit
  have go := rows _ b e out ready.fits (tagRoom _ ready.small ready.dyn) cap fit
  simp only [edit, opened, bind_ok, executed, go, eq]
  have applied := storeEq b (predictOne b e) start bounds
  unfold predictOne at applied ⊢
  simp only [applied, bind_ok]

#print axioms editEq
end Relr.Extracted.Mixed
