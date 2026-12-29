import DriverRetryCopyMir

/-! Run python3 verification/driver_retry_copy.py. The normal edges are
those of bald-layout-assign-finish::finish, stopping at construction of
Ok(Layout). Keep the Option guard but allow both outcomes of every other
test, including fallible calls. A mutable borrow can replace the entire
section vector. Shared reads preserve these observations.

This is the last part of the pack premise of DriverProductionRetryRoute.
Inputs are at FinishInputs.prepared, after symbol assignment. The proof
does not establish arrival there or success of the other calls. -/
namespace DriverRetryCopy
open SystemLink.Stages

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Check the proposed cut on all normal edges, including back edges. -/
private theorem cut :
    edges.all (fun e => !(protectedBlocks.contains e.2) ||
      protectedBlocks.contains e.1 || (e.1 == guardBlock && e.2 == someBlock)) = true := by
  decide

variable {S G E D T B : Type}

/-- The closure reading memtag_globals can be arbitrary. A shared borrow
of absent DynInfo still yields None before and_then. -/
inductive Reach (tag : D → Option T) (info : Option D) (xs : List S) :
    Nat → List S → Prop where
  | entry : Reach tag info xs 0 xs
  | step {i j ys zs} (prior : Reach tag info xs i ys)
      (edge : (i,j) ∈ edges)
      (branch : i = guardBlock → j = if (info.bind tag).isSome then someBlock else noneBlock)
      (effect : i ≠ mutableBlock → zs = ys) : Reach tag info xs j zs

/-- Even the checked build's intermediate pointer checks cannot lead
to a mutable borrow when the lookup is empty. -/
theorem untouched {tag : D → Option T} {info : Option D} {xs ys : List S} {i : Nat}
    (run : Reach tag info xs i ys) (absent : info.bind tag = none) :
    i ∉ protectedBlocks ∧ ys = xs := by
  induction run with
  | entry => exact ⟨by decide,rfl⟩
  | @step i j ys zs _ edge branch effect ih =>
    have safe : i ≠ mutableBlock := fun eq => ih.1 (eq ▸ (by decide : mutableBlock ∈ protectedBlocks))
    refine ⟨?_,(effect safe).trans ih.2⟩
    intro inside
    have h := List.all_eq_true.mp cut (i,j) edge
    simp [inside,ih.1] at h
    have target := branch h.1
    rw [absent,h.2] at target
    exact (by decide : someBlock ≠ noneBlock) target

/-- The return projection comes from the aggregate operands in MIR.
Box allocation can use any representation. -/
def Returns (tag : D → Option T) (box : D → B) (p : Fields S G E D)
    (r : Fields S G E B) : Prop :=
  ∃ ys, Reach tag p.info p.outsecs successBlock ys ∧ pack box p ys = r

variable {tag : D → Option T} {box : D → B} {p : Fields S G E D} {r : Fields S G E B}

theorem preserved (run : Returns tag box p r) (absent : p.info.bind tag = none) :
    r.outsecs = p.outsecs ∧ r.got = p.got ∧ r.eh = p.eh ∧ r.info = p.info.map box := by
  obtain ⟨ys,path,rfl⟩ := run
  exact ⟨(untouched path absent).2,rfl,rfl,rfl⟩

private def follows (i : Nat) : List Nat → Bool
  | [] => i == successBlock
  | j :: js => edges.contains (i,j) && (i != guardBlock || j == noneBlock) && follows j js

private theorem continuation {i : Nat} {xs : List S} {info : Option D}
    (absent : info.bind tag = none) (path : Reach tag info xs i xs)
    (js : List Nat) (ok : follows i js) : Reach tag info xs successBlock xs := by
  induction js generalizing i with
  | nil =>
    simp [follows] at ok
    exact ok ▸ path
  | cons j js ih =>
    simp [follows] at ok
    refine ih (.step path ok.1.1 ?_ (fun _ => rfl)) ok.2
    intro eq
    rw [absent]
    exact ok.1.2.resolve_left (fun h => h eq)

/-- Nonemptiness of the projected success paths. This is not a
termination or success claim for the erased computations. -/
theorem possible (p : Fields S G E D) (tag : D → Option T) (box : D → B)
    (absent : p.info.bind tag = none) : ∃ r, Returns tag box p r :=
  ⟨_,p.outsecs,continuation absent .entry witness (by decide),rfl⟩

/-- Instantiate place with LayoutPlaces.place after staging. Neither
the LOAD order nor a nonempty filter intervenes. The whole GOT and
EhFrames survive, including the collected bit and plan. Rust retains
the fold of the
scan flags, while the route proof additionally tracks their history. -/
theorem copies {A : Type} (place : S → Place) (generated : E → Option A)
    (clear : G → Bool) (bits : List Bool) (run : Returns tag box p r)
    (staticInfo : p.info = none) (plain : generated p.eh = none)
    (collected : clear p.got = bits.foldl (fun acc b => acc && !b) true) :
    (r.outsecs.map place).toArray = (p.outsecs.map place).toArray ∧
      r.info = none ∧ generated r.eh = none ∧ clear r.got = bits.foldl (fun acc b => acc && !b) true := by
  obtain ⟨sections,got,eh,info⟩ := preserved run (by rw [staticInfo]; rfl)
  rw [sections,info,staticInfo,eh,got]
  exact ⟨rfl,rfl,plain,collected⟩

#print axioms untouched
#print axioms preserved
#print axioms possible
#print axioms copies
end DriverRetryCopy
