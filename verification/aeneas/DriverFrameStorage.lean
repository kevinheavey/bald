import DriverFrameStorageEdits
import DriverFrameChoice

/-! From successful placement stores to the three ordinary constructors
of DriverProductionFrames.Route. No condition on the contents of the
returned table. Input order and resolved allocation operands come from
the enclosing walks. The caller still identifies the directory read by
the classifier and the storage reborrowed by the next stage. -/
namespace DriverFrameStorage
open DriverFrameChoice SystemLink LinkReference.Equivalence DriverGnuDomain

/-- Each file has its own placement slice. A packed conversion consumes
a class once, before its bytes are overwritten. -/
structure FileRun (r : Resolved) (f : Nat) (ys : List Placement) where
  path : Mir.Path
  g : Nat → Guards
  args : Nat → Args
  order : List Nat
  initial : List Placement
  ready : Ready path r.files[f]!.sections.size initial order
  once : path = .packed → order.Nodup
  run : order.foldlM (update path (choose r f g) args) initial = some ys

def Built (r : Resolved) (t : Table) : Prop :=
  t.length = r.files.size ∧ ∀ f xs, t[f]? = some xs → Nonempty (FileRun r f xs)

variable {r : Resolved} {t u : Table} {ops : List (Index × Edit)}

theorem returned_table (src : Directory r) (built : Built r t) : Valid t := by
  rintro ⟨f,i⟩ p atRow
  unfold read at atRow
  obtain ⟨xs,file,slotAt⟩ := Option.bind_eq_some_iff.mp atRow
  obtain ⟨trace⟩ := built.2 f xs file
  have low : f < r.files.size := by
    rw [← built.1]
    exact (List.getElem?_eq_some_iff.mp file).choose
  have slot : (loop r.files[f]!.sections.size (choose r f trace.g)
      (allocation ∘ trace.args) trace.order)[i]? = some (view p) := by
    rw [← correspondence trace.ready trace.run,List.getElem?_map]
    exact congrArg (Option.map view) slotAt
  exact (returned src low slot rfl (fun _ => rfl)).1

/-- A reborrow copies the two machine words. The decoder interface is
exactly the result shape of BaldStageTables.merge_exact and output_exact.
The representation and decoder laws are uniform in the placement. -/
theorem routes {disk args selection} (ask : AsksSystemFor inv disk args selection)
    (files : ∀ file ∈ selection.link.source.files,
      Direct disk file.path ∧ disk.read file.path = some file.bytes)
    (built : Built selection.link.source t) (run : ops.foldlM edit t = some u)
    {P M O A B : Type} (borrow : BitVec 32 → BitVec 64 → P)
    (target offset : P → Nat)
    (fields : ∀ w x, target (borrow w x) = w.toNat ∧ offset (borrow w x) = x.toNat)
    (mv : M → Nat) (ov : O → Nat)
    (makeM : ∀ n < 2^32, ∃ id, mv id = n)
    (makeO : ∀ n < 2^32, ∃ id, ov id = n)
    (okM : Option M → A) (okO : Option O → B) (merge : P → A) (output : P → B)
    (mergeExact : ∀ p, ∃ a, merge p = okM a ∧ ∀ m, a = some m ↔ target p = 2 ∧ mv m = offset p)
    (outputExact : ∀ p, ∃ a, output p = okO a ∧ ∀ o, a = some o ↔
      2 < target p ∧ ov o + target p = 2^32 - 1)
    {f i : Nat} {p : P}
    (hit : (read u (f,i)).map (fun q => borrow q.outSec q.offset) = some p) :
    target p = 0 ∨ (∃ m, merge p = okM (some m)) ∨ ∃ o, output p = okO (some o) := by
  obtain ⟨q,here,rfl⟩ := Option.map_eq_some_iff.mp hit
  have safe := (edits (returned_table (directory ask files) built) run).1 _ q here
  obtain ⟨tag,off⟩ := fields q.outSec q.offset
  exact alternatives safe mv ov makeM makeO tag (fun _ => off) okM okO _ _
    (mergeExact _) (outputExact _)

#print axioms returned_table
#print axioms routes
end DriverFrameStorage
