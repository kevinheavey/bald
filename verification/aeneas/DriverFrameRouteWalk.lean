import DriverFrameReader
import DriverFrameStorage

/-! Connect each reader result to the store at its own file and section.
The walk supplies delivery order, earlier exits and allocation operands.
A missing decision or invalid coordinate fails before the store. -/
namespace DriverFrameRoute
open SystemLink LinkReference.Equivalence DriverGnuDomain
open DriverFrameChoice DriverFrameReader DriverFrameStorage

structure Walk where
  path : Mir.Path
  edges : Mir.Fork
  field : Nat
  base : Nat
  count : Nat
  lazyRow : Nat → Bool
  guards : Nat → Guards
  args : Nat → Args

def Checked (w : Walk) : Prop :=
  (∃ text, Mir.caller w.path text = some w.edges) ∧
  ∃ obj strings packed, ReaderMir.checked obj strings packed = some w.field

def deliver (w : Walk) (file : ObjectFile) (xs : List Placement) (i : Nat) :
    Option (List Placement) := do
  guard (i < file.sections.size ∧ w.base + 64*i < 2^64)
  let c ← readChoice file.bytes w.base i (lengths file.bytes w.count w.lazyRow)
    w.field w.path w.edges (w.guards i)
  update w.path (fun _ => c) w.args xs i

structure Trace (r : Resolved) (f : Nat) (ys : List Placement) where
  w : Walk
  checked : Checked w
  initial : List Placement
  order : List Nat
  ready : Ready w.path r.files[f]!.sections.size initial order
  once : w.path = .packed → order.Nodup
  run : order.foldlM (deliver w r.files[f]!) initial = some ys

def Produced (r : Resolved) (t : Table) : Prop :=
  t.length = r.files.size ∧ ∀ f xs, t[f]? = some xs → Nonempty (Trace r f xs)

variable {disk args selection} (ask : AsksSystemFor inv disk args selection)
    (files : ∀ file ∈ selection.link.source.files,
      Direct disk file.path ∧ disk.read file.path = some file.bytes)

include ask files in
theorem replay {w : Walk} (checked : Checked w) {f : Nat}
    (low : f < selection.link.source.files.size)
    {xs ys : List Placement} {order : List Nat}
    (run : order.foldlM (deliver w selection.link.source.files[f]!) xs = some ys) :
    order.foldlM (update w.path (choose selection.link.source f w.guards) w.args) xs =
      some ys := by
  obtain ⟨⟨_,caller⟩,_,_,_,reader⟩ := checked
  induction order generalizing xs with
  | nil => exact run
  | cons i rest ih =>
    cases step : deliver w selection.link.source.files[f]! xs i with
    | none => simp [List.foldlM_cons,step] at run
    | some mid =>
      simp only [List.foldlM_cons,step] at run
      have bounds : i < selection.link.source.files[f]!.sections.size ∧
          w.base + 64*i < 2^64 := by
        apply Decidable.byContradiction
        intro h
        simp [deliver,guard,h,failure] at step
      have decision := (DriverFrameReader.direct ask files (f := f) (i := i)
        ⟨low,bounds.1⟩ bounds.2 w.count w.lazyRow caller reader w.guards).2.1
      have store : update w.path (choose selection.link.source f w.guards) w.args xs i =
          some mid := by
        simp only [deliver,decision,guard,bounds,pure,bind] at step
        exact step
      simp only [List.foldlM_cons,store]
      exact ih run

include ask files in
theorem built {t : Table} (made : Produced selection.link.source t) :
    Built selection.link.source t := by
  refine ⟨made.1,fun f xs hit => ?_⟩
  obtain ⟨tr⟩ := made.2 f xs hit
  have low := (List.getElem?_eq_some_iff.mp hit).choose
  rw [made.1] at low
  exact ⟨⟨tr.w.path,tr.w.guards,tr.w.args,tr.order,tr.initial,tr.ready,tr.once,
    replay ask files tr.checked low tr.run⟩⟩

include ask files in
/-- Edits may copy across files. The final table still has the selected
directory shape, including files with no deliveries. -/
theorem final_table {t u : Table} {ops : List (Index × Edit)}
    (made : Produced selection.link.source t) (run : ops.foldlM edit t = some u) :
    Valid u ∧ u.length = selection.link.source.files.size ∧
      ∀ (f : Nat) (xs : List Placement), u[f]? = some xs → xs.length = selection.link.source.files[f]!.sections.size ∧
        xs.length ≤ 64 := by
  have b := built ask files made
  obtain ⟨safe,shape,_⟩ := edits (returned_table (directory ask files) b) run
  have len := congrArg List.length shape
  simp only [List.length_map] at len
  refine ⟨safe,len.trans b.1,fun f xs hit => ?_⟩
  have eq := congrArg (fun rows : List Nat => rows[f]?) shape
  simp only [List.getElem?_map,hit,Option.map_some] at eq
  obtain ⟨ys,old,same⟩ := Option.map_eq_some_iff.mp eq.symm
  obtain ⟨trace⟩ := b.2 f ys old
  have size := same.symm.trans ((effect trace.run).1.trans trace.ready.1)
  have low := (List.getElem?_eq_some_iff.mp old).choose
  rw [b.1] at low
  have mem : selection.link.source.files[f]! ∈ selection.link.source.files := by
    rw [getElem!_pos _ f low]
    exact Array.getElem_mem _
  obtain ⟨reg,_,_,readFile,sameFile⟩ := DriverFrameReader.source ask files _ mem
  exact ⟨size,size ▸ (coordinates reg readFile sameFile).few⟩

#print axioms replay
#print axioms built
#print axioms final_table
end DriverFrameRoute
