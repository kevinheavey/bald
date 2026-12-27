import DriverInputSchedulerPar

/-! The non-Once branches in open_groups. Recover the actual map_par
calls from collect, even when some calls returned Rust Err. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Scheduler
open DirectInputOrder (Index)
open Aeneas Aeneas.Std Result bald_par

variable {paths : List String} {I A F V : Type}

theorem numberedRange (par : Par) (fits : paths.length ≤ Std.Usize.max) :
    ∃ xs, ParLaws.Gives rayon.range.IterUsize.Insts.RayonIterParallelIteratorUsize
      ⟨par,bounds fits⟩ xs ∧ xs.map (·.val) = List.range' 0 paths.length := by
  refine ⟨_,ParLaws.gives_range par (bounds fits),?_⟩
  rw [indices]
  apply List.ext_getElem
  · simp
  · intro k h h'
    simp [number]

private theorem ordered (pos : A → Nat) (w : Index paths → V)
    {xs : List A} {ys : List V}
    (pairs : List.Forall₂ (fun a y => ∀ i : Index paths, pos a = i.val → y = w i) xs ys)
    (is : List (Index paths)) (order : xs.map pos = is.map Fin.val) : ys = is.map w := by
  induction pairs generalizing is with
  | nil => cases is <;> simp_all
  | cons one _ ih =>
    cases is with
    | nil => simp at order
    | cons i is =>
      obtain ⟨same,more⟩ := List.cons.inj order
      rw [List.map_cons,one i same,ih is more]

/-- Use numberedRange for small parallel batches, or enumerateSizes
for stat hints without priority spawns. The local equation relates a
single returned value to the existing worker. It does not require that
the worker succeed, or even that the closure always return. -/
theorem mapPar {T : LinkRoutes.Types} (front : Front T) (disk : CoreLink.Files)
    (x : Settings T) {inst : rayon.iter.ParallelIterator I A} {iter : I} {xs : List A}
    (items : ParLaws.Gives inst iter xs) (pos : A → Nat)
    (numbers : xs.map pos = List.range' 0 paths.length)
    (fn : Nested F A V) (f : F) (project : V → Option (Raw (Object T)))
    (localCall : ∀ par a y, fn.fn.call f (par,a) = ok y →
      ∀ i : Index paths, pos a = i.val → project y = worker front disk x paths i)
    {v : alloc.vec.Vec V}
    (ran : rayon.iter.ParallelIterator.collect.default
      (rayon.iter.map.Map.Insts.RayonIterParallelIterator inst fn)
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator V) ⟨iter,f⟩ = ok v) :
    v.val.map project = (List.finRange paths.length).map (worker front disk x paths) ∧
    (v.val.map project).mapM id = expand front disk x paths := by
  have pairs := ParLaws.collect_map_par items fn f ran
  have rows : v.val.map project = (List.finRange paths.length).map (worker front disk x paths) := by
    apply ordered pos _ (xs := xs)
    · rw [List.forall₂_map_right_iff]
      exact pairs.imp fun a y ⟨par,h⟩ => localCall par a y h
    · rw [numbers]
      apply List.ext_getElem
      · simp
      · intro k h h'
        simp
  refine ⟨rows,?_⟩
  rw [rows]
  unfold expand
  generalize List.finRange paths.length = is
  induction is with
  | nil => rfl
  | cons i is ih => simp [List.mapM_cons,ih]

#print axioms numberedRange
#print axioms mapPar
end LinkReference.Equivalence.DriverProductionRoot.Scheduler
