import DriverProductionRoot

/-! Local reads, in both directions. This is also the interface for failures
before there is a Program, including duplicate definitions. -/
namespace LinkReference.Equivalence.DriverProductionRoot
open CoreLink (Files)
open LinkRoutes (Types Calls Does start)

variable {T : Types} {front : Front T}
  {disk : Files} {args paths : List String} {x : Settings T} {us : Inputs (Object T)}

private theorem each_iff {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ ys.length = xs.length ∧
      ∀ i (h : i < xs.length), ∃ y, f xs[i] = some y ∧ ys[i]? = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp [List.mapM_cons,Option.bind_eq_some_iff]
    | cons y ys =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,List.cons.injEq,ih,
        List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨u,hu,vs,⟨len,pos⟩,rfl,rfl⟩
        refine ⟨len,?_⟩
        rintro (_ | i) h
        · exact ⟨u,hu,rfl⟩
        · exact pos i (Nat.lt_of_succ_lt_succ h)
      · rintro ⟨len,pos⟩
        obtain ⟨u,hu,eq⟩ := pos 0 (Nat.zero_lt_succ _)
        change some y = some u at eq
        cases eq
        exact ⟨y,hu,ys,⟨len,fun i h => pos (i+1) (Nat.succ_lt_succ h)⟩,rfl,rfl⟩

/-- The same bytes must both be read from disk and supplied to eager
parsing at the exact occurrence. The reverse direction constructs the
batch from local observations without a whole-driver success premise. -/
theorem expand_iff :
    expand front disk x paths = some us ↔ us.length = paths.length ∧
      ∀ i (h : i < paths.length), ∃ b u, disk.read paths[i] = some b ∧
        front.eager x i paths[i] b = some u ∧ us[i]? = some ⟨paths[i],b,u⟩ := by
  unfold expand
  rw [each_iff]
  simp only [List.length_finRange,List.getElem_finRange,worker,List.get_eq_getElem,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨len,rows⟩
    refine ⟨len,fun i h => ?_⟩
    obtain ⟨u,⟨b,hb,v,hv,rfl⟩,hu⟩ := rows i h
    exact ⟨b,v,hb,hv,hu⟩
  · rintro ⟨len,rows⟩
    refine ⟨len,fun i h => ?_⟩
    obtain ⟨b,u,hb,hu,row⟩ := rows i h
    exact ⟨_,⟨b,hb,u,hu,rfl⟩,row⟩

/-- The byte sequence used by the decoder can be supplied directly to
SameReading and Tabled, with multiplicities intact. -/
theorem diskBytes (batch : expand front disk x paths = some us) :
    paths.mapM disk.read = some (us.map Raw.bytes) := by
  obtain ⟨len,rows⟩ := expand_iff.mp batch
  refine (each_iff _ _ _).mpr ⟨by rw [List.length_map,len],?_⟩
  intro i h
  obtain ⟨b,u,d,_,row⟩ := rows i h
  exact ⟨b,d,by rw [List.getElem?_map,row]; rfl⟩

/-- Missing files and failed worker reads cannot be hidden by an empty
selection or a later successful bind. -/
theorem failed (tail : Calls T) (cmd : front.command disk args = some (x,paths))
    {i : Nat} (h : i < paths.length)
    (bad : ∀ b, disk.read paths[i] = some b → front.eager x i paths[i] b = none) :
    (calls front tail).openInputs disk args = none ∧
    (driven (i := between T) (calls front tail)).link disk args = none := by
  have no : expand front disk x paths = none := by
    cases e : expand front disk x paths with
    | none => rfl
    | some us =>
      obtain ⟨b,u,hb,hu,_⟩ := (expand_iff.mp e).2 i h
      rw [bad b hb] at hu
      cases hu
  have first : (calls front tail).openInputs disk args = none := by
    rw [opened front tail cmd,no]; rfl
  refine ⟨first,?_⟩
  rw [driven_link]
  apply LinkRoutes.link_none_inputs
  unfold LinkRoutes.Stage.inputs
  rw [first]; rfl

/-- The actual replay prefix from start, before any choice of binding,
marking, layout, mix or output. -/
theorem prefixRun (tail : Calls T) (mix : Nat → List LinkRoutes.Stores → ByteArray)
    (cmd : front.command disk args = some (x,paths)) (batch : expand front disk x paths = some us) :
    Does (calls front tail) mix disk args (start (calls front tail))
      [.call .openInputs true,.call .select true,.call .parse true]
      { start (calls front tail) with command := some (x,us), raw := some us, objects := some (us.map Raw.object) } := by
  refine .returned (t := ({ start (calls front tail) with command := some (x,us) } : LinkRoutes.State (between T).types)) ?_ ?_
  · change some (do return ({ start (calls front tail) with
        command := some (← (calls front tail).openInputs disk args) } : LinkRoutes.State (between T).types)) = _
    rw [opened front tail cmd,batch]; rfl
  refine .returned (t := ({ start (calls front tail) with command := some (x,us), raw := some us } : LinkRoutes.State (between T).types)) rfl ?_
  refine .returned ?_ .nil
  change some (do return ({ start (calls front tail) with
    command := some (x,us), raw := some us, objects := some (← us.mapM (calls front tail).parse) } :
    LinkRoutes.State (between T).types)) = _
  rw [materialized]; rfl

#print axioms expand_iff
#print axioms diskBytes
#print axioms failed
#print axioms prefixRun
end LinkReference.Equivalence.DriverProductionRoot
