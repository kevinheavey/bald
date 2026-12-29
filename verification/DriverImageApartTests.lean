import DriverImageApartReturn

namespace LinkReference.Equivalence.DriverImageApart.Tests
open SystemLink.Meaning DriverPositiveExample
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Row := Nat × Nat
abbrev Raw := List (List Row)
def view : Tables Raw (List Row) Row := ⟨id,id,Prod.fst,Prod.snd⟩

def raw (provider : Nat) : Raw :=
  [[(0,0),(4294967295,0),(0,0),(4294967294,0),(4294967293,0)],
   [(0,0),(4294967295,provider),(4294967294,1),(4294967293,0)]]

theorem returned : view.Returned (raw 8) := by
  simp [Tables.Returned,Tables.At,view,raw]

example : view.read (raw 8) 0 2 = none ∧ view.read (raw 8) 0 4 = some (2,0) ∧
    view.read [[(1,0),(2,0)]] 0 0 = none ∧ view.read [[(1,0),(2,0)]] 0 1 = none := by
  decide

/-- Data may precede code. Both empty sections can point inside code. -/
example (w : SystemLink.Meaning.Places) (f : File) :
    let k : Case := ⟨PC.program.grown [],places (view.read (raw 8)) [(3,9),(1,2),(4,0)] w,f⟩
    k.listed = true ∧ k.apart = true ∧ Aligned k.program k.present :=
  fields (view.six returned) ⟨rfl,rfl,rfl,by simp⟩ w f

open SystemLink.Stages DriverBaseIndex
private noncomputable def spans (present : List (Nat × Nat)) :=
  let p := PC.program.grown []
  present.filterMap fun (i,base) =>
    let d := SystemLink.Stages.Slots.source p p.atoms[i]!
    if d.size != 0 && Case.whole d && !(d.zero && d.tls) then some (base,d.size) else none

private def check (xs : List (Nat × Nat)) :=
  let sorted := xs.mergeSort fun s t => s.1 ≤ t.1
  (sorted.zip (sorted.drop 1)).all fun (s,t) => s.1+s.2 ≤ t.1

private theorem reject {read : Bin} {hs : Hosts} (f : File) (x y : Nat)
    (ps : rows PC.program read hs = [(0,3),(1,y),(2,4),(3,x),(4,y+1),(5,4)])
    (fail : check (spans [(0,3),(1,y),(2,4),(3,x),(4,y+1),(5,4)]) = false) :
    (⟨PC.program.grown [],places read hs {},f⟩ : Case).apart = false := by
  let p := PC.program.grown []
  let k : Case := ⟨p,places read hs {},f⟩
  let xs := [(0,3),(1,y),(2,4),(3,x),(4,y+1),(5,4)]
  have range : List.range p.atoms.size = [0,1,2,3,4,5] := by unfold p; kernel_rfl
  have idx : Indexed p xs := by
    refine ⟨?_,?_,?_⟩
    · rw [show (List.range p.atoms.size).map (key p) =
        [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] from by unfold p; kernel_rfl]; decide
    · simp only [xs,List.map_cons,List.map_nil]; decide
    · simp [xs,show p.atoms.size = 6 from by unfold p; kernel_rfl]
  have base : k.places.base = bases p xs := by
    simp only [k,places,install,ps]
    rw [show p = PC.program from by unfold p; kernel_rfl]
  have get (i a : Nat) (m : (i,a) ∈ xs) : k.places.base[key p i]? = some a := by
    rw [base]; exact (idx.lookup _ _).mpr ⟨i,m,rfl⟩
  have eq : k.present = xs := by
    change (List.range p.atoms.size).filterMap (fun i => (k.places.base[key p i]?).map (i,·)) = _
    rw [range]
    simp only [List.filterMap_cons,get 0 3 (by simp [xs]),get 1 y (by simp [xs]),
      get 2 4 (by simp [xs]),get 3 x (by simp [xs]),get 4 (y+1) (by simp [xs]),get 5 4 (by simp [xs])]
    rfl
  change k.apart = false
  unfold Case.apart
  simp only [eq,data_source]
  exact Bool.and_eq_false_iff.mpr (.inl fail)

/-- The wrong offset collides inside a host even with disjoint hosts. -/
example (f : File) :
    (⟨PC.program.grown [],places (view.read (raw 7)) [(3,9),(1,2),(4,0)] {},f⟩ : Case).apart =
      false := by
  apply reject f 10 1 (by kernel_rfl)
  rw [show spans [(0,3),(1,1),(2,4),(3,10),(4,1+1),(5,4)] =
    [(3,8),(1,1),(10,1),(2,1)] from by kernel_rfl]
  decide_cbv

/-- The correct offset cannot rescue intersecting hosts. -/
example (f : File) :
    (⟨PC.program.grown [],places (view.read (raw 8)) [(3,9),(11,2),(4,0)] {},f⟩ : Case).apart =
      false := by
  apply reject f 11 11 (by kernel_rfl)
  rw [show spans [(0,3),(1,11),(2,4),(3,11),(4,11+1),(5,4)] =
    [(3,8),(11,1),(11,1),(12,1)] from by kernel_rfl]
  decide_cbv

end LinkReference.Equivalence.DriverImageApart.Tests
