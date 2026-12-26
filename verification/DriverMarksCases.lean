import DriverMarks

/-! A small driver instance and a bad version fold. -/
namespace DriverMarks.Cases
open LinkRoutes

def a : Id := (0,1)
def b : Id := (0,2)
def c : Id := (0,3)
def mid : Table := [([97],some a),([98],some b)]
def final : Table := mid ++ [("_end".toList.map Char.toNat,none)]

def binding : Binding where
  mid := mid
  assigned := final
  final := final
  versions := []
  accepted := by decide
  assignment := by
    refine ⟨Bytes × Option Id,Prod.fst,Prod.snd,mid,final,rfl,rfl,?_⟩
    intro _ i g h
    have lt : i < mid.length := by
      apply Nat.lt_of_not_ge
      intro bad
      rw [List.getElem?_eq_none bad] at h
      cases h
    exact ⟨g,by rw [final,List.getElem?_append_left lt,h],rfl,rfl⟩
  fresh := by simp [final]
  fold := fun _ _ h => .inl h

def p : Prepared where
  binding := binding
  home := some
  slot _ n := if n = 2 then some 1 else none
  valid := by
    intro f n i h
    split at h
    · cases h
      decide
    · cases h
  ref f k := if (f,k) = (0,0) then some 2 else none
  entry := [97]

def marks (xs : List Id) : Roots := fun s => s ∈ xs

noncomputable def mask (r : Roots) : Option Mask := by
  classical
  exact some fun f n => decide (r (f,n))

noncomputable def graph : Graph where
  frames _ _ := False
  pins _ := False
  late := marks [a,c]
  edge ts x y := x = a ∧ ts 0 0 = some y
  names _ _ := False
  sweep := mask

def types : Types :=
  ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Table,Table,List Id,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- Only calls through collection matter. The entry marks a, its reference
marks b, and the late -u root adds c. Binding has appended a linker bound. -/
noncomputable def calls : Calls types where
  openInputs _ _ := some ((),())
  select _ _ _ := some [()]
  parse := some
  comdat _ _ := some ()
  globals _ _ := some ()
  edges _ _ := some ()
  winners _ _ _ _ := mid
  bind _ _ _ _ := some final
  overlaps _ _ w := allowed w []
  markEarly _ _ _ _ _ := [a]
  drain _ xs := if List.contains xs a then List.append (p.early 0 0).toList xs else xs
  finishMarks _ _ _ _ xs := mask (marks (c :: xs))
  collect _ _ _ _ _ := mask (marks [c,b,a])
  collects _ := true
  kept _ _ _ := true
  classify _ _ _ := none
  undefined _ _ _ _ := none
  bin _ _ _ _ := none
  references _ _ _ _ := none
  scan _ _ _ _ _ _ := none
  place _ _ _ _ _ := none
  shape _ _ _ _ _ _ := none
  frames _ _ _ _ _ := none
  assign _ _ _ _ _ := none
  first := ()
  next _ _ _ _ _ := none
  count _ := 0
  sizes _ := []
  sections _ := ()
  extent _ _ _ _ _ := none
  contents _ _ _ _ _ := none
  dynamic _ _ _ _ _ := none
  unwind _ _ _ _ _ := none
  tables _ _ _ _ _ := none
  headers _ _ _ _ _ := none
  identify _ _ := none

noncomputable def view : View types where
  prepare _ _ _ _ _ _ := p
  graph _ _ _ _ _ := graph
  held := marks

theorem initial_marks : marks [a] = initial graph p.early (p.root mid) := by
  funext s
  change (s ∈ [a]) = ((False ∨ False) ∨ p.root mid s)
  simp [Prepared.root,p,mid,eq_comm]

theorem drained : DrainRun graph p.early (marks [a]) (marks [b,a]) := by
  refine ⟨graph.edge p.early,fun _ _ => False,marks [b,a],fun _ _ e => e.resolve_left id,?_,?_⟩
  · funext n
    apply propext
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | old
      · exact .next (.root (a := a) List.mem_cons_self) ⟨rfl,rfl⟩
      · exact .root old
    · intro h
      cases h with
      | root old => exact List.mem_cons_of_mem b old
      | next _ e =>
        have eq : some b = some n := e.2
        cases eq
        exact List.mem_cons_self
  · funext n
    apply propext
    refine ⟨fun h => .root h,?_⟩
    intro h
    cases h with
    | root old => exact old
    | next _ e =>
      have eq : some b = some n := (e.resolve_left id).2
      cases eq
      exact List.mem_cons_self

theorem finished :
    graph.least p.early (fun s => marks [b,a] s ∨ graph.late s) = marks [c,b,a] := by
  funext s
  apply propext
  constructor
  · intro h
    refine h (marks [c,b,a]) ?_ ?_ (fun _ bad => False.elim bad)
    · intro n hn
      change n ∈ [b,a] ∨ n ∈ [a,c] at hn
      simp only [marks,List.mem_cons,List.not_mem_nil] at hn ⊢
      grind
    · intro x y edge _
      have eq : some b = some y := edge.2
      simp [marks,← Option.some.inj eq]
  · intro hs t has _ _
    apply has s
    change s ∈ [b,a] ∨ s ∈ [a,c]
    simp only [marks,List.mem_cons,List.not_mem_nil] at hs ⊢
    grind

theorem runs : Runs calls () () view := by
  intro x xs raw us d s e z _ _ _ _ _ _ _ bind
  change some final = some z at bind
  cases bind
  have recheck : ∀ n, p.root final n → graph.late n := by
    intro n h
    change n ∈ [a,c]
    simp [Prepared.root,p,final,mid] at h
    simp [h]
  refine ⟨recheck,initial_marks,drained,?_,?_⟩
  · exact (congrArg mask finished).symm
  · have eq : graph.roots p.bound (p.root final) = marks [a,c] := by
      funext n
      change (((False ∨ False) ∨ p.root final n) ∨ n ∈ [a,c]) = (n ∈ [a,c])
      simp only [false_or]
      exact propext (or_iff_right_of_imp (recheck n))
    change mask (marks [c,b,a]) = mask (graph.least p.bound (graph.roots p.bound (p.root final)))
    rw [eq]
    apply congrArg mask
    funext n
    apply propext
    constructor
    · intro hn t has closed _
      simp only [marks,List.mem_cons,List.not_mem_nil] at hn
      rcases hn with rfl | rfl | rfl | bad
      · exact has c (by simp [marks])
      · exact closed a b ⟨rfl,rfl⟩ (has a List.mem_cons_self)
      · exact has a List.mem_cons_self
      · cases bad
    · intro h
      refine h (marks [c,b,a]) ?_ ?_ (fun _ bad => False.elim bad)
      · simp [marks]
      · intro x y e _
        have he : some b = some y := e.2
        simp [marks,← Option.some.inj he]

theorem early_case :
    calls.overlaps () [()] mid = true ∧
    calls.drain [()] (calls.markEarly () [()] () mid ()) = [b,a] ∧
    calls.finishMarks () [()] () final [b,a] = calls.collect () [()] () final () := by
  refine ⟨rfl,rfl,?_⟩
  exact overlap calls () () runs () () [()] [()] () () () final rfl rfl rfl rfl rfl rfl rfl rfl

/-- Dropping the base-name test admits x@V even though x is defined.
Folding changes the answer used by a live relocation from absent to b. -/
def version : Version := ⟨[120],[86],true⟩
def before : Table := [(version.name,none),(version.base,some b)]
def after : Table := [(version.name,some b),(version.base,some b)]

theorem bad_fold :
    clearName before version.name = true ∧ allowed before [version] = false ∧
    answer before some 0 = none ∧ answer after some 0 = some b := by decide

/-- With that changed target the first drain misses b and the late
entry recheck cannot repair it. The full collection does reach b. -/
def row (gs : Table) : Targets := fun _ _ => answer gs some 0

theorem lost_section :
    ¬graph.least (row before) (marks [a,c]) b ∧
      graph.least (row after) (marks [a,c]) b := by
  constructor
  · intro h
    have missing : b ∉ [a,c] := by decide
    apply missing
    refine h (marks [a,c]) (fun _ h => h) ?_ (fun _ bad => False.elim bad)
    intro x y e _
    have impossible : (none : Option Id) = some y := e.2
    cases impossible
  · exact fun _ has closed _ => closed a b ⟨rfl,rfl⟩ (has a List.mem_cons_self)

#print axioms lost_section
#print axioms early_case
#print axioms bad_fold
end DriverMarks.Cases
