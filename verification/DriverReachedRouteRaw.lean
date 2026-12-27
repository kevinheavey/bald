import DriverReachedRoute
import DriverDirectChooseRaw
import DriverGuardBound

/-! Both strip modes of the raw ld.bfd direct domain. No cold-cache,
fresh-exit, rank or production control-flow claim is made here. -/
namespace LinkReference.Equivalence.DriverReachedRoute.Raw
open CoreLink (Files)
open DriverGnuDomain DriverStripParity DriverGuardBound
open DriverDirectChoose (options)
open DriverRouteFresh (Checks)
open DriverExitPair (mayRelax)
open DriverRouteEvidence
open LinkRoutes (Calls Stores)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {fs : Files} {ps : List String} {strip : Bool} {j : Command.Job} {o : SystemLink.Options}

/-- An opening is enough to recover the complete options even on a
duplicate. In particular the lazy duplicate case cannot occur here. -/
theorem identify (dom : Domain fs (argv strip ps)) (h : Reached inv fs (argv strip ps) j o) :
    j = (state strip ps).job ∧ o = options ∧ o.lazy = false ∧ o.static = true ∧
      o.machine = .x86 ∧ o.script = none := by
  obtain ⟨hand,src,inputs,op⟩ := h.opening
  have eq : j = (state strip ps).job := by
    obtain ⟨_,_,one,_,_,_,_⟩ := hand
    rw [parsed dom] at one
    cases Except.ok.inj one
    rfl
  subst j
  have opened : (job strip ps >>= System.opened).run fs = .ok (src,o,inputs) := by
    rw [exactJob dom]
    exact op
  have reads := (DriverDirectInputs.opens_iff dom).mp ⟨_,opened⟩
  obtain ⟨_,_,other,_⟩ := DriverDirectChoose.raw dom reads
  cases opened.symm.trans other
  exact ⟨rfl,rfl,rfl,rfl,h.x86,rfl⟩

/-- Rows may be omitted, regrouped and repeated. Domain membership alone
bounds their types, independently of eager object directory checks. -/
theorem scansOff (dom : Domain fs (argv strip ps)) {groups : List (List Nat)}
    (source : groups.flatten ⊆ (rows fs ps).flatten) :
    ∀ b ∈ groups.map mayRelax, b = false := by
  have all : ∀ code ∈ (rows fs ps).flatten, code = 2 := by
    intro code mem
    obtain ⟨row,hr,atRow⟩ := List.mem_flatten.mp mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,_,_,b,read,reg⟩ := DriverDomainOpen.directOfDomain dom p hp
    rw [bytesAt,read,Option.getD_some] at atRow
    exact pc32 reg code atRow
  intro b mem
  obtain ⟨group,hg,rfl⟩ := List.mem_map.mp mem
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨code,hc,yes⟩ := List.any_eq_true.mp hit
  have eq := all code (source (List.mem_flatten.mpr ⟨group,hg,hc⟩))
  subst code
  contradiction

def layout (xs : List String) (j : Command.Job) (o : SystemLink.Options)
    (d : Checks) (groups : List (List Nat)) :=
  layoutFor xs j o {d with scans := groups.map mayRelax}

theorem ordinary (dom : Domain fs (argv strip ps)) (h : Reached inv fs (argv strip ps) j o)
    (d : Checks) {groups : List (List Nat)} (source : groups.flatten ⊆ (rows fs ps).flatten) :
    Ordinary j (layout (argv strip ps) j o d groups) := by
  obtain ⟨rfl,_,_,_,x86,no⟩ := identify dom h
  obtain ⟨_,_,_,br,opt⟩ := switches (toggle dom true)
  have branch : (argv strip ps).contains "--branch-to-branch" = false := by
    cases strip <;> exact br
  have optimize : (argv strip ps).contains "--optimize-bb-jumps" = false := by
    cases strip <;> exact opt
  have pending : DriverRouteFresh.pending o d.script d.sections = none := by
    simp [DriverRouteFresh.pending,x86,no]
  refine ⟨rfl,rfl,rfl,?_,?_,.inl rfl,optimize,rfl,scansOff dom source,pending,rfl⟩
  · cases strip <;> intro bad <;> contradiction
  · simp only [layout,layoutFor,branch,Bool.false_eq_true,ite_false]

theorem settled (dom : Domain fs (argv strip ps)) (h : Reached inv fs (argv strip ps) j o)
    (d : Checks) {groups : List (List Nat)} (source : groups.flatten ⊆ (rows fs ps).flatten) :
    next (layout (argv strip ps) j o d groups) = .settled :=
  settle h rfl (ordinary dom h d source)

variable {i : Between} {c : Calls i.types} {mix : Nat → List Stores → ByteArray}
  {on_ : Files → List String → Prop} {bald : Linker}

/-- The implementation still owes the observed scan provenance, other
words, schedule, replay and output. Neither job nor options are free
parameters of this obligation. -/
theorem drivesFor (sub : ∀ fs xs, on_ fs xs → Domain fs xs)
    (observe : ∀ fs strip ps, on_ fs (argv strip ps) →
      Reached inv fs (argv strip ps) (state strip ps).job options →
      ∃ d, ∃ groups : List (List Nat), groups.flatten ⊆ (rows fs ps).flatten ∧
        Observed c inv mix bald fs (argv strip ps)
          (layout (argv strip ps) (state strip ps).job options d groups)) :
    DrivesFor c inv mix on_ bald := by
  apply DriverReachedRoute.drivesFor
  intro fs xs here j o h
  have dom := sub fs xs here
  obtain ⟨strip,ps,rfl,_⟩ := sub fs xs here
  obtain ⟨rfl,rfl,_⟩ := identify dom h
  obtain ⟨d,groups,source,obs⟩ := observe fs strip ps here h
  exact ⟨_,rfl,ordinary dom h d source,obs⟩

#print axioms identify
#print axioms scansOff
#print axioms ordinary
#print axioms settled
#print axioms drivesFor
end LinkReference.Equivalence.DriverReachedRoute.Raw
