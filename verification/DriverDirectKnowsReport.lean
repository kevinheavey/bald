import DriverRegularKeep
import DriverTwiceBind
import DriverDirectKnowsOwner

/-! Observe the prefix model's returned binding at the spellings in the
input tables. File ordinals come from the parsed list, even for repeats.
Neither the reference global table nor its live set enters this report. -/
namespace LinkReference.Equivalence.DriverDirectKnows
open Std SystemLink SystemLink.Meaning SystemLink.Stages DriverRegularKeep DriverTwicePair
open DriverGnuDomain
open DriverDirectChoose (options)

abbrev inputs (x : Run) : List ObjectFile := x.files

def spellings (x : Run) : List String :=
  (rows (inputs x)).flatten.map CoreLink.Offer.name

def readHome (x : Run) (name : String) : Home :=
  match (x.binding name).winner with
  | none => .missing
  | some (f,j) =>
    let u := (inputs x).toArray[f]!
    let y := u.symbols[j]!
    match y.location with
    | .inside n =>
      let us := Chosen.numbered ((inputs x).toArray.map ObjectFile.path).toList
      .inside us.toArray[f]! n y.value
    | .absolute => .absolute y.value
    | _ => .missing

def table (x : Run) (names : List String) : HashMap String Home :=
  names.foldr (fun name acc => acc.insert name (readHome x name)) {}

def base (x : Run) : Chosen := {homes := table x (spellings x)}

def seen (x : Run) := DriverRegularKeep.observed x (base x)

variable {x : Run} {p : Selection} {k : Key}

theorem lookup {name : String} {names : List String} (mem : name ∈ names) :
    (table x names)[name]? = some (readHome x name) := by
  induction names with
  | nil => cases mem
  | cons a as ih =>
    by_cases eq : a = name
    · subst a
      simp [table]
    · have tail := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      simpa [table,HashMap.getElem?_insert,eq] using tail

variable {disk : CoreLink.Files} {strip : Bool} {paths : List String}

theorem winner (run : (driven (calls options strip)).select disk (argv strip paths) = some x)
    {f j : Nat} {u : ObjectFile} {name : String} (slot : (inputs x)[f]? = some u)
    (offer : ⟨name,j,.regular false⟩ ∈ (u.summary {}).offers) :
    (x.binding name).winner = some (f,j) ∧ name ∈ spellings x := by
  obtain ⟨_,parsed,bound,_⟩ := LinkRoutes.known run
  rw [binding parsed,show options.multiple = false by kernel_rfl] at bound
  split at bound
  · rename_i clean
    have atRow : (rows (inputs x))[f]? = some (u.summary {}).offers.toList := by
      simp [rows,List.getElem?_map,slot]
    have mem := Array.mem_toList_iff.mpr offer
    rw [← Option.some.inj bound]
    exact ⟨DriverTwiceBind.owner clean atRow mem,List.mem_map.mpr
      ⟨_,List.mem_flatten.mpr ⟨_,List.mem_of_getElem? atRow,mem⟩,rfl⟩⟩
  · contradiction

theorem Evidence.home (h : Evidence p k)
    (run : (driven (calls options strip)).select disk (argv strip paths) = some x)
    (files : p.link.source.files = (inputs x).toArray)
    (ordinary : ∀ u ∈ (inputs x), u.path ≠ "<common>") (global : p.link.isGlobal k = true) :
    (seen x).homes[p.link.name k]? = some (Chosen.home p k) := by
  obtain ⟨f,j,u,own,slot,offer⟩ := h
  rw [files, List.getElem?_toArray] at slot
  obtain ⟨win,name⟩ := winner run slot offer
  have path := ordinary u (List.mem_of_getElem? slot)
  have file : (inputs x).toArray[f]! = u := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp slot
    simpa [getElem!_pos,lt] using eq
  change (table x (spellings x))[p.link.name k]? = _
  rw [lookup name]
  cases loc : u.symbols[j]!.location <;>
    simp [readHome,win,Chosen.home,Chosen.homeIn,Chosen.units,Linkage.place,
      Linkage.definition,global,own,files,file,loc,path]

theorem definitions (run : (driven (calls options strip)).select disk (argv strip paths) = some x)
    (files : p.link.source.files = (inputs x).toArray)
    (ordinary : ∀ u ∈ (inputs x), u.path ≠ "<common>")
    (evidence : ∀ k ∈ (seen x).used p, Evidence p k) : (seen x).moved p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro k used
  have home := (evidence k used).home run files ordinary (List.mem_filter.mp used).2
  simp [home,Chosen.home]

#print axioms lookup
#print axioms winner
#print axioms Evidence.home
#print axioms definitions
end LinkReference.Equivalence.DriverDirectKnows
