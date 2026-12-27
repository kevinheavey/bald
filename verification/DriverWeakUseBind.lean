import DriverWeakUseScan
import ShortMarksProofs

/-! From selected symbol tables to the global used by the scan. -/
namespace DriverWeakUse
open SystemLink

/-- A name can have a row without a winning offer. Account for all other files and command roots as well. -/
structure Optional (c : Choosing) (roots : List String) (name : String) : Prop where
  absent : (c.table.find? name).bind (·.chosen) = none
  unforced : name ∉ roots
  weak : ∀ f i, Short.Mentioned c name f i →
    let s := c.files[f]!.symbols[i]!
    s.location = .undefined → referenceName s.name = name → s.binding = 2
  noCommon : ∀ f i, Short.Mentioned c name f i →
    let s := c.files[f]!.symbols[i]!
    s.location = .common → (definedNames s.name).headD s.name ≠ name

/-- Number the actual ELF symbol, even with unrelated files and roots.
The chosen objects are numbered in load order. Only names and globals
must be preserved here, so section and address choices remain free. -/
theorem bind {c : Choosing} {roots : List String} {f i : Nat} {l : Linkage}
    {before after : List Loaded} {s : InputSymbol}
    (order : c.order.toList = before ++ Loaded.object f :: after)
    (number : (before.filter Loaded.isObject).length = f)
    (pos : 1 ≤ i) (row : c.files[f]!.symbols[i]? = some s)
    (weak : s.binding = 2) (undef : s.location = .undefined)
    (optional : Optional c roots (referenceName s.name))
    (names : l.source.names = (Resolved.collect c roots).names)
    (globals : l.source.globals = (Resolved.collect c roots).globals) :
    Bound l (l.key f i) := by
  obtain ⟨noted,_,numbered⟩ := Resolved.collect_noted c roots
  obtain ⟨ks,table,_,_,symbols⟩ := numbered before f after order
  rw [number] at table
  have size := (Array.getElem?_eq_some_iff.mp row).1
  have symbol := symbols i pos (by omega)
  have at_ : c.files[f]!.symbols[i]! = s := by rw [getElem!_def,row]
  simp only [at_,weak,undef,ite_true,List.headD_cons] at symbol
  obtain ⟨k,entry,g,found,name⟩ := symbol
  have key : l.key f i = k := by
    simp [Linkage.key,names,getElem!_def,table,entry]
  rw [key]
  refine ⟨g,by rw [globals]; exact found,?_,?_⟩
  · have owner := (noted.marks found).1
    rw [name,Choosing.owner,optional.absent] at owner
    exact congrArg Prod.fst owner
  · apply Bool.eq_false_iff.mpr
    intro strong
    have insists := (Short.strong_from noted found).mp strong
    rw [name] at insists
    obtain ⟨a,b,mention,insist⟩ := insists.resolve_left optional.unforced
    rcases insist with ⟨u,hard,n⟩ | ⟨common,n⟩
    · exact hard (optional.weak a b mention u n)
    · exact optional.noCommon a b mention common n

end DriverWeakUse
