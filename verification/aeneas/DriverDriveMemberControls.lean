import DriverDriveMemberMir

/-! Reordering, fallback, and mutations of the two return paths. -/
namespace LinkReference.Equivalence.DriverDriveMember.Controls
open Mir Aeneas.Control Aeneas.Control.Data

def run (xs : List Fields) :=
  execute (ε := Unit) Mir.append callback id xs xs

theorem firstWins (big other : Bool) :
    run [(62,big),(21,other)] = some (.ok (),[(62,big),(21,other)]) :=
  unchanged _ _ _ _ rfl

/-- A PPC64 head follows the explicit arm. Stop before its implementation
and never project the early return, even if the second file is x86-64. -/
theorem reversed (big other : Bool) :
    branch Mir.append 3 (some (21,big)) = some 5 ∧
    run [(21,big),(62,other)] = none := by
  cases big <;> cases other <;> decide +kernel

theorem noFiles : run [] = some (.ok (),[]) := by rfl

def replaceExit (c : Code) (pc : Nat) (e : Exit) : Code :=
  { c with graph := c.graph.modify pc fun b => b.map fun block => {block with exit := e} }

def wrongIndex := replaceExit Mir.append 4 (.switch
  (.value "copy (_4 as variant core::option::Option::Some)._0.1") [("21u16",5)] (some 32))

def wrongFallback := replaceExit Mir.append 4 (.switch
  (.value "copy (_4 as variant core::option::Option::Some)._0.0") [("21u16",5)] (some 5))

def noResult := replaceExit Mir.append 32 .abort

def badUnit : Code :=
  { Mir.append with writes := ⟨fun pc => if pc = 32 then some [
      ⟨"_11",.construct "()" none []⟩,
      ⟨"_0",.construct "core::result::Result<(), anyhow::Error>" (some 1) [.move "_11" .other]⟩]
    else Mir.append.writes.row? pc⟩ }

def badField : Code :=
  { callback with writes := ⟨fun pc => (callback.writes.row? pc).map fun row =>
      row.map fun w => if w.place = "_6" then
        ⟨"_6",.use (.copy "(*(*_4)).e_flags" .u32)⟩ else w⟩ }

def trial (m f : Code) :=
  execute (ε := Unit) m f id [(62,false)] ()

theorem reject :
    trial wrongIndex callback = none ∧
    trial wrongFallback callback = none ∧
    trial noResult callback = none ∧
    trial badUnit callback = none ∧
    trial Mir.append badField = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms firstWins
#print axioms reversed
#print axioms noFiles
#print axioms reject
end LinkReference.Equivalence.DriverDriveMember.Controls
