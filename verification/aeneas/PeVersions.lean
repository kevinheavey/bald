import ArgsPeValues

/-! The subsystem version of a MinGW link from any run of `--subsystem` names and numeric version switches. -/
open Aeneas Aeneas.Std Result bald_args_pe_values
namespace PeVersions
set_option linter.unusedSimpArgs false

/-- A name with the version components after it, or one numeric switch. -/
inductive Event where
  | subsystem (major minor : Option Std.U16)
  | component (which : mingw.VersionComponent) (value : Std.U16)

def Event.apply (pe : bald_args_pe.PeArgs) : Event → Result bald_args_pe.PeArgs
  | .subsystem major minor => mingw.name_versions pe major minor true
  | .component which value => mingw.VersionComponent.set which pe value true

def Event.major : Event → Option Std.U16
  | .subsystem major _ => major
  | .component .SubsystemMajor value => some value
  | _ => none

def Event.minor : Event → Option Std.U16
  | .subsystem _ minor => minor
  | .component .SubsystemMinor value => some value
  | _ => none

def Event.numeric : Event → Bool
  | .component .. => true
  | _ => false

/-- The last value given by some option, or the one before all of them. -/
def last (field : Event → Option Std.U16) (first : Std.U16) (history : List Event) : Std.U16 :=
  (history.reverse.findSome? field).getD first

/-- LLVM's MinGW driver writes the last value of each component if any numeric switch was used. Otherwise only
the last name counts, and a component that it leaves out is that of 6.0. -/
def version (first : Std.U16 × Std.U16) (history : List Event) : Std.U16 × Std.U16 :=
  if history.any Event.numeric then (last Event.major first.1 history,last Event.minor first.2 history)
  else match history.getLast? with
    | some e => (e.major.getD 6#u16,e.minor.getD 0#u16)
    | none => first

/-- Any run of options from settings with equal versions, before any numeric switch. -/
theorem history_exact (pe : bald_args_pe.PeArgs) (history : List Event) (first : Std.U16 × Std.U16)
    (fresh : pe.header.mingw_version_components = false) (same : pe.header.subsystem_version = first ∧ pe.header.mingw_subsystem_version = first) :
    ∃ after, history.foldlM Event.apply pe = ok after ∧ after.header.subsystem_version = version first history := by
  suffices ∃ after, history.foldlM Event.apply pe = ok after ∧ after.header.subsystem_version = version first history ∧
      after.header.mingw_subsystem_version = (last Event.major first.1 history,last Event.minor first.2 history) ∧
      after.header.mingw_version_components = history.any Event.numeric from this.imp fun _ h => ⟨h.1,h.2.1⟩
  induction history using List.reverseRecOn with
  | nil => exact ⟨pe,rfl,by simp [version,same],by simp [last,same],by simp [fresh]⟩
  | append_singleton history e ih =>
    obtain ⟨before,run,v,m,c⟩ := ih
    rw [List.foldlM_append,run]
    have l1 (f : Event → Option Std.U16) (d) : last f d (history ++ [e]) = (f e).getD (last f d history) := by
      simp only [last,List.reverse_append,List.reverse_singleton,List.singleton_append,List.findSome?_cons]
      cases f e <;> rfl
    have any : (history ++ [e]).any Event.numeric = (history.any Event.numeric || e.numeric) := by simp
    have end_ : (history ++ [e]).getLast? = some e := by simp
    simp only [version] at v
    simp only [version,l1,any,end_]
    generalize last Event.major first.1 history = a at *
    generalize last Event.minor first.2 history = b at *
    cases o1 : before.header.os_version
    cases o2 : before.header.image_version
    cases o3 : before.header.subsystem_version
    rcases e with ⟨major,minor⟩ | ⟨which,value⟩
    · cases c' : history.any Event.numeric <;> cases major <;> cases minor <;>
        simp_all [Event.apply,Event.major,Event.minor,Event.numeric,mingw.name_versions,lift]
    · cases c' : history.any Event.numeric <;> cases which <;>
        simp_all [Event.apply,Event.major,Event.minor,Event.numeric,mingw.VersionComponent.set]

/-- `--subsystem windows:10.0 --minor-subsystem-version 2` -/
theorem history_example (pe : bald_args_pe.PeArgs) : ∃ after,
    [Event.subsystem (some 10#u16) (some 0#u16),.component .SubsystemMinor 2#u16].foldlM Event.apply {pe with header := {pe.header with
      mingw_version_components := false, subsystem_version := (6#u16,0#u16), mingw_subsystem_version := (6#u16,0#u16)}} = ok after ∧
      after.header.subsystem_version = (10#u16,2#u16) :=
  history_exact _ _ (6#u16,0#u16) rfl ⟨rfl,rfl⟩

#print axioms history_exact
#print axioms history_example
end PeVersions
