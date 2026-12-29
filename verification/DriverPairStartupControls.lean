import DriverPairStartup
import DriverImageStartupTests

namespace LinkReference.Equivalence.DriverPairStartup.Controls
open SystemLink.Meaning DriverPositiveExample DriverImageStartup

private def base : Assignment :=
  ⟨fun _ => none,fun n => if n == ".init_array" then 4096 else 8192,none,17⟩

private def live : Rows (PC.program.grown []) base where
  rows := [(".bss",⟨8194,0⟩),(".text",⟨4096,9⟩),(".data",⟨8192,2⟩)]
  capacity := by decide
  covers := by
    rw [selected (extra := []) rfl]
    intro n mem
    simp at mem ⊢
    grind
  indexed := by simp [base]
  rela := by simp [base]

example : Endpoints base ∧ base.iplt = some (24,24) ∧
    base.array ".init_array" ≠ base.array ".fini_array" :=
  ⟨endpoints (live.hosts rfl),by decide,by decide⟩

private def pointer : Assignment :=
  {base with byName := fun n => if n == ".init_array" then some ⟨4096,8⟩ else none}

theorem addedPointer : ¬ Endpoints pointer ∧ ¬ Nonempty (Rows (PC.program.grown []) pointer) := by
  have bad : ¬ Endpoints pointer := by
    intro h
    have eq := h ("init_array",25,27) (by decide)
    exact absurd eq (by decide)
  exact ⟨bad,fun ⟨rows⟩ => bad (endpoints (rows.hosts rfl))⟩

private def rela : Assignment := {base with ifunc := some (some ⟨4096,24⟩)}

theorem addedRela : rela.iplt = some (4096,4120) ∧
    ¬ Nonempty (Rows (PC.program.grown []) rela) := by
  refine ⟨by decide,?_⟩
  rintro ⟨rows⟩
  have absent := (rows.hosts rfl).absent.1
  cases absent

example : {base with dot := 2^64 - 7}.iplt = none := by decide

private noncomputable def stale : SystemLink.Meaning.Places :=
  let first := ({} : Std.HashMap String Nat).insert "__init_array_start" 4096
  {PC.places with edge := first.insert "__init_array_end" 4104}

/-- Even a successful open and a clean routine check do not certify
a stale constructor endpoint on the very same file. -/
theorem staleEnd : File.open PC.own stale.startup = .ok PC.opened ∧
    let c := Case.mk (PC.program.grown []) stale PC.opened
    c.routines = true ∧ c.startsAndStops = false := by
  refine ⟨PC.opens_own,DriverNoRoutines.routines (DriverImageRoutines.pair rfl) ?_,?_⟩
  · change PC.places.startup.isSome = true
    kernel_rfl
  · apply DriverImageStartup.Tests.mismatch (x := 4096) (y := 4104)
    · simp only [stale,Std.HashMap.getElem?_insert] <;> decide
    · simp only [stale,Std.HashMap.getElem?_insert] <;> decide
    · decide

#print axioms addedPointer
#print axioms addedRela
#print axioms staleEnd
end LinkReference.Equivalence.DriverPairStartup.Controls
