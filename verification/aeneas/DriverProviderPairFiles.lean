import DriverProviderPairUse
import DriverBindOrdinaryPair

/-! Use the actual search on PC.inputs, before asking for any winner.
The occurrence-specific guards inspect the section named by each row. -/
namespace LinkReference.Equivalence.DriverProviderPair
open DriverBoundPair
open DriverBindOrdinary.Pair (chosen pair)
open DriverPositiveExample.PC (program a)
open DriverStrongHome (Strong)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem same : chosen.files = program.link.source.files := pair.trans DriverHomePair.pair.symm

theorem order : paths = (chosen.files.map (·.path)).toList := by rw [pair]; kernel_rfl

theorem unique {n f j g k} (x : Strong chosen.files n f j) (y : Strong chosen.files n g k) :
    f = g ∧ j = k := by
  rw [same] at x y
  exact DriverHomePair.unique x y

theorem strongStart : Strong chosen.files "_start" 0 1 := by
  rw [pair]
  exact ⟨by decide +kernel,by decide +kernel,by kernel_rfl,rfl,.inl ⟨1,rfl⟩⟩

theorem strongTarget : Strong chosen.files "f" 1 1 := by
  rw [pair]
  exact ⟨by decide +kernel,by decide +kernel,by kernel_rfl,rfl,.inl ⟨1,rfl⟩⟩

theorem clean {n f j} (st : Strong chosen.files n f j) {sec}
    (loc : chosen.files[f]!.symbols[j]!.location = .inside sec) :
    chosen.files[f]!.sections[sec]!.flags &&& 0x80000000 = 0 ∧
    ∀ g ∈ chosen.files[f]!.comdats, sec ∉ g.members := by
  rw [same] at st loc ⊢
  have pos := DriverHomePair.defined st.file st.row (by rw [loc]; intro e; cases e)
  rw [DriverHomePair.pair] at loc ⊢
  rcases pos with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    change SystemLink.Location.inside 1 = .inside sec at loc
    cases loc
    exact ⟨by kernel_rfl,fun g m => by change g ∈ [] at m; cases m⟩

theorem kind : chosen.files[1]!.symbols[1]!.kind = 0 := by rw [pair]; kernel_rfl

theorem spelling : CoreLink.ofLetters demand.name = "f" := by kernel_rfl

theorem free : CoreLink.ofLetters demand.name ∉ SystemLink.Resolved.assignedNames := by
  rw [spelling]
  decide +kernel

/-- A caller relocation and its provider use different rows and files. -/
theorem swapped : ¬ Strong chosen.files "f" 0 1 ∧ ¬ Strong chosen.files "f" 0 pc.symbol ∧
    ¬ Strong chosen.files "_start" 1 1 := by
  exact ⟨fun h => (by cases (unique h strongTarget).1),
    fun h => (by cases (unique h strongTarget).1),fun h => (by cases (unique h strongStart).1)⟩

#print axioms same
#print axioms strongStart
#print axioms strongTarget
#print axioms clean
#print axioms free
#print axioms swapped
end LinkReference.Equivalence.DriverProviderPair
