import ReaderJoin79
import ObjectWitness

/-! The assumptions of `ReaderJoin79` hold together, in the world of `ObjectModel`. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.ReaderJoin79.Model

abbrev World := Sample.World

theorem layouts : Layouts World := Sample.layouts
theorem flags : ReaderFlags.FlagCast World := ReaderFlags.Layouts.flags layouts
theorem quiet : Quiet World := Sample.quiet

theorem contracts (wide : System.Platform.numBits = 64) (par origin) :
    DriverReadJoin.Contracts (reader (σ := World) par Sample.storage origin) :=
  ⟨wide,rfl,layouts,Sample.relas,Sample.ids,Sample.blames wide⟩

#print axioms flags
#print axioms contracts
end LinkReference.Equivalence.ReaderJoin79.Model
