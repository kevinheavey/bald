module
public import Aeneas
@[expose] public section

/-! A read sees the word from the beginning of the phase. A store
passes its argument to an arbitrary observer. This exposes the word
written through a shared Rust reference, even though the return type
of the method itself is unit. -/
open Aeneas Aeneas.Std
namespace OccData

structure core.sync.atomic.private.Align8 (T : Type) where token : Nat

structure core.sync.atomic.Atomic (T : Type) (Storage : Type) where
  value : T
  observe : T → Result Unit

end OccData
