module
public import Aeneas
@[expose] public section

/-! The patch builder looks up the cached job and deletion list by
section. Lookup time and iteration order are
outside this proof. -/
structure std.collections.hash.map.HashMap (K V S A : Type) where
  get : K → Option V
