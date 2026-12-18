module
public import Aeneas
@[expose] public section

-- The version encoder never inspects the permanent-index set. Quantify
-- over all lists of entries without assuming an ordering or a hash.
structure std.collections.hash.set.HashSet (T : Type _) (_S : Type _) (_A : Type _) where
  entries : List T
