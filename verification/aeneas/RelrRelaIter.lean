/-! Iterator states for serializing RELA records. Each flat_map invocation
keeps the outer iterator, the callback and the current array iterator. -/
structure core.array.iter.IntoIter (T : Type) (N : Std.Usize) where
  rest : List T

structure core.iter.adapters.flatten.FlatMap
    (I U F T J : Type) where
  outer : I
  callback : F
  inner : Option J
