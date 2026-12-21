import KindCases

open Aeneas Aeneas.Std Wasm.OutCases

#guard (reports 1#usize).map (·.val.length) == some 2
#guard (reports 3#usize).map (·.val.length) == some 3
#guard (reports core.num.Usize.MAX).map (·.val.length) == some 3
