import OperandCases

open Aeneas Aeneas.Std Wasm.OperandCases

#guard resolve [(.InitialHeap, toStr "-9223372036854775808"),
  (.InitialMemory, toStr "00002"), (.PageSize, toStr "1"),
  (.MaxMemory, toStr "9223372036854775807")] ==
    some (.pass true 9223372036854775808 (some 2) (some 9223372036854775807) false)
#guard resolve [(.InitialHeap, toStr "-9223372036854775809")] ==
  some (.bad [.number .InitialHeap [45,57,50,50,51,51,55,50,48,51,54,56,53,52,55,55,53,56,48,57]])
#guard resolve [(.InitialHeap, toStr "9223372036854775808")] ==
  some (.bad [.number .InitialHeap [57,50,50,51,51,55,50,48,51,54,56,53,52,55,55,53,56,48,56]])
#guard resolve [(.InitialHeap, toStr "001"), (.InitialHeap, toStr "")] ==
  some (.bad [.number .InitialHeap []])
#guard resolve [(.InitialMemory, toStr "0"), (.MaxMemory, toStr "0"),
  (.PageSize, toStr "65536")] == some (.pass false 0 none none false)
#guard resolve [(.PageSize, toStr "0")] == some (.bad [.page])
#guard resolve [(.PageSize, toStr "+1"), (.MaxMemory, toStr "2"),
    (.InitialMemory, toStr "x"), (.InitialHeap, toStr "a")] true ==
  some (.bad [.number .InitialHeap [97], .number .InitialMemory [120],
    .number .PageSize [43,49], .page, .conflict])
#guard resolve [(.InitialMemory, toStr "１"), (.MaxMemory, toStr "-")] true ==
  some (.bad [.number .InitialMemory [239,188,145], .number .MaxMemory [45]])
