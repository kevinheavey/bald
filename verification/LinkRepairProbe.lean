import LinkRepairMir

open LinkLayout Relr.Store LinkRepair.Mir

def main : IO Unit := do
  for k in [Kind.abs64, .pc32, .plt32, .abs32, .signed32, .pc64] do
    for len in [6,7,10,11,12] do
      let inputs : List (Nat × Nat × Nat × Int) :=
        [(0,3,0x123456,-4), (2^64-1,3,0,-1),
         (0,0,2^31,0), (0,0,2^31,-1), (2^31,0,0,-1), (2^31,0,0,0),
         (0,3,2^32,0), (0,3,2^32,-1), (1,3,0x8877665544332211,2^63-1),
         (0,3,2^64-1,-(2^63)), (0,2^64-1,0,0)]
      for (base,offset,target,addend) in inputs do
        let result := run k 0 len base offset target addend
        let initial : File := fun _ => 0xa5
        let actual := read (queue initial result.toList) 0 12
        IO.println s!"{result.isSome} {actual}"
