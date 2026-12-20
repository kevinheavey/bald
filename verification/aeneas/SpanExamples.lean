import SpanFaults
open Aeneas Aeneas.Std Result
open AllocationExamples

-- A stronger TLS alignment and an ordinary append which would touch
-- the template if it could still use the pre-reservation end.
#guard observe empty ⟨1#u64,65#u64⟩ 3#u64 32#u64 24#u64 ==
  some (some 32,0,0,1,32,some 8,32,32)
#guard observe empty ⟨1#u64,65#u64⟩ 3#u64 32#u64 25#u64 ==
  some (some 32,0,0,1,32,none,1,32)
#guard observe empty ⟨0#u64,9#u64⟩ 0#u64 8#u64 8#u64 ==
  some (some 8,0,0,0,8,some 0,8,8)
#guard observe empty ⟨0#u64,16#u64⟩ 17#u64 1#u64 0#u64 ==
  some (none,0,0,0,16,some 0,0,16)
#guard observe empty ⟨1#u64,64#u64⟩ 8#u64 9#u64 8#u64 ==
  some (none,0,0,1,64,some 8,16,64)
