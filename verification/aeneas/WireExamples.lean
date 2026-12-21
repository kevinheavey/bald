import WireCases

open Aeneas Aeneas.Std Result wire wire.bald_wasm_memory_policy

#guard wordBytes 0#u64 == some [90,0]
#guard wordBytes 127#u64 == some [90,127]
#guard wordBytes 16383#u64 == some [90,255,127]
#guard wordBytes 18446744073709551615#u64 == some [90,255,255,255,255,255,255,255,255,255,1]
#guard memoryBytes 18446744073709551615#u64 (.Shared 18446744073709551615#u64) .Byte true ==
  some [90,15,255,255,255,255,255,255,255,255,255,1,255,255,255,255,255,255,255,255,255,1,0]
#guard commandBytes (some 128#u32) 3#u32 127#u32 none ==
  some [0,16,128,1,32,0,32,1,32,2,16,127,11]
#guard commandBytes none 1#u32 0#u32 (some 255#u32) == some [0,32,0,16,0,16,255,1,11]
#guard commandBytes (some 0#u32) 2#u32 128#u32 (some 0#u32) ==
  some [0,16,0,32,0,32,1,16,128,1,16,0,11]
