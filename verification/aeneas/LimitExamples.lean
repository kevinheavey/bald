import LimitCases

open Aeneas Aeneas.Std Wasm.LimitCases

#guard five true == some (.bad [.HeapAlignment .Standard,.InitialAlignment .Standard,
  .InitialTooSmall 65537#u64,.MaximumAlignment .Standard,.MaximumTooSmall 65536#u64])
#guard run ⟨.Standard,0#u64,none,.Fixed⟩ 18446744073709551615#u64 true true true ==
  some (.pass 281474976710656#u64 (some 281474976710656#u64) .Standard true true)
#guard run ⟨.Byte,0#u64,none,.Automatic⟩ 18446744073709551615#u64 true false true ==
  some (.pass 18446744073709551615#u64 none .Byte true false)
#guard run ⟨.Standard,0#u64,none,.Bytes block⟩ 18446744073709551615#u64 true false false ==
  some (.bad [.MaximumTooSmall 18446744073709551615#u64])
#guard run ⟨.Byte,0#u64,none,.Fixed⟩ 0#u64 false true true ==
  some (.pass 0#u64 (some 4294967295#u64) .Byte false true)
#guard run ⟨.Standard,4294967299#u64,some ⟨⟨4294967297#u64,by decide⟩⟩,
    .Bytes ⟨⟨4294967298#u64,by decide⟩⟩⟩ 0#u64 false false false ==
  some (.bad [.HeapAlignment .Standard,.HeapTooLarge 4294967296#u64,
    .InitialAlignment .Standard,.InitialTooSmall 4294967299#u64,.InitialTooLarge 4294967296#u64,
    .MaximumAlignment .Standard,.MaximumTooSmall 4295032832#u64,.MaximumTooLarge 4294967296#u64])
