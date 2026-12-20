import ValidatorFaults

/-! Concrete boundary cases for relocation fields and ELF lookup. -/
open Aeneas Aeneas.Std Result operands

-- Endpoints that used to have separate bounded coverage goals.
#guard Validation.address 4#u32 2147483644#u64 (-4)#i64 (core.num.U32.to_le_bytes 2147483648#u32) == some 0
#guard Validation.address 10#u32 0#u64 0#i64 (core.num.U32.to_le_bytes 4294967295#u32) == some 4294967295
#guard Validation.address 11#u32 0#u64 0#i64 (core.num.U32.to_le_bytes 2147483648#u32) == some 18446744071562067968
#guard Validation.address 23#u32 0#u64 0#i64 (core.num.U32.to_le_bytes 2147483648#u32) == some 18446744071562067968
#guard Validation.address 21#u32 0#u64 (-9223372036854775808)#i64 (core.num.U32.to_le_bytes 0#u32) == some 9223372036854775808
#guard Validation.address 1#u32 0#u64 1#i64 (core.num.U64.to_le_bytes 0#u64) == some 18446744073709551615
#guard Validation.address 18#u32 0#u64 9223372036854775807#i64 (core.num.U64.to_le_bytes 0#u64) == some 9223372036854775809
#guard Validation.address 2#u32 0#u64 0#i64 (core.num.U32.to_le_bytes 2147483648#u32) == some 18446744071562067968
#guard Validation.address 24#u32 18446744073709551615#u64 0#i64 (core.num.U64.to_le_bytes 1#u64) == some 0
#guard Validation.found (fields.spans 4#usize 4#u64 8#usize 12#usize) == some true

#guard Validation.sysv 1#u32 2#u32 0#u32 == some true
#guard Validation.sysv 2#u32 0#u32 1#u32 == some true
#guard Validation.sysv 1#u32 2#u32 1#u32 == some false
#guard Validation.sysv 4294967295#u32 2#u32 0#u32 == some false
#guard Validation.gnu 16777536#u64 1#u32 177670#u32 177673#u32 == some true
#guard Validation.gnu 18446744073709551615#u64 1#u32 177670#u32 177673#u32 == some true
#guard Validation.gnu 0#u64 1#u32 177670#u32 177673#u32 == some false
#guard Validation.gnu 16777536#u64 2#u32 177670#u32 177673#u32 == some false
#guard Validation.gnu 16777536#u64 1#u32 177671#u32 177673#u32 == some false
#guard Validation.gnu 16777536#u64 1#u32 177670#u32 177672#u32 == some false
