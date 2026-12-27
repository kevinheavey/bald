import DriverProductionExtentPlaced

/-! Execute the translated layout and planner, then vary each file operation
independently. These controls are not hypotheses of the general theorems. -/
open Aeneas Aeneas.Std
namespace DriverProductionExtent.Controls

def part (letter : Std.U8) (flags size align offset : Std.U64) (kind : Std.U32) : FilePlaces.Section :=
  { «name» := .from [46#u8,letter] (by scalar_tac), flags, sh_type := kind, script_command := none,
    align, size, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset, rank := 0#u16, mbind_node := 0#u16,
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def parts : Slice FilePlaces.Section := .from
  [part 116#u8 6#u64 3#u64 8#u64 4096#u64 1#u32,
   part 100#u8 0#u64 5#u64 16#u64 0#u64 1#u32,
   part 98#u8 0#u64 8192#u64 4096#u64 0#u64 8#u32] (by scalar_tac)

def input (strip : Bool) : Request :=
  { tail := { arch := .X86_64, lld := false, dynamic_tables := none, plt_relocations := none,
              outsecs := Slice.new _, order := .from [0#u32,1#u32,2#u32] (by scalar_tac),
              emit_relocs := Slice.new _, link_order_targets := Slice.new _,
              verneed_count := 0#usize, verdef_count := 0#usize },
    dataEnd := 0#u64, strip, locals := 1, globals := 1, localGlobals := 0,
    localNames := [3], globalNames := [4] }

def sample (strip : Bool) (loaded : Std.U64) : Option (List Nat) := do
  let r := input strip
  match (bald_layout_unloaded.place parts r.tail.order loaded).match with
  | .ok (.Ok (),ys,off) =>
    match (run (request r ys off)).match with
    | .ok z => some [off.val,z.tables.symtab_off.val,z.plan.shstrtab_off.val,z.plan.shoff.val,z.count.val,z.size.val]
    | _ => none
  | _ => none

-- Debug bytes require padding twice. NOBITS adds no file bytes.
#guard sample false 4099#u64 == some [4117,4120,4200,4240,7,4688]
#guard sample true 4099#u64 == some [4117,4120,4120,4144,5,4464]
#guard (sample false 18446744073709551615#u64).isNone

def big : File :=
  { current := 12, prepared := some 12, early := [0,11], touches := [1,7], embedded := false,
    losesWrites := false, cloneOK := true, finishOK := true, joinOK := true, setLenOK := true,
    remapped := false, mmapLength := none }

-- A content edit wins over the copy. A concurrent shrink retains the last
-- byte of the tail. An oversized mapping need not be remapped.
#guard (big.complete 4 8 [(2,1),(7,5)] [(2,9)]).map ByteArray.data == some #[0,0,9,0,0,0,0,5]
#guard ({big with joinOK := false}.complete 4 8 [] []).isNone
#guard ({big with cloneOK := false}.initial 4 8).isNone
#guard ({big with cloneOK := false, losesWrites := true}.initial 4 8).isSome
#guard ({big with finishOK := false}.complete 4 8 [] []).isNone
#guard ({big with setLenOK := false}.initial 4 8).isNone
#guard ({big with touches := [8]}.initial 4 8).isNone
#guard (big.initial 9 8).isNone

def small := { big with current := 3, early := [2], prepared := some 3 }
#guard (small.initial 4 8).isNone
#guard ({small with remapped := true}.initial 4 8).isSome
#guard ({small with mmapLength := some 7}.initial 4 8).isNone
#guard ({small with mmapLength := some 8}.initial 4 8).map ByteArray.data == some (Array.replicate 8 (0 : UInt8))
#guard ({small with current := 0, early := [], prepared := none, mmapLength := some 8}.initial 4 8).isSome

end DriverProductionExtent.Controls
