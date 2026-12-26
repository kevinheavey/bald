import ElfReplacePlaced

/-! The byte 7 goes to address 101, which a room of 4 bytes holds. It starts at 100 in memory and at 10 in the file. The image has
every address at 50. -/
open Aeneas Aeneas.Std Result bald_elf_replace_placed
namespace PutBytesCases

/-- What the file gets, and where. -/
def written : Option (List (Nat × List Nat)) :=
  let offset_of : core.ops.function.Fn Unit Std.U64 (core.result.Result Std.U64 String) :=
    ⟨⟨⟨fun _ _ => ok (.Ok 50#u64)⟩,fun _ _ => ok (.Ok 50#u64,())⟩,fun _ _ => ok (.Ok 50#u64)⟩
  match (do
    let room ← Room.new 100#u64 10#u64 4#usize 0#u8
    let (r,rooms,writes) ← put offset_of (.from [room] (by simp; scalar_tac)) () ⟨.new _,.new _⟩ 101#u64 (.from [7#u8] (by simp; scalar_tac))
    let writes ← finish (.from rooms.val rooms.property) writes
    ok (r,writes)).match with
  | .ok (.Ok _,writes) => some (writes.bytes.val.map fun w => (w.1.val,w.2.val.map (·.val)))
  | _ => none

def PutRoom := written
def RoomOffset := written

end PutBytesCases
