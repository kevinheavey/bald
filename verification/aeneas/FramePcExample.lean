import FramePc

/-! The description that a compiler writes for one function of 16 bytes. The relocation is already applied: the code is at 0x1000 and the record at 0x2018. -/
open Aeneas Aeneas.Std Result bald_eh_frame_pc_begin
namespace FramePcExample
open FramePc

def record : Slice Std.U8 := .from [20#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0xe0#u8,0xef#u8,0xff#u8,0xff#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)
def fields : Slice Std.U8 := .from (record.val.drop 8) (by simp [record]; scalar_tac)

theorem covers_example : ∃ v, range_extent record 0#usize 0x1b#u8 false false = ok (some v) ∧ v.val = 16 :=
  covers record 0#usize 0x1b#u8 16 4 (by decide +kernel) rfl (by decide)

theorem decodes_example : ∃ v, decode_pc_begin_in fields 0x1b#u8 0x2020#u64 8#usize false = ok (.Ok (v,false)) ∧ v.val = 0x1000 :=
  decodes fields 0x1b#u8 0x2020#u64 0x1000 16 4 (by decide +kernel) (by decide +kernel) rfl (by decide)

#print axioms covers_example
#print axioms decodes_example
end FramePcExample
