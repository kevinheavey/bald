import X86Retpoline

/-! Entries at 0x1040 for a PLT at 0x1000 and a slot at 0x3000. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline
namespace RetpolineEntryCases

def entry (now : Bool) : Option (List Nat) :=
  match (write_x86_64_entry (Array.repeat 33#usize 0#u8).to_slice
      (Array.make 3#usize [4096#u64,4160#u64,12288#u64]) 5#u64 now).match with
  | .ok r => some (r.val.map UScalar.val)
  | _ => none

def RetpolineSlot := (entry true).map (List.take 7)
def RetpolineJump := (entry true).map fun l => (l.drop 7).take 9
def RetpolineCall := (entry false).map fun l => (l.drop 7).take 10
def RetpolineLazy := match (x86_64_lazy_slot 4160#u64 false).match with
  | .ok r => some r.val
  | _ => none

end RetpolineEntryCases
