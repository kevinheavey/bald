import DriverPcWritablePair

/-! Sensitivity controls on the implementation calls, after ordering. -/
open Aeneas Aeneas.Std Result
namespace DriverPcWritable.Controls
open LoadStage DriverAddressPass DriverAddressPass.Route
open LayoutExample (value)

def forward : Slice LoadBody.Id := .from [0#u32,1#u32,2#u32] (by scalar_tac)
def swapped : Slice LoadBody.Id := .from [1#u32,0#u32,2#u32] (by scalar_tac)

def observe (ids : Slice LoadBody.Id) (data : Step.Section) :
    Option (List Nat × Nat × Option (List (Nat × Nat) × List (Nat × Nat × Nat))) := do
  let xs : Slice Step.Section := .from [ranked false code,ranked false data,ranked false tail] (by scalar_tac)
  let i := site ids
  let (gs,_) ← value (bald_layout_segments.build_load_segments () (over grouped xs) ids
    (.Normal,.X86_64,false) i.rosegment i.page i.section_start (false,false,false) (false,none,true,i.base))
  let n ← value (bald_layout_segments.mapped_load_count gs.slice (over grouped xs) ids (!i.headers_apart))
  let size : Std.U64 := ⟨BitVec.ofNat 64 (64 + 56 * (n.val + 1 + i.headers_apart.toNat))⟩
  let (r,ys,_,_) ← value (bald_layout_assign_addresses.ordinary.route (σ := Unit) {i with headers_size := size} false
    (over wrap (over DefaultCalls.given xs)) (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back gs)) Route.nil)
  let loads := gs.val.map (·.flags.val)
  match r with
  | some (.Ok a) => some (loads,n.val,some (ys.val.map (fun s => (s.addr.val,s.offset.val)),
      a.segments.val.map fun g => (g.flags.val,g.vaddr.val,g.filesz.val)))
  | none => some (loads,n.val,none)
  | _ => none

#guard observe forward datum == some ([5,6],2,some ([(0x401000,4096),(0x402000,8192),(0x402002,8194)],
  [(4,0x400000,288),(5,0x401000,9),(6,0x402000,2)]))
#guard observe swapped datum == some ([6,5,6],2,none)
#guard (observe forward {datum with flags := 6#u64}).any fun (gs,n,_) => gs == [5,6] && n == 1
#guard (observe forward {datum with flags := 2#u64}).any fun (gs,n,_) => gs == [5,4,6] && n == 2
#guard (observe forward {datum with align := 8192#u64}).any fun (_,_,r) => r.isNone
end DriverPcWritable.Controls
