import DriverRoutePagesPass
import DriverAddressPassControls

open Aeneas Aeneas.Std Result
namespace DriverRoutePages.Controls
open LoadStage DriverAddressPass DriverAddressPass.Route
open LayoutExample (text data tdata value)
open DriverAddressPass.Sample (site order)

def rodata : Step.Section := {data with flags := 2#u64}
def sections : Slice Step.Section := .from [text,rodata] (by scalar_tac)

theorem exampleBatch : Batch sections order [text,rodata] := by
  have e : sections.val = [text,rodata] := Slice.from_val _ _
  have f : order.val = [0#u32,1#u32] := Slice.from_val _ _
  refine ⟨⟨by rw [f,e]; rfl,by rw [f]; decide⟩,?_,by simp,?_,?_,by rw [e]; decide⟩
  · intro k t h
    rw [e] at h
    have lt : k < 2 := (List.getElem?_eq_some_iff.mp h).1
    rw [f]
    interval_cases k <;> decide
  · rw [e]
    intro t m
    simp at m
    rcases m with rfl|rfl <;> constructor <;> decide
  · rw [e]
    intro t m
    simp at m
    rcases m with rfl|rfl <;> decide

theorem rejected : ¬Direct data ∧ ¬Direct tdata ∧ ¬Direct {text with size := 0#u64} := by
  exact ⟨fun h => absurd h.flags (by decide),fun h => absurd h.flags (by decide),
    fun h => absurd h.bytes (by decide)⟩

/-- Observe the translated builder, payload scan and ordinary route.
Compare permission runs, the number planned, and page starts after pruning. -/
def observe (ids : Slice LoadBody.Id) (third : Step.Section) (apart ro : Bool) :
    Option (List Nat × Nat × List (Nat × Nat)) := do
  let xs : Slice Step.Section := .from [text,rodata,third] (by scalar_tac)
  let (gs,_) ← value (bald_layout_segments.build_load_segments () (over grouped xs) ids
    (.Normal,.X86_64,false) ro site.page site.section_start (false,false,false) (false,none,true,site.base))
  let n ← value (bald_layout_segments.mapped_load_count gs.slice (over grouped xs) ids (!apart))
  let size : Std.U64 := ⟨BitVec.ofNat 64 (64 + 56 * (n.val + 1 + apart.toNat))⟩
  let i := {site with order := ids, headers_apart := apart, rosegment := ro, headers_size := size}
  let (r,_,_,_) ← value (bald_layout_assign_addresses.ordinary.route (σ := Unit) i false
    (over wrap (over DefaultCalls.given xs)) (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back gs)) Route.nil)
  match r with
  | some (.Ok a) => some (gs.val.map (·.flags.val),n.val,
      a.segments.val.map fun g => (g.flags.val,g.vaddr.val - site.base.val))
  | _ => none

def alternating : Slice LoadBody.Id := .from [0#u32,1#u32,2#u32] (by scalar_tac)
def adjacent : Slice LoadBody.Id := .from [1#u32,0#u32,2#u32] (by scalar_tac)

#guard runs [text,rodata,text] == 3
#guard runs [rodata,text,text] == 2
#guard observe alternating text true true == some ([5,4,5],3,[(4,0),(5,4096),(4,8192),(5,12288)])
#guard observe adjacent text true true == some ([4,5],2,[(4,0),(4,4096),(5,8192)])
#guard observe adjacent text false true == some ([4,5],2,[(4,0),(5,4096)])
#guard observe alternating text true false == some ([5],1,[(4,0),(5,4096)])
#guard observe alternating {text with size := 0#u64} true true == some ([5,4,5],2,[(4,0),(5,4096),(4,8192)])

#print axioms exampleBatch
#print axioms rejected
end DriverRoutePages.Controls
