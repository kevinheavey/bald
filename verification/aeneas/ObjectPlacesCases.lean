import ElfReplacePlan

/-! One name is in a section of 8 bytes, aligned to 4. `keep` notes all of its bytes. -/
open Aeneas Aeneas.Std Result bald_elf_replace_plan
namespace ObjectPlacesCases

/-- Every foreign type is a range here: a `Taken` is the last range that it got. -/
abbrev Range := Std.U64 × Std.U64
instance : Foreign Range := by constructor <;> first | exact Range | exact fun _ => Range | exact fun _ _ => Range
/-- Questions are answered with yes, `stays` gives the address 100, and `push` keeps the new range. The thread-local block has 5 bytes,
aligned to 8, and a segment is empty from the number of bytes that it is asked for. -/
instance : Calls Range := by
  constructor <;> intros <;>
    first | exact ok true | exact ok (some 100#u64) | (rename_i r; exact ok r) |
      (rename_i _ data size _; exact ok (.Ok size,⟨size,size⟩,data)) | exact ok (.from [] (by simp),⟨0#u64,5#u64,8#u64,8#u64,1#u64,8#u64,8#u64⟩) |
      (rename_i block start _; exact ok { block with start }) | exact fail .undef

private instance {t} : Inhabited (UScalar t) := ⟨⟨0⟩⟩
private instance {α : Type} : Inhabited (Slice α) := ⟨.from [] (by simp)⟩
private instance {α : Type} : Inhabited (alloc.vec.Vec α) := ⟨.from [] (by simp)⟩

/-- A site with nothing in it. -/
private def empty : Site (σ := Range) := by
  repeat' first | exact none | exact default | exact ⟨[]⟩ | exact ⟨Unit,⟨⟨⟨fun _ _ => ok none⟩,fun _ _ => ok (none,())⟩,fun _ _ => ok none⟩,()⟩ | constructor!

def KeptWhole : Option Nat :=
  let c : bald_elf_replace_elf.Section := ⟨0#u32,1#u32,0#u64,0#u64,0#u64,8#u64,0#u32,0#u32,4#u64,0#u64⟩
  let any : core.ops.function.Fn Unit (Std.U64 × Std.U64) Bool := ⟨⟨⟨fun _ _ => ok true⟩,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩
  let site := { empty with pinned_in := .from [.from [] (by simp)] (by simp; scalar_tac) }
  let done_ : Placed := ⟨default,.from [none] (by simp; scalar_tac),default,default,⟨[]⟩⟩
  match (keep any (0#usize,false) c site done_ (0#u64,0#u64) ()).match with
  | .ok (_,_,r) => some r.2.val
  | _ => none

/-- Where the next constant goes. -/
def NewConstant : Option Nat :=
  let areas : Areas := ⟨⟨1#u64,10#u64⟩,⟨2#u64,20#u64⟩,⟨3#u64,30#u64⟩,⟨0#u64,0#u64⟩,0#u64⟩
  match (Areas.of areas false false (.from [] (by simp))).match with
  | .ok (area,_) => some area.next.val
  | _ => none

private def nothing : Plan (σ := Range) := by
  repeat' first | exact none | exact default | exact ⟨[]⟩ | constructor!

/-- How many bytes the thread-local block claims. -/
def BlockSize : Option Nat :=
  let areas : Areas := ⟨⟨0#u64,0#u64⟩,⟨0#u64,0#u64⟩,⟨0#u64,0#u64⟩,⟨0#u64,100#u64⟩,0#u64⟩
  let row := ((0#u64,1#usize),0#usize,(false,5#u64,8#u64))
  match (template_loop0 ⟨⟨.from [] (by simp),0⟩,0#usize⟩ (.from [] (by simp)) (.from [] (by simp)) areas nothing false
    (.from [row] (by simp; scalar_tac))).match with
  | .ok (.Ok (),areas,_) => some areas.relro.end.val
  | _ => none

end ObjectPlacesCases
