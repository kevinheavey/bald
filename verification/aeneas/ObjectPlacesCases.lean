import ElfReplacePlan

/-! One name is in a section of 8 bytes, aligned to 4. `keep` notes all of its bytes. -/
open Aeneas Aeneas.Std Result bald_elf_replace_plan
namespace ObjectPlacesCases

/-- Every foreign type is a range here: a `Taken` is the last range that it got. -/
abbrev Range := Std.U64 × Std.U64
instance : Foreign Range := by constructor <;> exact Range
instance : Calls Range where
  function0 _ _ := fail .undef
  function1 _ _ _ := fail .undef
  function2 _ := fail .undef
  function3 _ := fail .undef
  function4 _ _ _ := fail .undef
  function5 _ _ := fail .undef
  function6 _ _ := fail .undef
  function7 _ := fail .undef
  function8 _ _ _ _ := fail .undef
  function9 _ _ _ _ := ok true
  function10 _ _ := fail .undef
  function11 _ _ := fail .undef
  function12 _ _ := fail .undef
  function13 _ _ _ _ _ _ := ok (some 100#u64)
  function14 _ _ _ _ _ := fail .undef
  function15 _ _ _ _ := fail .undef
  function16 _ _ _ := fail .undef
  function17 _ r := ok r
  function18 _ _ _ _ _ := fail .undef
  function19 _ := fail .undef
  function20 _ _ := fail .undef
  function21 _ := fail .undef
  function22 _ _ _ _ := fail .undef
  function23 _ _ := fail .undef

private instance {t} : Inhabited (UScalar t) := ⟨⟨0⟩⟩
private instance {α : Type} : Inhabited (Slice α) := ⟨.from [] (by simp)⟩
private instance {α : Type} : Inhabited (alloc.vec.Vec α) := ⟨.from [] (by simp)⟩

/-- A site with nothing in it. -/
private def empty : Site (σ := Range) := by
  repeat' first | exact none | exact default | exact ⟨[]⟩ | exact ⟨Unit,⟨⟨⟨fun _ _ => ok none⟩,fun _ _ => ok (none,())⟩,fun _ _ => ok none⟩,()⟩ | constructor

def KeptWhole : Option Nat :=
  let c : bald_elf_replace_elf.Section := ⟨0#u32,1#u32,0#u64,0#u64,0#u64,8#u64,0#u32,0#u32,4#u64,0#u64⟩
  let any : core.ops.function.Fn Unit (Std.U64 × Std.U64) Bool := ⟨⟨⟨fun _ _ => ok true⟩,fun _ _ => ok (true,())⟩,fun _ _ => ok true⟩
  let site := { empty with pinned_in := .from [.from [] (by simp)] (by simp; scalar_tac) }
  let done_ : Placed := ⟨default,.from [none] (by simp; scalar_tac),default,default,default,⟨[]⟩⟩
  match (keep any (0#usize,false) c site done_ (0#u64,0#u64) ()).match with
  | .ok (_,_,r) => some r.2.val
  | _ => none

end ObjectPlacesCases
