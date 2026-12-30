import ConstructorLists
import ConstructorSort

/-! Three constructors: `.init_array`, `.init_array.5` and one of another output section. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_constructors
namespace ConstructorExample
open ConstructorLists (Id Out mine)

def plain : Id := ⟨0#u32,1#u32⟩
def early : Id := ⟨0#u32,2#u32⟩
def other : Id := ⟨1#u32,1#u32⟩
def sect (i : Id) : Std.U32 := i.section
def file (i : Id) : Std.U32 := i.file

/-- The first file's are in output section 7, the other's in 8. -/
def home (i : Id) : Option Out := some (if file i = 0#u32 then 7#u32 else 8#u32)
/-- 65536 and more stand for no number. -/
def rank (i : Id) (_ : Out) : bald_layout_bin_names.InitPriority := if sect i = 2#u32 then 5#u32 else 4294967295#u32

def homes : core.ops.function.Fn Unit Id (Option Out) := ⟨⟨⟨fun _ i => ok (home i)⟩,fun _ i => ok (home i,())⟩,fun _ i => ok (home i)⟩
def ranks : core.ops.function.Fn Unit (Id × Out) bald_layout_bin_names.InitPriority :=
  ⟨⟨⟨fun _ i => ok (rank i.1 i.2)⟩,fun _ i => ok (rank i.1 i.2,())⟩,fun _ i => ok (rank i.1 i.2)⟩

/-- Both output sections get their own. -/
theorem example_lists : ∃ out, add_inputs homes ranks (.from [alloc.vec.Vec.new _,alloc.vec.Vec.new _] (by simp; scalar_tac)) (.from [7#u32,8#u32] (by simp; scalar_tac))
      (.from [plain,early,other] (by simp; scalar_tac)) () () = ok out ∧
    out.val.map (·.val) = [[(plain,4294967295#u32),(early,5#u32)],[(other,4294967295#u32)]] := by
  obtain ⟨out,run,is⟩ := ConstructorLists.lists_exact (home := home) (rank := rank) (inst0 := homes) (inst1 := ranks) (f0 := ()) (f1 := ())
    (outputs := .from [7#u32,8#u32] (by simp; scalar_tac)) (by simp) (inputs := .from [plain,early,other] (by simp; scalar_tac)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (each := .from [alloc.vec.Vec.new _,alloc.vec.Vec.new _] (by simp; scalar_tac)) rfl
  exact ⟨out,run,is.trans rfl⟩

/-- Compares names by the number of the section. -/
def title (i : Id) : List Nat := [(sect i).val]
def names : core.ops.function.Fn Unit (Id × Id) Ordering :=
  ⟨⟨⟨fun _ p => ok (compare (sect p.1).val (sect p.2).val)⟩,fun _ p => ok (compare (sect p.1).val (sect p.2).val,())⟩,fun _ p => ok (compare (sect p.1).val (sect p.2).val)⟩

/-- **The one with a number comes first.** -/
theorem example_order : ∃ out, sort_gnu_inits names false (.from [(plain,4294967295#u32),(early,5#u32)] (by simp; scalar_tac)) () = ok out ∧
    out.val = [(early,5#u32),(plain,4294967295#u32)] := by
  have compares : ConstructorSort.Compares names () title := fun a b => ⟨_,rfl,by rw [Nat.compare_eq_lt]; simp [title,List.cons_lt_cons_iff],by simp [title]⟩
  obtain ⟨out,run,same,order⟩ := ConstructorSort.sort_exact names () title compares (.from [(plain,4294967295#u32),(early,5#u32)] (by simp; scalar_tac))
    (by simp [ConstructorSort.Numbered,ConstructorSort.number])
  refine ⟨out,run,?_⟩
  have long := same.length_eq
  obtain ⟨x,y,e⟩ := List.length_eq_two.mp long
  rw [e] at same order ⊢
  have first : ConstructorOrder.Below (ConstructorSort.entry title (early,5#u32)) (ConstructorSort.entry title (plain,4294967295#u32)) := .inl (by decide)
  have no := (List.pairwise_cons.mp order).1 y (by simp)
  have mx := same.subset (show x ∈ [x,y] by simp)
  have my := same.subset (show y ∈ [x,y] by simp)
  have once := same.nodup_iff.mpr (show [(plain,4294967295#u32),(early,(5#u32 : bald_layout_bin_names.InitPriority))].Nodup by simp [plain,early])
  simp only [Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at mx my
  rcases mx with rfl | rfl <;> rcases my with rfl | rfl
  · simp at once
  · exact absurd first no
  · rfl
  · simp at once

#print axioms example_lists
#print axioms example_order
end ConstructorExample
