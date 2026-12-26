import DriverWritersHeaders

/-! A small file layout, not an executable. All four rooms have the same
virtual address. The two independent failures below move a room, then a
store, onto someone else's file bytes. -/
namespace DriverWriters.Examples
open LinkRoutes SystemLink.Stages

def room (name : String) : LayoutRoom := {name, size := 8, align := 8}
def place (offset : Nat) : Place := ⟨0x401000,offset,8⟩
def plan (frames : Nat) : Plan where
  rooms := #[room ".text",room ".got",room ".eh_frame",room ".note.gnu.build-id"]
  image := ⟨#[place 64,place 72,place frames,place 88],[],96,0⟩
  writer r _ := match r.name with
    | ".got" => .dynamic
    | ".eh_frame" => .frames
    | ".note.gnu.build-id" => .notes
    | _ => .inputs
  base := 104
  size := 112

theorem checked : (plan 80).Checked where
  files := by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨LayoutImage.pairs_apart (by decide),LayoutImage.pairs_apart (by decide)⟩
  sorted := by decide
  fits := by
    intro r q m _
    change (r,q) ∈ [(room ".text",place 64),(room ".got",place 72),(room ".eh_frame",place 80),
      (room ".note.gnu.build-id",place 88)] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

theorem virtualOverlap : (plan 80).image.separate (plan 80).rooms = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have pairs := LayoutImage.apart_pairs (Bool.and_eq_true_iff.mp h).1
  exact absurd pairs (by decide)
theorem fileOverlap : (plan 79).image.files (plan 79).rooms = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have pairs := LayoutImage.apart_pairs (Bool.and_eq_true_iff.mp h).2
  exact absurd pairs (by decide)

def content : Content := ⟨[(64,0),(64,0x90),(96,7)],[(88,4)]⟩
def jobs := groups content [(72,1)] [(80,2)] [(104,3)] [(0,0x7f)]

theorem exampleFacts : (plan 80).Facts jobs where
  checked := checked
  fits := by
    intro g x m
    cases g <;> simp [jobs,groups,content] at m <;> first
      | subst x; decide
      | rcases m with rfl | rfl | rfl <;> decide
  contents := by
    apply preserves_of_mem
    intro x m
    simp [jobs,groups,content] at m
    have t : (plan 80).Room .inputs 64 :=
      ⟨room ".text",place 64,by exact List.mem_cons_self,rfl,rfl,by decide,by decide⟩
    rcases m with rfl | rfl | rfl
    · exact .inl t
    · exact .inl t
    · exact .inr (by decide)
  dynamic := by
    apply preserves_of_mem
    intro x m
    simp [jobs,groups] at m
    subst x
    exact ⟨room ".got",place 72,by exact .tail _ List.mem_cons_self,rfl,rfl,by decide,by decide⟩
  unwind := by
    apply preserves_of_mem
    intro x m
    simp [jobs,groups] at m
    subst x
    exact ⟨room ".eh_frame",place 80,by exact .tail _ (.tail _ List.mem_cons_self),rfl,rfl,by decide,by decide⟩
  leaves := by
    apply preserves_of_mem
    intro x m
    simp [jobs,groups,content] at m
    rcases m with rfl | rfl | rfl
    · exact .inr (.inl ⟨room ".note.gnu.build-id",place 88,by exact .tail _ (.tail _ (.tail _ List.mem_cons_self)),rfl,rfl,by decide,by decide⟩)
    · exact .inr (.inr (by decide))
    · exact .inl (by decide)
  notes := by intro x m; simp [jobs,groups,content] at m; subst x; decide
  symbols := by intro x m; simp [jobs,groups] at m; subst x; decide
  elf := by intro x m; simp [jobs,groups] at m; subst x; decide

theorem nonempty : Apart [content.inputs,[(72,1)],[(80,2)],content.notes,[(104,3)],[(0,0x7f)]] :=
  exampleFacts.apart

/-- Even writing the same value is a collision. -/
theorem collision : ¬Apart [content.inputs,[(64,0)],[(80,2)],content.notes,[(104,3)],[(0,0x7f)]] := by
  intro h
  exact (List.pairwise_cons.mp h).1 _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self rfl

#print axioms nonempty
#print axioms collision
#print axioms fileOverlap
end DriverWriters.Examples
