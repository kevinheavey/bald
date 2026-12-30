import WasmActive

/-! Which object belongs to which archive member (`bald_wasm_resolution::reorder::admit`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution ParseRun
namespace WasmAdmitted
open WasmActive (Holds updated)
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ] {T : Type}

/-- The first `eager` objects are those of the command, and each other one is that of one archive member. `load m o` says that `o` is what
member `m` has in its file. All are active until the replay. -/
structure Admitted (load : Nat → T → Prop) (eager : Nat) (objects : List T) (active : List Bool) (members : List (Option Std.Usize)) : Prop where
  eager_ : eager ≤ objects.length
  size : active.length = objects.length
  all : ∀ f < objects.length, active[f]? = some true
  member : ∀ m f, Holds members f m → eager ≤ f ∧ ∃ o, objects[f]? = some o ∧ load m o
  single : ∀ m m' f, Holds members f m → Holds members f m' → m = m'
  covers : ∀ f, eager ≤ f → f < objects.length → ∃ m, Holds members f m

/-- At first there are only the objects of the command. -/
theorem start {load : Nat → T → Prop} {objects : List T} {active members} (size : active.length = objects.length)
    (all : ∀ f < objects.length, active[f]? = some true) (none_ : ∀ m ∈ members, m = none) : Admitted load objects.length objects active members := by
  have no : ∀ f m, ¬Holds members f m := by
    rintro f m ⟨s,h,_⟩
    cases none_ _ (List.mem_of_getElem? h)
  exact ⟨Nat.le_refl _,size,all,fun m f h => absurd h (no f m),fun m _ f h => absurd h (no f m),fun f a b => by omega⟩

theorem pushed {α : Type} {v v' : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases same h; simp
  · exact absurd h (by simp)

/-- **A member that has no object yet gets the next one.** -/
theorem admit_exact {load : Nat → T → Prop} {eager : Nat} {objects objects' : alloc.vec.Vec T} {active active' : alloc.vec.Vec Bool}
    {members members' : Slice (Option Std.Usize)} {member : Std.Usize} {object : T}
    (run : reorder.admit (objects,active,members) member object = ok (objects',active',members'))
    (before : Admitted load eager objects.val active.val members.val) (free : members.val[member.val]? = some none) (loaded : load member.val object) :
    Admitted load eager objects'.val active'.val members'.val ∧ objects'.val = objects.val ++ [object] ∧ active'.val = active.val ++ [true] ∧
      ∀ f m, Holds members'.val f m ↔ if m = member.val then f = objects.val.length else Holds members.val f m := by
  unfold reorder.admit at run
  obtain ⟨m1,mark,run⟩ := bind_ok.mp run
  obtain ⟨o1,push1,run⟩ := bind_ok.mp run
  obtain ⟨a1,push2,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl,rfl⟩ := this
  obtain ⟨lt,members_⟩ := updated mark
  have objects_ := pushed push1
  have active_ := pushed push2
  obtain ⟨eager_,size,all,member_,single,covers⟩ := before
  -- Only this member changes.
  have holds : ∀ f m, Holds m1.val f m ↔ if m = member.val then f = objects.val.length else Holds members.val f m := by
    intro f m
    unfold Holds
    rw [members_,List.getElem?_set]
    by_cases e : member.val = m
    · subst e
      simp [lt,eq_comm]
    · simp [e,Ne.symm e]
  have old : ∀ f, ¬Holds members.val f member.val := by
    rintro f ⟨s,h,_⟩
    rw [free] at h; cases h
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,objects_,active_,holds⟩
  · rw [objects_]; simp; omega
  · rw [objects_,active_]; simp [size]
  · intro f h
    rw [objects_,List.length_append,List.length_singleton] at h
    rw [active_]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l | rfl
    · rw [List.getElem?_append_left (by omega)]; exact all f l
    · rw [← size,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
  · intro m f h
    rw [holds] at h
    rw [objects_]
    split at h
    · rename_i e; subst e h
      exact ⟨eager_,object,by simp,loaded⟩
    · obtain ⟨a,o,b,c⟩ := member_ m f h
      exact ⟨a,o,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]; exact b,c⟩
  · intro m m' f h h'
    have within : ∀ m, Holds members.val f m → f < objects.val.length := fun m h => by
      obtain ⟨_,_,b,_⟩ := member_ m f h; exact (List.getElem?_eq_some_iff.mp b).1
    rw [holds] at h h'
    split at h <;> split at h'
    · rename_i a b; exact a.trans b.symm
    · have := within _ h'; omega
    · have := within _ h; omega
    · exact single m m' f h h'
  · intro f a b
    rw [objects_,List.length_append,List.length_singleton] at b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with l | rfl
    · obtain ⟨m,h⟩ := covers f a l
      refine ⟨m,(holds f m).mpr ?_⟩
      rw [ite_eq_right (by rintro rfl; exact old f h)]; exact h
    · exact ⟨member.val,(holds _ _).mpr (by rw [ite_eq_left rfl])⟩
/-- Every member keeps its place. -/
theorem admit_length {objects objects' : alloc.vec.Vec T} {active active' : alloc.vec.Vec Bool} {members members' : Slice (Option Std.Usize)} {member : Std.Usize} {object : T}
    (run : reorder.admit (objects,active,members) member object = ok (objects',active',members')) : members'.val.length = members.val.length := by
  unfold reorder.admit at run
  obtain ⟨m1,mark,run⟩ := bind_ok.mp run
  obtain ⟨o1,push1,run⟩ := bind_ok.mp run
  obtain ⟨a1,push2,run⟩ := bind_ok.mp run
  cases same run
  rw [(updated mark).2,List.length_set]

#print axioms start
#print axioms admit_exact
end WasmAdmitted
