import Chase
import MarkerGroup
import GroupThreads
import RunForward

/-! Section 1 is the function of an unwind record, which keeps section 2, and section 2 refers to section 3. The marks are a list. The hypotheses of the theorems about groups
of conditional edges hold for these. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind
open bald_input_types (InputSectionId)
open UnwindPass (Id)
open bald_gc_unwind.chase
open RunForward
namespace GcMarkExamples

instance : DecidableEq InputSectionId := fun a b => decidable_of_iff (a.file = b.file ∧ a.section = b.section)
  ⟨fun h => by cases a; cases b; cases h.1; cases h.2; rfl,fun h => h ▸ ⟨rfl,rfl⟩⟩

def one : Id := ⟨0#u32,1#u32⟩
def two : Id := ⟨0#u32,2#u32⟩
def three : Id := ⟨0#u32,3#u32⟩

def group : ArmedFdeGroup := ⟨.from [⟨one,0#u32,1#u32⟩] (by simp; scalar_tac),.from [two] (by simp; scalar_tac)⟩
theorem records : group.fdes.val = [⟨one,0#u32,1#u32⟩] := by simp [group]
theorem targets : group.lsdas.val = [two] := by simp [group]
theorem fits : UnwindPass.Fits group := by intro f mem; rw [records] at mem; cases List.mem_singleton.mp mem; rw [targets]; decide
theorem kept {f} (mem : f ∈ group.fdes.val) : f.func = one ∧ UnwindPass.of group f = [two] := by
  rw [records] at mem; cases List.mem_singleton.mp mem
  exact ⟨rfl,by rw [UnwindPass.of,targets]; rfl⟩
theorem keeps {a b} : UnwindPass.Keeps group a b ↔ a = one ∧ b = two := by
  constructor
  · rintro ⟨f,mem,rfl,hb⟩
    obtain ⟨func,of_⟩ := kept mem
    rw [of_] at hb
    exact ⟨func,List.mem_singleton.mp hb⟩
  · rintro ⟨rfl,rfl⟩
    have mem : (⟨one,0#u32,1#u32⟩ : Fde) ∈ group.fdes.val := by rw [records]; simp
    exact ⟨_,mem,rfl,by rw [(kept mem).2]; simp⟩
theorem few : group.fdes.val.length < 2^32 := by rw [records]; decide

theorem alone : ConditionalEdges.Armed [group] 1 :=
  MarkerGroup.armed_alone (gs := [group]) (by simpa using fits) (by decide) (by simpa using few)

/-- The last group is one of markers. -/
theorem marked : ConditionalEdges.Armed [group,group] 1 :=
  MarkerGroup.armed_exact (gs := [group]) (g := group) (by simpa using fits) fits (by
    intro g G g' G' f f' low low' hg hg' hf hf' _ _ t ht
    have below := (List.getElem?_eq_some_iff.mp hg).choose
    have below' := (List.getElem?_eq_some_iff.mp hg').choose
    have low : 1 ≤ g := low
    have low' : 1 ≤ g' := low'
    have two_ : ([group] ++ [group]).length = 2 := rfl
    obtain rfl : g = 1 := by omega
    obtain rfl : g' = 1 := by omega
    cases hg; cases hg'
    rw [(kept hf).2]; rwa [(kept hf').2] at ht) (by decide) (by simpa using few) few

/-! ### Marks -/

/-- The marked sections, and those that were expanded. -/
abbrev Held := List Id × List Id
def held (m : Held) : Set Id := {a | a ∈ m.1}
def marks : Marks Held := ⟨fun m a => ok (decide (a ∈ m.1)),fun m _ b => ok (decide (b ∉ m.1),(b :: m.1,m.2)),fun m a w =>
  if a = two then (if three ∈ m.1 then ok ((m.1,m.2 ++ [a]),w) else do let w ← alloc.vec.Vec.push w three; ok ((three :: m.1,m.2 ++ [a]),w)) else ok ((m.1,m.2 ++ [a]),w)⟩
def follows (a b : Id) : Prop := a = two ∧ b = three

theorem marking : ChaseWaiting.Marking marks held follows where
  mark m a b new m' run := by
    cases ok_injective run
    exact ⟨by simp [held],by ext; simp [held]⟩
  expand m a w m' w' run := by
    simp only [marks] at run
    split at run
    · subst a
      split at run
      · rename_i there
        cases ok_injective run
        exact ⟨⟨fun _ h => h,fun _ h => h,fun _ h => .inl h,fun _ h => .inl h⟩,fun n h => h.2 ▸ there⟩
      · rename_i new
        obtain ⟨w1,push,run⟩ := ScanFrames.split run
        cases ok_injective run
        have push := PartialLoop.pushed _ push
        refine ⟨⟨fun _ h => List.mem_cons_of_mem _ h,fun n h => by rw [push]; simp [h],fun n h => ?_,fun n h => ?_⟩,fun n h => h.2 ▸ List.mem_cons_self⟩
        · rw [push] at h
          rcases List.mem_append.mp h with h | h
          · exact .inl h
          · cases List.mem_singleton.mp h
            exact .inr ⟨List.mem_cons_self,new⟩
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr ⟨⟨rfl,rfl⟩,by rw [push]; simp⟩
          · exact .inl h
    · cases ok_injective run
      rename_i other
      exact ⟨⟨fun _ h => h,fun _ h => h,fun _ h => .inl h,fun _ h => .inl h⟩,fun n h => absurd h.1 other⟩
theorem asks : ChaseSteps.Asks marks held := fun m a b run => by rw [← ok_injective run]; simp [held]

/-- The same marks, if expanding a section doesn't list what it marks. -/
def quiet : Marks Held := {marks with expand := fun m a w => ok ((if a = two then three :: m.1 else m.1,m.2 ++ [a]),w)}
theorem fine : UnwindPass.Contract quiet held (·.2) follows where
  live m a := ⟨_,rfl,by simp [held]⟩
  mark m a b := ⟨_,_,rfl,by simp [held],by ext; simp [held],rfl⟩
  expand m a w := by
    refine ⟨_,_,rfl,?_,?_,rfl⟩
    · intro n h; simp only [held,Set.mem_ofPred_eq] at h ⊢; split <;> simp [h]
    · intro n h
      simp only [held,Set.mem_ofPred_eq] at h ⊢
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.single ⟨‹_›,rfl⟩)
        · exact .inl h
      · exact .inl h

/-- A pass over the group marks sections 2 and 3. -/
theorem passed : ∃ found changed m', expand_live_dependents quiet group ([one],[]) = ok ((found,changed),m') ∧ (changed = false → two ∈ held m') := by
  obtain ⟨found,changed,m',run,grown,still⟩ := UnwindPass.one_pass fine group fits ([one],[])
  exact ⟨found,changed,m',run,fun h => by
    rw [(grown.same h).1]
    exact still h one two (keeps.mpr ⟨rfl,rfl⟩) (by simp [held])⟩

/-- What the first section reaches: 2 through the group, and 3 from there. -/
theorem fixed : ({one,two,three} : Set Id) = {n | ∃ a ∈ ({one} : Set Id), UnwindPass.Reach (fun a b => UnwindPass.Keeps group a b ∨ follows a b) a n} := by
  refine UnwindPass.fixpoint group follows {one} {one,two,three} (.single ⟨by simp,?_⟩) ?_ ?_
  · have first : UnwindPass.Reach (fun a b => UnwindPass.Keeps group a b ∨ follows a b) one two := .single (.inl (keeps.mpr ⟨rfl,rfl⟩))
    rintro n (rfl | rfl | rfl)
    · exact ⟨one,rfl,.refl⟩
    · exact ⟨one,rfl,first⟩
    · exact ⟨one,rfl,first.tail (.inr ⟨rfl,rfl⟩)⟩
  · intro a b h _; rw [(keeps.mp h).2]; simp
  · intro a b h _; rw [h.2]; simp

/-! ### Threads -/

/-- Two threads drain the worklist with section 2, whose edge leads to section 3. -/
theorem drains_all : ChaseWaiting.Added (fun a b => b ∈ (if a = two then [three] else [])) ({two} : Set Id) {three,two} :=
  (GroupThreads.drain_went (M := Set Id) id (fun a => if a = two then [three] else []) {two} {three,two} [two] (by simp) (by simp) (by
    have new : three ∉ ({two} : Set Id) := by simp [two,three]
    refine .tail (.tail (.tail (.tail (.tail .refl (.expand _ two 0 0)) (.win _ _ three [] 0 new)) (.finish _ _ _)) (.expand _ three 0 0)) ?_
    have : (if three = two then [three] else []) = [] := rfl
    rw [this]
    exact .finish _ _ _)).1

/-- One thread has the group's record. Its function is live, so it marks section 2. -/
theorem threaded : ChaseSteps.Went (M := Set Id) id (ChaseWaiting.Kept [group]) {one} {two,one} [] [two] := by
  have run : Relation.ReflTransGen (GroupThreads.Step {one}) ⟨{one},0,([group].map fun G => (⟨GroupThreads.recordsOf G,one,[]⟩ : GroupThreads.Thread) : Multiset _)⟩
      ⟨{two,one},([two] : List Id),0⟩ := by
    have list : GroupThreads.recordsOf group = [(one,[two])] := by
      rw [GroupThreads.recordsOf,records]
      simp [(kept (show (⟨one,0#u32,1#u32⟩ : Fde) ∈ group.fdes.val by rw [records]; simp)).2]
    simp only [List.map_cons,List.map_nil,list]
    exact .tail (.tail (.tail .refl (.live _ _ one one [two] [] 0 rfl)) (.win _ _ one two [] [] 0 (by simp [one,two]))) (.finish _ _ _ _)
  exact (GroupThreads.groups_went (M := Set Id) id [group] {one} {two,one} [two] one run).1

/-- Section 1 is marked, so following the group marks section 2. -/
theorem followed : ∃ w' m', follow_group marks group (.new _) ([one],[]) = ok (w',m') ∧ two ∈ held m' := by
  have run : ∃ w' m', follow_group marks group (.new _) ([one],[]) = ok (w',m') := by
    refine ⟨⟨.from [two] (by simp; scalar_tac)⟩,([two,one],[]),?_⟩
    set_option maxRecDepth 100000 in
    forward [group,marks,one,two,three]
  obtain ⟨w',m',run⟩ := run
  have := (ChaseSteps.follow_group_exact marking asks group fits run).2 ⟨one,0#u32,1#u32⟩ (by rw [records]; simp) (by simp [held]) two
    (by rw [(kept (by rw [records]; simp)).2]; simp)
  exact ⟨w',m',run,this⟩

/-- Before section 1 is marked, its record waits. -/
theorem waits : ∃ rows, waiting_records marks group 0#u32 ([],[]) = ok rows ∧ (one,0#u32,0#u32) ∈ rows.val := by
  have run : ∃ rows, waiting_records marks group 0#u32 ([],[]) = ok rows := by
    refine ⟨?_,?_⟩
    rotate_left 1
    · set_option maxRecDepth 100000 in
      forward [group,marks,one,two,three]
      rfl
  obtain ⟨rows,run⟩ := run
  exact ⟨rows,run,(ChaseSteps.waiting_exact asks group few 0#u32 _ run _).mpr ⟨rfl,⟨one,0#u32,1#u32⟩,by rw [records]; rfl,rfl,by simp [held]⟩⟩

/-! ### The worker -/

/-- The first batch leads to section 3, and the next ones to nothing. -/
def lists : core.ops.function.FnMut Nat (Slice Id × alloc.vec.Vec Id) (alloc.vec.Vec Id) :=
  let call (n : Nat) (_ : Slice Id × alloc.vec.Vec Id) : Result (alloc.vec.Vec Id × Nat) :=
    match n with
    | 0 => ok (.new _,0)
    | n+1 => ok (.from [three] (by simp; scalar_tac),n)
  ⟨⟨fun n x => do let r ← call n x; ok r.1⟩,call⟩
/-- Counts the batches for other workers. -/
def spawns : core.ops.function.FnMut Nat (alloc.vec.Vec Id) Unit := ⟨⟨fun _ _ => ok ()⟩,fun n _ => ok ((),n+1)⟩

theorem worked : ∃ e s, chase lists spawns (.from [two] (by simp; scalar_tac)) 1 0 = ok (e,s) := by
  have c : Chase.Contract lists spawns (fun _ _ _ => True) id := {
    expand := fun _ _ e _ _ _ => by
      cases e with
      | zero => exact ⟨_,_,rfl,trivial,fun h => absurd (by simp) h⟩
      | succ n => exact ⟨_,_,rfl,trivial,fun _ => Nat.lt_succ_self _⟩
    spawn := fun _ _ _ _ _ _ _ => ⟨_,rfl,trivial⟩ }
  obtain ⟨e,s,run,_⟩ := Chase.owes_nothing c (.from [two] (by simp; scalar_tac)) 1 0 trivial
  exact ⟨e,s,run⟩

#print axioms alone
#print axioms marked
#print axioms passed
#print axioms fixed
#print axioms drains_all
#print axioms threaded
#print axioms followed
#print axioms waits
#print axioms worked
end GcMarkExamples
