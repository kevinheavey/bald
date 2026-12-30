import MarkOrder
import Evaluate

/-! The assumptions of `marking_exact` can hold together. Here is a small link whose marks are a list, for which all of them are proved, and
the marking runs on it. Section 1 is pinned and refers to 2. The unwind record of 2 names 3, whose metadata names 4. Section 6 is a late root,
and 5 is pinned but no root. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind bald_gc_unwind.late bald_gc_unwind.roots bald_gc_unwind.conditional
open ChaseWaiting ConditionalEdges LateMarks RootMarks ChaseSteps
namespace MarkWitness

deriving instance DecidableEq for bald_input_types.InputSectionId

private def sec (n : Std.U32) : Id := ⟨0#u32,n⟩

private def held (m : List Id) : Set Id := {s | s ∈ m}
private def targets (a : Id) : List Id := if a = sec 1#u32 then [sec 2#u32] else []
private def follows (a b : Id) : Prop := b ∈ targets a
private def called (m : List Id) : List Id := if sec 3#u32 ∈ m then [sec 4#u32] else []
private def names (s : Set Id) : Set Id := {n | sec 3#u32 ∈ s ∧ n = sec 4#u32}
private def kept (s : Id) : Prop := s ≠ sec 5#u32
private instance : DecidablePred kept := fun s => inferInstanceAs (Decidable (s ≠ sec 5#u32))

private def vec {α : Type} (l : List α) : Result (alloc.vec.Vec α) := if h : l.length ≤ Std.Usize.max then ok (.from l h) else fail .undef

/-- Those of the sections that have no mark yet. -/
private def new (m l : List Id) : List Id := (l.filter (· ∉ m)).dedup

/-- What the records of live functions name. -/
private def recorded (m : List Id) (gs : List ArmedFdeGroup) : List Id :=
  gs.flatMap fun G => G.fdes.val.flatMap fun f => if f.func ∈ m then UnwindPass.of G f else []

/-- The record with these numbers, if its function has no mark. -/
private def row (m : List Id) (gs : List ArmedFdeGroup) (g k : Nat) : Option Row :=
  if hg : g < 2^32 then if hk : k < 2^32 then gs[g]?.bind fun G => G.fdes.val[k]?.bind fun f =>
    if f.func ∈ m then none else some (f.func,UScalar.ofNatCore g hg,UScalar.ofNatCore k hk) else none else none

private def rows (m : List Id) (gs : List ArmedFdeGroup) : List Row :=
  ((List.range gs.length).flatMap fun g => (List.range ((gs[g]?.map (·.fdes.val.length)).getD 0)).filterMap (row m gs g)).mergeSort
    fun a b => key a.1 ≤ key b.1

private def marks : Marks (List Id) where
  live m s := ok (decide (s ∈ m))
  mark m _ b := ok (decide (b ∉ m),if b ∈ m then m else m ++ [b])
  expand m a w := do let w ← vec (w.val ++ new m (targets a)); ok (m ++ new m (targets a),w)

private def toy : Late (List Id) where
  conditionalPassesInst := {
    MarksInst := marks
    follow_groups := fun m gs => do let w ← vec (new m (recorded m gs.val)); ok (w,m ++ new m (recorded m gs.val))
    drain := fun m _ => ok (m ++ new m (m.flatMap targets))
    waiting := fun m gs => vec (rows m gs.val) }
  mark_named m := do let w ← vec (new m (called m)); ok (w,m ++ new m (called m))

private def pins : Roots (List Id) := ⟨fun _ s => ok (decide (kept s)),fun m s => ok (decide (s ∉ m),if s ∈ m then m else m ++ [s])⟩
private def all : Roots (List Id) := ⟨fun _ _ => ok true,fun m s => ok (decide (s ∉ m),if s ∈ m then m else m ++ [s])⟩

private theorem vec_ok {α : Type} {l : List α} {v : alloc.vec.Vec α} (h : vec l = ok v) : v.val = l := by
  unfold vec at h
  split at h
  · rw [← ok_injective h]; simp
  · simp at h

private theorem mem_new {m l : List Id} {n : Id} : n ∈ new m l ↔ n ∈ l ∧ n ∉ m := by simp [new]

private theorem mem_add {m l : List Id} {n : Id} : n ∈ m ++ new m l ↔ n ∈ m ∨ n ∈ l := by
  rw [List.mem_append,mem_new]; tauto

/-- Marking a list, and noting what is new. -/
private theorem grew (m l w : List Id) {E : Id → Prop} (each : ∀ n ∈ l, E n) : Grew held E m (m ++ new m l) w (w ++ new m l) where
  keeps _ h := List.mem_append_left _ h
  old _ h := List.mem_append_left _ h
  new _ h := (List.mem_append.mp h).imp_right fun h => ⟨List.mem_append_right _ h,(mem_new.mp h).2⟩
  owed n h := (List.mem_append.mp h).imp_right fun h => ⟨each n (mem_new.mp h).1,List.mem_append_right _ h⟩

private theorem mem_recorded {m : List Id} {gs : List ArmedFdeGroup} {n : Id} :
    n ∈ recorded m gs ↔ ∃ G ∈ gs, ∃ f ∈ G.fdes.val, f.func ∈ m ∧ n ∈ UnwindPass.of G f := by
  simp only [recorded,List.mem_flatMap]
  refine exists_congr fun G => and_congr_right fun _ => exists_congr fun f => and_congr_right fun _ => ?_
  split <;> simp_all

private theorem row_exact {m : List Id} {gs : List ArmedFdeGroup} {g k : Nat} {r : Row} :
    row m gs g k = some r ↔ r.2.1.val = g ∧ r.2.2.val = k ∧ ∃ G f, Record gs r G f ∧ f.func ∉ held m := by
  obtain ⟨s,a,b⟩ := r
  have small (x : Std.U32) : x.val < 2^32 := x.hBounds
  constructor
  · intro h
    unfold row at h
    split at h
    · split at h
      · obtain ⟨G,at_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨f,there,h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · cases h
        · rename_i no
          cases h
          exact ⟨rfl,rfl,G,f,⟨at_,there,rfl⟩,no⟩
      · cases h
    · cases h
  · rintro ⟨rfl,rfl,G,f,⟨at_,there,rfl⟩,no⟩
    dsimp only at at_ there ⊢
    have no : f.func ∉ m := no
    simp only [row,small a,small b,_root_.dite_true,at_,there,Option.bind_some,no,ite_false]
    rfl

private theorem mem_rows {m : List Id} {gs : List ArmedFdeGroup} {r : Row} : r ∈ rows m gs ↔ ∃ G f, Record gs r G f ∧ f.func ∉ held m := by
  simp only [rows,List.mem_mergeSort,List.mem_flatMap,List.mem_range,List.mem_filterMap,row_exact]
  constructor
  · rintro ⟨_,_,_,_,_,_,h⟩; exact h
  · rintro ⟨G,f,⟨at_,there,is⟩,no⟩
    refine ⟨_,(List.getElem?_eq_some_iff.mp at_).choose,_,?_,rfl,rfl,G,f,⟨at_,there,is⟩,no⟩
    rw [at_]
    exact (List.getElem?_eq_some_iff.mp there).choose

private theorem marking : Marking marks held follows where
  mark m a b new m' h := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective h)
    refine ⟨by simp [held],?_⟩
    ext n
    by_cases old : b ∈ m
    · simp only [old,ite_true,held,Set.mem_insert_iff,Set.mem_ofPred_eq]
      exact ⟨.inr,fun h => h.elim (fun e => e ▸ old) id⟩
    · simp only [old,ite_false,held,Set.mem_insert_iff,Set.mem_ofPred_eq,List.mem_append,List.mem_singleton]
      tauto
  expand m a w m' w' h := by
    obtain ⟨v,made,h⟩ := ScanFrames.split h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective h)
    rw [vec_ok made]
    exact ⟨grew m _ _ fun _ h => h,fun n h => mem_add.mpr (.inr h)⟩

private theorem together : Together toy.conditionalPassesInst held follows where
  follow_groups m gs w m' h _ := by
    obtain ⟨v,made,h⟩ := ScanFrames.split h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective h)
    rw [vec_ok made]
    refine ⟨⟨by simpa using grew m (recorded m gs.val) [] fun _ _ => trivial,fun n h => List.mem_append_left _ h,fun n h => ?_⟩,
      fun G mG f mf on t mt => mem_add.mpr (.inr (mem_recorded.mpr ⟨G,mG,f,mf,on,mt⟩))⟩
    rcases mem_add.mp h with h | h
    · exact ⟨n,h,.refl⟩
    · obtain ⟨G,mG,f,mf,on,mt⟩ := mem_recorded.mp h
      exact ⟨f.func,on,.single ⟨G,mG,f,mf,rfl,mt⟩⟩
  drain m w m' h _ _ := by
    obtain rfl := ok_injective h
    refine ⟨⟨fun n h => List.mem_append_left _ h,fun n h => ?_⟩,fun a b e h => ?_⟩
    · rcases mem_add.mp h with h | h
      · exact ⟨n,h,.refl⟩
      · obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
        exact ⟨a,ha,.single h⟩
    · -- Nothing follows from what was added.
      rcases mem_add.mp h with h | h
      · exact mem_add.mpr (.inr (List.mem_flatMap.mpr ⟨a,h,e⟩))
      · obtain ⟨c,_,h⟩ := List.mem_flatMap.mp h
        exfalso
        unfold follows targets at *
        split at h
        · obtain rfl := List.mem_singleton.mp h
          simp [sec] at e
        · cases h
  waiting m gs rs h _ := by
    rw [vec_ok h]
    refine ⟨?_,fun r => mem_rows⟩
    rw [List.pairwise_map]
    have := List.pairwise_mergeSort (le := fun a b : Row => decide (key a.1 ≤ key b.1)) (by simp; omega) (by simp; omega)
      ((List.range gs.val.length).flatMap fun g => (List.range ((gs.val[g]?.map (·.fdes.val.length)).getD 0)).filterMap (row m gs.val g))
    exact this.imp fun h => by simpa using h

private theorem named : Named toy held names := by
  intro m w m' h
  obtain ⟨v,made,h⟩ := ScanFrames.split h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective h)
  rw [vec_ok made]
  refine ⟨Set.ext fun n => mem_add.trans (or_congr_right ?_),fun n => ?_⟩
  · unfold called names held
    split <;> simp_all
  · show _ ↔ n ∈ m ++ _ ∧ n ∉ m
    rw [mem_add,mem_new]; tauto

private theorem answers {r : Roots (List Id)} {k : Id → Prop} [DecidablePred k] (is : r.is_root = fun _ s => ok (decide (k s)))
    (mark : r.mark = fun m s => ok (decide (s ∉ m),if s ∈ m then m else m ++ [s])) : Answers r held k where
  is_root m s b h := by rw [is] at h; rw [← ok_injective h]; simp
  mark m s new m' h := by rw [mark] at h; exact marking.mark m s s new m' h

/-- The record of section 2, which names section 3. -/
private def group : ArmedFdeGroup := ⟨.from [⟨sec 2#u32,0#u32,1#u32⟩] (by simp; scalar_tac),.from [sec 3#u32] (by simp; scalar_tac)⟩
private def groups : Slice ArmedFdeGroup := .from [group] (by simp; scalar_tac)
private def list (l : List Id) (h : l.length ≤ Std.Usize.max) : Slice Id := .from l h

private theorem armed : Armed groups.val 1 where
  fits G mG f mf := by
    obtain rfl : G = group := by simpa [groups] using mG
    obtain rfl : f = ⟨sec 2#u32,0#u32,1#u32⟩ := by simpa [group] using mf
    simp [group]
  same g G g' G' f f' low _ here := by
    have : g < 1 := by simpa [groups] using (List.getElem?_eq_some_iff.mp here).choose
    omega
  last := by simp [groups]
  few := ⟨by simp [groups],fun G mG => by
    obtain rfl : G = group := by simpa [groups] using mG
    simp [group]⟩

private def pinned : Slice Id := list [sec 1#u32,sec 5#u32] (by simp; scalar_tac)
private def none_ : Slice Id := list [] (by simp)
private def late_ : Slice Id := list [sec 6#u32] (by simp; scalar_tac)

/-- **Whatever this marking returns is what `marking_exact` says.** All of its assumptions are proved here. -/
theorem marking_holds {m : List Id} (run : MarkOrder.marking toy pins all none_ pinned none_ late_ groups 1#usize groups 1#usize false true [] = ok m) :
    held m = Least (fun a b => Kept groups.val a b ∨ follows a b) names ({s | s ∈ pinned.val ∧ kept s} ∪ {s | s ∈ late_.val}) := by
  have := MarkOrder.marking_exact toy marking (fun m s b h => by rw [← ok_injective h]; simp [held]) together named
    (fun s t sub n h => ⟨sub h.1,h.2⟩) (answers (k := kept) rfl rfl) (answers (r := all) (k := fun _ => True) (by simp [all]) rfl)
    none_ pinned none_ late_ groups groups 1#usize 1#usize armed armed (fun _ h => h) false true (fun _ _ h => h) (by simp [held]) run
  simpa [none_,list] using this

run_def last_ : MarkOrder.marking toy pins all none_ pinned none_ late_ groups 1#usize groups 1#usize false true []
/-- It returns, with the marks that the comment at the top describes. -/
theorem marks_five : ∃ m, MarkOrder.marking toy pins all none_ pinned none_ late_ groups 1#usize groups 1#usize false true [] = ok m ∧ m.map (·.section.val) = [1,2,3,6,4] ∧
    held m = Least (fun a b => Kept groups.val a b ∨ follows a b) names ({s | s ∈ pinned.val ∧ kept s} ∪ {s | s ∈ late_.val}) :=
  ⟨_,last__run,by decide,marking_holds last__run⟩

#print axioms marking_holds
#print axioms marks_five
end MarkWitness
