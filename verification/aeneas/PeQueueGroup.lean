import PeQueueMember
import PeQueueSeveral
import PeQueueSplit
import ForLoops

/-! Bald finds the members that are queued next to each other (`Run::of`) and keeps the first of them (`Run::cut`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (Member firsts)

/-- A member with the name that it was fetched for. -/
abbrev Wanted := (Std.Usize × Std.U64) × Std.Usize

/-- As the model has it. -/
def plain (x : Wanted) : Member × Nat := (plainly x.1,x.2.val)

def waiting_ (x : Wanted) : Task := .Member x.1 x.2

/-- The members of a set. -/
def among (l : List (Std.Usize × Std.U64)) (m : Member) : Bool := decide (m ∈ l.map plainly)

theorem among_is {l : List (Std.Usize × Std.U64)} (m : Std.Usize × Std.U64) : among l (plainly m) = decide (m ∈ l) := by
  unfold among
  refine decide_eq_decide.mpr ⟨fun h => ?_,fun h => List.mem_map_of_mem h⟩
  obtain ⟨n,mem,e⟩ := List.mem_map.mp h
  exact plainly_inj e ▸ mem

theorem mark_among {k l : List (Std.Usize × Std.U64)} {m : Std.Usize × Std.U64} (h : ∀ n, n ∈ l ↔ n = m ∨ n ∈ k) : among l = PeQueue.mark (among k) (plainly m) := by
  funext n
  unfold among PeQueue.mark
  rw [← Bool.decide_or]
  refine decide_eq_decide.mpr ?_
  simp only [List.mem_map]
  constructor
  · rintro ⟨x,mem,rfl⟩
    rcases (h x).mp mem with rfl | mem
    · exact .inl rfl
    · exact .inr ⟨x,mem,rfl⟩
  · rintro (rfl | ⟨x,mem,rfl⟩)
    · exact ⟨m,(h m).mpr (.inl rfl),rfl⟩
    · exact ⟨x,(h x).mpr (.inr mem),rfl⟩

/-- What is known of the members `xs` that come next: those that are new, and where each is. -/
structure Found (pulled : List (Std.Usize × Std.U64)) (xs : List Wanted) (members : List Wanted) (places : List Std.Usize) (now : List (Std.Usize × Std.U64)) : Prop where
  first : members.map plain = firsts (among pulled) (xs.map plain)
  now : ∀ m, m ∈ now ↔ m ∈ pulled ∨ m ∈ members.map (·.1)
  size : places.length = members.length
  places : ∀ (k : Nat) (p : Std.Usize), places[k]? = some p → p.val ≤ xs.length ∧ firsts (among pulled) ((xs.take p.val).map plain) = (members.take k).map plain

theorem marks_among {pulled now : List (Std.Usize × Std.U64)} {members : List Wanted} (h : ∀ m, m ∈ now ↔ m ∈ pulled ∨ m ∈ members.map (·.1)) :
    PeQueue.marks (among pulled) (members.map plain) = among now := by
  funext n
  rw [Bool.eq_iff_iff,PeQueue.marks_iff]
  unfold among
  simp only [decide_eq_true_eq,List.mem_map,h,plain]
  constructor
  · rintro (⟨x,mem,rfl⟩ | ⟨_,⟨x,mem,rfl⟩,rfl⟩)
    · exact ⟨x,.inl mem,rfl⟩
    · exact ⟨x.1,.inr ⟨x,mem,rfl⟩,rfl⟩
  · rintro ⟨x,mem | ⟨y,mem,rfl⟩,rfl⟩
    · exact .inl ⟨x,mem,rfl⟩
    · exact .inr ⟨_,⟨y,mem,rfl⟩,rfl⟩

theorem insert_member {s t : std.collections.hash.set.HashSet (Std.Usize × Std.U64)} {m : Std.Usize × Std.U64} {b : Bool}
    (h : std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU64) s m = ok (b,t)) :
    b = decide (m ∉ s.keys) ∧ ∀ n, n ∈ t.keys ↔ n = m ∨ n ∈ s.keys := by
  rw [std.collections.hash.set.HashSet.insert.spec _ _ _ fun y => member_eq y m] at h
  obtain ⟨one,rfl⟩ := Prod.mk.inj (same h)
  refine ⟨by rw [← one]; exact decide_eq_decide.mpr Iff.rfl,fun n => ?_⟩
  split
  · rename_i old; exact ⟨.inr,fun x => x.elim (fun e => e ▸ old) id⟩
  · simp

theorem go_member {m : Std.Usize × Std.U64} : ∀ (l : List (Std.Usize × Std.U64)) {keys : List (Std.Usize × Std.U64)},
    std.collections.hash.set.HashSet.remove.go (core.borrow.Borrow.Blanket (Std.Usize × Std.U64)) (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU64) m l = ok keys →
    ∀ n, n ∈ keys ↔ n ∈ l ∧ n ≠ m
  | [], keys, ran => by cases same ran; simp
  | y::ys, keys, ran => by
    unfold std.collections.hash.set.HashSet.remove.go at ran
    obtain ⟨z,is,ran⟩ := bind_ok.mp ran
    cases same is
    obtain ⟨c,eq,ran⟩ := bind_ok.mp ran
    rw [member_eq] at eq
    obtain ⟨rest,more,ran⟩ := bind_ok.mp ran
    have ih := go_member ys more
    have eq := same eq
    intro n
    by_cases e : y = m
    · rw [ite_eq_left (by rw [← eq]; simp [e])] at ran
      cases same ran
      rw [ih n,List.mem_cons]
      constructor
      · exact fun ⟨a,b⟩ => ⟨.inr a,b⟩
      · rintro ⟨rfl | a,b⟩
        · exact absurd e b
        · exact ⟨a,b⟩
    · rw [ite_eq_right (by rw [← eq]; simp [e])] at ran
      cases same ran
      rw [List.mem_cons,ih n,List.mem_cons]
      constructor
      · rintro (rfl | ⟨a,b⟩)
        · exact ⟨.inl rfl,e⟩
        · exact ⟨.inr a,b⟩
      · rintro ⟨rfl | a,b⟩
        · exact .inl rfl
        · exact .inr ⟨a,b⟩

theorem remove_member {s t : std.collections.hash.set.HashSet (Std.Usize × Std.U64)} {m : Std.Usize × Std.U64} {b : Bool} {B : Type} {h1 h3 : core.hash.Hash (Std.Usize × Std.U64)} {S : Type}
    {h2 : core.hash.BuildHasher S B}
    (h : std.collections.hash.set.HashSet.remove (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU64) h1 h2 (core.borrow.Borrow.Blanket (Std.Usize × Std.U64)) h3
      (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU64) s m = ok (b,t)) : ∀ n, n ∈ t.keys ↔ n ∈ s.keys ∧ n ≠ m := by
  unfold std.collections.hash.set.HashSet.remove at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨keys,ran,h⟩ := bind_ok.mp h
  cases same h
  exact go_member _ ran

/-- The next one of the queue, with its number. -/
theorem next_numbered {it it' : core.iter.adapters.enumerate.Enumerate (alloc.collections.vec_deque.iter.Iter Task)} {o : Option (Std.Usize × Task)}
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Task) it = ok (o,it')) :
    match o with
    | none => it.iter = []
    | some (n,x) => it.iter = x :: it'.iter ∧ n = it.count ∧ it'.count.val = n.val + 1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  obtain ⟨⟨o1,rest⟩,one,h⟩ := bind_ok.mp h
  obtain ⟨e,r⟩ := Prod.mk.inj (same one)
  cases l : it.iter with
  | nil =>
    rw [l] at e
    subst e
    cases same h; rfl
  | cons x xs =>
    rw [l] at e r
    subst e
    subst r
    obtain ⟨n,add,h⟩ := bind_ok.mp h
    cases same h
    refine ⟨rfl,rfl,?_⟩
    have := UScalar.add_equiv it.count 1#usize
    rw [add] at this
    simpa using this.2.1

/-- **`Run::of`** finds the members at the front of the queue. -/
theorem of_ok (_wide : System.Platform.numBits = 64) {tasks : List Task} {pulled now : std.collections.hash.set.HashSet (Std.Usize × Std.U64)} {banned} (none_ : banned.keys = []) {run : Run}
    (h : Run.of tasks pulled banned = ok (run,now)) :
    ∃ xs rest, tasks = xs.map waiting_ ++ rest ∧ run.tasks.val = xs.length ∧ Found pulled.keys xs run.members.val run.places.val now.keys := by
  unfold Run.of at h
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨⟨now1,members,places,repeats,count⟩,ran,h⟩ := bind_ok.mp h
  cases same h
  unfold Run.of_loop at ran
  refine PartialLoop.returns_any
    (fun x : core.iter.adapters.enumerate.Enumerate (alloc.collections.vec_deque.iter.Iter Task) × std.collections.hash.set.HashSet (Std.Usize × Std.U64) ×
        alloc.vec.Vec Wanted × alloc.vec.Vec Std.Usize × alloc.vec.Vec (Std.Usize × Std.Usize) × Std.Usize =>
      ∃ xs, tasks = xs.map waiting_ ++ x.1.iter ∧ x.1.count.val = xs.length ∧ x.2.2.2.2.2.val = xs.length ∧ Found pulled.keys xs x.2.2.1.val x.2.2.2.1.val x.2.1.keys)
    (fun x : std.collections.hash.set.HashSet (Std.Usize × Std.U64) × alloc.vec.Vec Wanted × alloc.vec.Vec Std.Usize × alloc.vec.Vec (Std.Usize × Std.Usize) × Std.Usize =>
      ∃ xs rest, tasks = xs.map waiting_ ++ rest ∧ x.2.2.2.2.val = xs.length ∧ Found pulled.keys xs x.2.1.val x.2.2.1.val x.1.keys)
    ?_ ⟨[],rfl,rfl,rfl,rfl,by simp [alloc.vec.Vec.new],rfl,by simp [alloc.vec.Vec.new]⟩ ran
  rintro ⟨it,now,members,places,repeats,count⟩ r ⟨xs,cut,number,len,found⟩ run
  dsimp only at cut number len found run ⊢
  have ends : ∃ xs rest, tasks = xs.map waiting_ ++ rest ∧ count.val = xs.length ∧ Found pulled.keys xs members.val places.val now.keys := ⟨xs,_,cut,len,found⟩
  unfold Run.of_loop.body at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
  have next := next_numbered next
  cases o with
  | none => cases same run; exact ends
  | some x =>
  obtain ⟨at_,task⟩ := x
  obtain ⟨front,rfl,number'⟩ := next
  cases task with
  | Object => cases same run; exact ends
  | Imports => cases same run; exact ends
  | Library => cases same run; exact ends
  | Loaded => cases same run; exact ends
  | Member m reason =>
  obtain ⟨b,has,run⟩ := bind_ok.mp run
  have : b = false := by
    unfold std.collections.hash.set.HashSet.contains at has
    rw [none_] at has
    exact (same has).symm
  subst this
  obtain ⟨⟨now1,members1,places1,repeats1,it1⟩,one,run⟩ := bind_ok.mp run
  replace one := (ite_eq_right Bool.false_ne_true).symm.trans one
  obtain ⟨⟨new,now2⟩,ins,one⟩ := bind_ok.mp one
  obtain ⟨⟨members2,places2,repeats2⟩,put,one⟩ := bind_ok.mp one
  cases same one
  obtain ⟨count1,add,run⟩ := bind_ok.mp run
  cases same run
  obtain ⟨is_new,now_is⟩ := insert_member ins
  have len1 : count1.val = xs.length + 1 := by
    rw [← number]
    first
    | exact PeLevelRust.add_checked add
    | exact PeLevelRust.add_usize _wide add (by
        have := it'.count.hBounds
        simp only [UScalarTy.numBits,_wide] at this
        show it.count.val + 1 < 2^64
        omega)
  refine ⟨xs ++ [(m,reason)],by rw [cut,front]; simp [waiting_],by rw [number',number]; simp,by simpa using len1,?_⟩
  dsimp only
  have marked := marks_among found.now
  have more : ∀ (k : Nat) (p : Std.Usize), places.val[k]? = some p → p.val ≤ (xs ++ [(m,reason)]).length ∧
      firsts (among pulled.keys) (((xs ++ [(m,reason)]).take p.val).map plain) = (members.val.take k).map plain := fun k p get => by
    obtain ⟨le,are⟩ := found.places k p get
    exact ⟨by simp; omega,by rw [List.take_append_of_le_length le]; exact are⟩
  have all : firsts (among pulled.keys) ((xs ++ [(m,reason)]).map plain) = members.val.map plain ++ if m ∈ now.keys then [] else [plain (m,reason)] := by
    rw [List.map_append,PeQueue.firsts_append,← found.first,marked]
    simp only [List.map_cons,List.map_nil,firsts]
    rw [show among now.keys (plain (m,reason)).1 = decide (m ∈ now.keys) from among_is m]
    simp
  by_cases old : m ∈ now.keys
  · rw [show new = false by rw [is_new]; simp [old]] at put
    replace put := (ite_eq_right Bool.false_ne_true).symm.trans put
    obtain ⟨_,_,put⟩ := bind_ok.mp put
    cases same put
    rw [ite_eq_left old,List.append_nil] at all
    refine ⟨all.symm,fun n => ?_,found.size,more⟩
    rw [now_is n,found.now n]
    exact ⟨fun x => x.elim (fun e => e ▸ (found.now m).mp old) id,.inr⟩
  · rw [show new = true by rw [is_new]; simp [old]] at put
    replace put := (ite_eq_left rfl).symm.trans put
    obtain ⟨v1,push1,put⟩ := bind_ok.mp put
    obtain ⟨v2,push2,put⟩ := bind_ok.mp put
    cases same put
    have push1 := PartialLoop.pushed _ push1
    have push2 := PartialLoop.pushed _ push2
    rw [ite_eq_right old] at all
    refine ⟨by rw [push1,all]; simp,fun n => ?_,by rw [push1,push2]; simp [found.size],fun k p get => ?_⟩
    · rw [now_is n,found.now n,push1]
      simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton]
      tauto
    · rw [push2] at get
      by_cases lt : k < places.val.length
      · rw [List.getElem?_append_left lt] at get
        obtain ⟨a,b⟩ := more k p get
        exact ⟨a,by rw [b,push1,List.take_append_of_le_length (by rw [← found.size]; omega)]⟩
      · have : k = places.val.length := by
          have := (List.getElem?_eq_some_iff.mp get).1
          simp at this; omega
        subst this
        simp only [List.getElem?_concat_length,Option.some.injEq] at get
        subst get
        rw [number]
        refine ⟨by simp,?_⟩
        rw [List.take_left,push1,found.size,List.take_left]
        exact found.first.symm

/-- **`Run::cut`** keeps the first `count` new members, and everything before the next one. -/
theorem cut_ok {run run' : Run} {pulled : List (Std.Usize × Std.U64)} {xs : List Wanted} {now now' : std.collections.hash.set.HashSet (Std.Usize × Std.U64)} {count : Std.Usize}
    (h : Run.cut run count now = ok (run',now')) (tasks : run.tasks.val = xs.length) (found : Found pulled xs run.members.val run.places.val now.keys) :
    count.val ≤ run.members.val.length ∧ run'.members.val = run.members.val.take count.val ∧ run'.tasks.val ≤ xs.length ∧
    firsts (among pulled) ((xs.take run'.tasks.val).map plain) = (run.members.val.take count.val).map plain ∧
    ∀ m, m ∈ now'.keys ↔ m ∈ pulled ∨ m ∈ (run.members.val.take count.val).map (·.1) := by
  unfold Run.cut at h
  obtain ⟨s,index,h⟩ := bind_ok.mp h
  have index : count.val ≤ run.members.val.length ∧ s.val = run.members.val.drop count.val := by
    simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at index
    split at index
    · rename_i le; cases same index; exact ⟨le,Slice.from_val _ _⟩
    · simp at index
  obtain ⟨le,tail⟩ := index
  obtain ⟨it,start,h⟩ := bind_ok.mp h
  cases same start
  obtain ⟨now1,ran,h⟩ := bind_ok.mp h
  obtain ⟨v,cut_,h⟩ := bind_ok.mp h
  have cut_ : v.val = run.members.val.take count.val := by rw [← same cut_]; simp
  obtain ⟨o,get,h⟩ := bind_ok.mp h
  have get : o = run.places.val[count.val]? := by rw [← same get,← deref_val]; rfl
  obtain ⟨i,place,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨v1,_,h⟩ := bind_ok.mp h
  cases same h
  -- Those that are taken back.
  have back : ∀ m, m ∈ now'.keys ↔ m ∈ now.keys ∧ m ∉ (run.members.val.drop count.val).map (·.1) := by
    unfold Run.cut_loop at ran
    have whole : ForLoops.left (⟨s,0⟩ : core.slice.iter.Iter Wanted) = run.members.val.drop count.val := by rw [← tail]; simp [ForLoops.left]
    rw [← whole]
    refine ForLoops.over (rem := ForLoops.left) (inv := fun seen t => ∀ m, m ∈ t.keys ↔ m ∈ now.keys ∧ m ∉ seen.map (·.1))
      (post := fun t => ∀ m, m ∈ t.keys ↔ m ∈ now.keys ∧ m ∉ (ForLoops.left (⟨s,0⟩ : core.slice.iter.Iter Wanted)).map (·.1)) ran (by simp) ?_
    rintro seen jt t r cut here run_
    unfold Run.cut_loop.body at run_
    obtain ⟨⟨o,it'⟩,next,run_⟩ := bind_ok.mp run_
    have next := ForLoops.reads _ _ _ next
    cases o with
    | none => cases same run_; exact ⟨next,fun x => x⟩
    | some x =>
      obtain ⟨⟨_,t1⟩,gone,run_⟩ := bind_ok.mp run_
      cases same run_
      refine ⟨x,next,fun m => ?_⟩
      rw [remove_member gone m,here m]
      simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,not_or]
      tauto
  -- The new members are all different, and none was there before.
  obtain ⟨apart,fresh⟩ := PeQueue.firsts_new (xs.map plain) (among pulled)
  rw [← found.first,List.map_map] at apart
  have apart : (run.members.val.map (·.1)).Nodup := by
    refine List.Nodup.of_map plainly ?_
    rw [List.map_map]; exact apart
  rw [← List.take_append_drop count.val (run.members.val.map (·.1)),List.nodup_append] at apart
  have here : ∀ m, m ∈ now'.keys ↔ m ∈ pulled ∨ m ∈ (run.members.val.take count.val).map (·.1) := fun m => by
    rw [back m,found.now m,← List.take_append_drop count.val (run.members.val.map (·.1)),List.mem_append,List.map_drop,List.map_take]
    have one : m ∈ (run.members.val.map (·.1)).take count.val → m ∉ (run.members.val.map (·.1)).drop count.val := fun a b => apart.2.2 m a m b rfl
    have two : m ∈ pulled → m ∉ (run.members.val.map (·.1)).drop count.val := fun a b => by
      obtain ⟨x,mem,e⟩ := List.mem_map.mp (List.mem_of_mem_drop b)
      have := fresh (plain x) (by rw [← found.first]; exact List.mem_map_of_mem mem)
      rw [show (plain x).1 = plainly m by rw [← e]; rfl,among_is] at this
      exact of_decide_eq_false this a
    tauto
  have split_ : i.val ≤ xs.length ∧ firsts (among pulled) ((xs.take i.val).map plain) = (run.members.val.take count.val).map plain := by
    cases o with
    | some p =>
      cases same place
      exact found.places _ _ get.symm
    | none =>
      cases same place
      have := List.getElem?_eq_none_iff.mp get.symm
      rw [found.size] at this
      rw [tasks,List.take_length,List.take_of_length_le this]
      exact ⟨Nat.le_refl _,found.first.symm⟩
  exact ⟨le,cut_,split_.1,split_.2,here⟩
#print axioms of_ok
#print axioms cut_ok

end PeQueueRust
