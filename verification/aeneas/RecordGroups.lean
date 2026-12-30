import ArmedRecords

/-! How the unwind records of a file are cut into groups, to arm them in parallel. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_gc_pre (FdeGroup)
open PartialLoop ArmedRecords
namespace RecordGroups
-- Some steps are for one of the two overflow modes only.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A stream without a record that is cut off. -/
inductive Whole : List Std.U32 → Prop
  | nil : Whole []
  | cons {f n : Std.U32} {names rest : List Std.U32} : n.val = names.length → Whole rest → Whole (f :: n :: (names ++ rest))

theorem parse_cons (f n : Std.U32) (names rest : List Std.U32) (h : n.val = names.length) :
    parse (f :: n :: (names ++ rest)) = (f,names) :: parse rest := by
  rw [parse,ite_eq_left (by simp [h]),h]
  simp

theorem parse_append {a : List Std.U32} (whole : Whole a) (b : List Std.U32) : parse (a ++ b) = parse a ++ parse b := by
  induction whole with
  | nil => simp [parse]
  | @cons f n names rest h _ ih =>
    rw [List.cons_append,List.cons_append,List.append_assoc,parse_cons _ _ _ _ h,parse_cons _ _ _ _ h,ih]
    rfl

theorem Whole.append {a b : List Std.U32} (one : Whole a) (two : Whole b) : Whole (a ++ b) := by
  induction one with
  | nil => exact two
  | @cons f n names rest h _ ih =>
    rw [List.cons_append,List.cons_append,List.append_assoc]
    exact .cons h ih

/-- The words of one group. -/
def cut (ws : List Std.U32) (g : FdeGroup) : List Std.U32 :=
  (ws.take (UScalar.val (ty := .U32) g.end)).drop (UScalar.val (ty := .U32) g.start)

/-- The groups have all records of a file, in order. -/
theorem cut_exact (casts : Casts (σ := σ)) (file : bald_input_types.FileId) (ws : Slice Std.U32) (whole : Whole ws.val)
    (few : ws.val.length < 2^32) :
    Gives (bald_gc_pre.record_groups (σ := σ) file ws) fun gs =>
      gs.val.flatMap (fun g => parse (cut ws.val g)) = parse ws.val ∧ ∀ g ∈ gs.val, g.file = file ∧
        UScalar.val (ty := .U32) g.start ≤ UScalar.val (ty := .U32) g.end ∧ UScalar.val (ty := .U32) g.end ≤ ws.val.length := by
  unfold bald_gc_pre.record_groups
  refine .step fun records new => ?_
  obtain rfl : (⟨ws⟩ : bald_gc_pre.FdeRecords) = records := by simpa [bald_gc_pre.FdeRecords.new] using new
  unfold bald_gc_pre.record_groups_loop
  refine .loops (fun x => (∃ before now, ws.val = before ++ now ++ x.2.1.val ∧ x.2.2.1.val = before.length ∧ Whole now ∧ Whole x.2.1.val ∧
      (x.2.1.val = [] → now = []) ∧ x.1.val.flatMap (fun g => parse (cut ws.val g)) ++ parse now ++ parse x.2.1.val = parse ws.val) ∧
      ∀ g ∈ x.1.val, g.file = file ∧
        UScalar.val (ty := .U32) g.start ≤ UScalar.val (ty := .U32) g.end ∧ UScalar.val (ty := .U32) g.end ≤ ws.val.length)
    (fun x here => ?_) ⟨⟨[],[],by simp,by simp,.nil,whole,fun _ => rfl,by simp [parse]⟩,by simp⟩
  obtain ⟨groups,s,start,count⟩ := x
  obtain ⟨⟨before,now,shape,start_,now_,left,ends,so_far⟩,each⟩ := here
  dsimp only at shape start_ left ends so_far each
  unfold bald_gc_pre.record_groups_loop.body
  dsimp only
  refine .step fun r next => ?_
  have one := read_exact casts s _ next
  obtain ⟨o,records⟩ := r
  cases o with
  | none =>
    dsimp only at one
    have empty : s.val = [] := by
      generalize s.val = l at left one
      cases left with
      | nil => rfl
      | cons h _ => rw [parse_cons _ _ _ _ h] at one; cases one
    refine .ret ⟨?_,each⟩
    simpa [ends empty,empty,parse] using so_far
  | some p =>
    obtain ⟨function,names⟩ := p
    obtain ⟨one,shorter,n,size,is⟩ := one
    dsimp only at one shorter size is
    have rest_ : Whole records.words.val := by
      rw [is] at left
      generalize hl : function :: n :: (names.val ++ records.words.val) = l at left
      cases left with
      | nil => cases hl
      | @cons f' n' names' rest' h whole' =>
        obtain ⟨n_,hl⟩ := List.cons.inj (List.cons.inj hl).2
        exact (List.append_inj hl (by rw [← size,n_,h])).2 ▸ whole'
    let now' := now ++ (function :: n :: names.val)
    have now'_ : Whole now' := now_.append (by simpa using Whole.cons (f := function) size .nil)
    have shape' : ws.val = before ++ now' ++ records.words.val := by rw [shape,is]; simp [now']
    have parsed : parse now' ++ parse records.words.val = parse now ++ parse s.val := by
      rw [one,parse_append now_]
      have := parse_cons function n names.val [] size
      rw [List.append_nil] at this
      rw [this]; simp [parse]
    have total : before.length + now'.length + records.words.val.length = ws.val.length := by rw [shape']; simp; omega
    obtain ⟨stop,sub,wsub,stop_⟩ := Straight.minusSize (Slice.len ws) (Slice.len records.words) (by simp; omega)
    have stop_ : stop.val = before.length + now'.length := by rw [stop_]; simp; omega
    have narrow (n : Std.Usize) (h : n.val < 2^32) : (UScalar.cast .U32 n : Std.U32).val = n.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
    have pushed_ (count' : Std.Usize) : Gives (do
        let fg ← FdeGroup.new file start stop
        let groups1 ← alloc.vec.Vec.push groups fg
        ok (ControlFlow.cont (β := alloc.vec.Vec FdeGroup) (groups1,records.words,stop,count'))) (fun r => match r with
          | .cont x => (∃ before now, ws.val = before ++ now ++ x.2.1.val ∧ x.2.2.1.val = before.length ∧ Whole now ∧ Whole x.2.1.val ∧
      (x.2.1.val = [] → now = []) ∧ x.1.val.flatMap (fun g => parse (cut ws.val g)) ++ parse now ++ parse x.2.1.val = parse ws.val) ∧
      ∀ g ∈ x.1.val, g.file = file ∧
        UScalar.val (ty := .U32) g.start ≤ UScalar.val (ty := .U32) g.end ∧ UScalar.val (ty := .U32) g.end ≤ ws.val.length
          | .done y => y.val.flatMap (fun g => parse (cut ws.val g)) = parse ws.val ∧ ∀ g ∈ y.val, g.file = file ∧
        UScalar.val (ty := .U32) g.start ≤ UScalar.val (ty := .U32) g.end ∧ UScalar.val (ty := .U32) g.end ≤ ws.val.length) := by
      refine .step fun fg made => .step fun groups1 push => .ret ?_
      have push := pushed _ push
      have fg_ : fg.file = file ∧ UScalar.val (ty := .U32) fg.start = before.length ∧ UScalar.val (ty := .U32) fg.end = before.length + now'.length := by
        unfold FdeGroup.new bald_gc_pre.FdeId.from_usize_unchecked at made
        obtain ⟨a,first,made⟩ := bound made
        obtain ⟨b,second,made⟩ := bound made
        have cast_ {x : Std.Usize} {y : bald_gc_pre.FdeId} (h : (do
            let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
            massert (x <= i)
            let i1 ← lift (UScalar.cast .U32 x)
            ok i1) = ok y) : y = UScalar.cast .U32 x := by
          obtain ⟨_,_,h⟩ := bound h
          obtain ⟨_,_,h⟩ := bound h
          simpa [lift] using h.symm
        have a_ : a = UScalar.cast .U32 start := by first | exact cast_ first | simpa [lift] using first.symm
        have b_ : b = UScalar.cast .U32 stop := by first | exact cast_ second | simpa [lift] using second.symm
        rw [← ok_injective made]
        dsimp only
        rw [a_,b_]
        exact ⟨rfl,(narrow start (by omega)).trans start_,(narrow stop (by omega)).trans stop_⟩
      refine ⟨⟨before ++ now',[],by rw [shape']; simp,by dsimp only; rw [stop_]; simp,.nil,rest_,fun _ => rfl,?_⟩,?_⟩
      · have piece : cut ws.val fg = now' := by
          rw [cut,fg_.2.1,fg_.2.2,shape',List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
          simp
        dsimp only
        rw [push,List.flatMap_append,List.flatMap_singleton,piece,← so_far]
        simp only [parse,List.append_nil,List.append_assoc]
        rw [parsed]
      · intro g mem
        dsimp only at mem
        rw [push] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact each g mem
        · cases List.mem_singleton.mp mem
          exact ⟨fg_.1,by omega,by omega⟩
    simp only [core.option.Option.is_some]
    refine .step fun count1 _ => ?_
    split
    · simp only [sub,wsub,lift,bind_ok]
      exact (pushed_ 0#usize).imp fun r h => by cases r <;> exact h
    · refine .step fun b empty => ?_
      split
      · simp only [sub,wsub,lift,bind_ok]
        exact (pushed_ 0#usize).imp fun r h => by cases r <;> exact h
      · rename_i more
        refine .ret ⟨⟨before,now',shape',start_,now'_,rest_,fun h => ?_,?_⟩,each⟩
        · exfalso
          apply more
          rw [← ok_injective empty]
          dsimp only at h
          simp [h]
        · dsimp only
          rw [List.append_assoc,parsed,← List.append_assoc]
          exact so_far

#print axioms cut_exact
end RecordGroups
