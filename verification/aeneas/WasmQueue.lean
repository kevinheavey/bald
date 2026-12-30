import WasmInputQueue
import ParseRun
import WasmArrivals

/-! The queue of a link's inputs (`bald_wasm_input_queue::Queue`): objects and archive members are read in batches, and still each member knows how many objects
precede it. -/
open Aeneas Aeneas.Std Result bald_wasm_input_queue ParseRun WasmArrivals
namespace WasmQueue
variable {E L O M P X : Type} {inst : Parse P E L O M X} {object : E → O → Prop} {member : L → M → Prop}

/-- What the parser of a batch has to do: it reads all that waits, in order. -/
def Reads (inst : Parse P E L O M X) (object : E → O → Prop) (member : L → M → Prop) : Prop :=
  ∀ p e l o m p' e' l' o' m', inst.parse p e l o m = ok (.Ok (),p',e',l',o',m') → e'.val = [] ∧ l'.val = [] ∧
    (∃ os, o'.val = o.val ++ os ∧ List.Forall₂ object e.val os) ∧ ∃ ms, m'.val = m.val ++ ms ∧ List.Forall₂ member l.val ms

/-- The queue has taken `A`. What waits came last, first the objects and then the members. -/
def Took (object : E → O → Prop) (member : L → M → Prop) (q : Queue E L O M) (A : List (Arrival E L M)) : Prop :=
  q.positions.val.length = q.members.val.length ∧ ∃ A0, A = A0 ++ (q.eager.val.map .object ++ q.lazy.val.map .waits) ∧
    Read object member A0 0 q.objects.val (q.members.val.zip (q.positions.val.map (·.val)))

theorem empty {α : Type} {v : alloc.vec.Vec α} {b : Bool} (h : alloc.vec.Vec.is_empty v = ok b) : b = true ↔ v.val = [] := by
  unfold alloc.vec.Vec.is_empty at h
  rw [← same h]; simp

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · rw [← same h]; simp
  · exact absurd h (by simp)

theorem zip_same {α β : Type} (l : List α) (x : β) : l.zip (List.replicate l.length x) = l.map (·,x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons,List.replicate_succ,List.zip_cons_cons,ih,List.map_cons]

theorem objects_read {es : List E} {os : List O} (h : List.Forall₂ object es os) : ∀ n, Read (L := L) (M := M) object member (es.map .object) n os [] := by
  induction h with
  | nil => exact fun _ => .nil
  | cons a _ ih => exact fun n => .object a (ih (n+1))

theorem members_read {ls : List L} {ms : List M} (n : Nat) (h : List.Forall₂ member ls ms) : Read (E := E) (O := O) object member (ls.map .waits) n [] (ms.map (·,n)) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .waits a ih

/-- **Reading what waits changes nothing about the order.** -/
theorem flush_exact (reads : Reads inst object member) {q q' : Queue E L O M} {p p' : P} {A} (took : Took object member q A) (run : Queue.flush inst q p = ok (.Ok (),q',p')) :
    Took object member q' A ∧ q'.eager.val = [] ∧ q'.lazy.val = [] := by
  have batch : ∀ {q'}, (do
      let (r,p1,e,l,o,m) ← inst.parse p q.eager q.lazy q.objects q.members
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i := alloc.vec.Vec.len m
        let i1 := alloc.vec.Vec.len o
        let v ← alloc.vec.Vec.resize core.clone.CloneUsize q.positions i i1
        ok (core.result.Result.Ok (),({eager := e, lazy := l, objects := o, members := m, positions := v} : Queue E L O M),p1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame X) residual
        ok (r1,{q with eager := e, lazy := l, objects := o, members := m},p1)) = ok (.Ok (),q',p') → Took object member q' A ∧ q'.eager.val = [] ∧ q'.lazy.val = [] := by
    intro q' run
    obtain ⟨⟨r,p1,e,l,o,m⟩,parse,run⟩ := bind_ok.mp run
    obtain ⟨cf,branch,run⟩ := bind_ok.mp run
    rcases branched.mp branch with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    swap
    · obtain ⟨_,bad,run⟩ := bind_ok.mp run
      cases same run
      exact (residual bad).elim
    obtain ⟨v,sized,run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨e_,l_,⟨os,o_,eager⟩,ms,m_,lazy⟩ := reads _ _ _ _ _ _ _ _ _ _ parse
    obtain ⟨len,A0,rfl,before⟩ := took
    obtain ⟨_,sized',is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneUsize q.positions (alloc.vec.Vec.len m) (alloc.vec.Vec.len o) rfl)
    rw [sized] at sized'; cases same sized'
    have is : v.val = q.positions.val ++ List.replicate ms.length (alloc.vec.Vec.len o) := by
      rw [is]
      simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length,m_,List.length_append]
      unfold List.resize
      simp [len]
    refine ⟨⟨by rw [is,m_]; simp [len],A0 ++ (q.eager.val.map .object ++ q.lazy.val.map .waits),by simp [e_,l_],?_⟩,e_,l_⟩
    simp only [is,m_,o_,List.map_append,List.map_replicate]
    rw [List.zip_append (by simpa using len.symm)]
    refine before.append ?_
    have two := (objects_read (L := L) (M := M) (member := member) eager (0+q.objects.val.length)).append (members_read (0+q.objects.val.length+os.length) lazy)
    rw [List.append_nil,List.nil_append] at two
    rw [zip_same,show (alloc.vec.Vec.len o).val = 0+q.objects.val.length+os.length by simp [o_]]
    exact two
  unfold Queue.flush at run
  obtain ⟨b,h,run⟩ := bind_ok.mp run
  cases b with
  | false => exact batch run
  | true =>
    obtain ⟨b,k,run⟩ := bind_ok.mp run
    cases b with
    | false => exact batch run
    | true => cases same run; exact ⟨took,(empty h).mp rfl,(empty k).mp rfl⟩

/-- **An object is the next input.** -/
theorem object_exact (reads : Reads inst object member) {q q' : Queue E L O M} {p p' : P} {A e} (took : Took object member q A) (run : Queue.object inst q e p = ok (.Ok (),q',p')) :
    Took object member q' (A ++ [.object e]) := by
  have next : ∀ {q1 : Queue E L O M} {v}, Took object member q1 A → q1.lazy.val = [] → alloc.vec.Vec.push q1.eager e = ok v → Took object member {q1 with eager := v} (A ++ [.object e]) := by
    rintro q1 v ⟨len,A0,rfl,before⟩ none_ push
    exact ⟨len,A0,by simp [none_,pushed push],before⟩
  unfold Queue.object at run
  obtain ⟨b,h,run⟩ := bind_ok.mp run
  cases b with
  | true =>
    obtain ⟨v,push,run⟩ := bind_ok.mp run
    cases same run
    exact next took ((empty h).mp rfl) push
  | false =>
    obtain ⟨⟨r,q1,p1⟩,flush,run⟩ := bind_ok.mp run
    obtain ⟨cf,branch,run⟩ := bind_ok.mp run
    rcases branched.mp branch with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · obtain ⟨v,push,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨took,_,none_⟩ := flush_exact reads took flush
      exact next took none_ push
    · obtain ⟨_,bad,run⟩ := bind_ok.mp run
      cases same run
      exact (residual bad).elim

/-- **Members that something may need are the next inputs.** -/
theorem archive_exact {q q' : Queue E L O M} {A ls} (took : Took object member q A) (run : Queue.archive q ls = ok q') : Took object member q' (A ++ ls.val.map .waits) := by
  obtain ⟨len,A0,rfl,before⟩ := took
  unfold Queue.archive at run
  obtain ⟨⟨v,w⟩,append,run⟩ := bind_ok.mp run
  cases same run
  unfold alloc.vec.Vec.append at append
  split at append
  · cases same append
    exact ⟨len,A0,by simp,before⟩
  · exact absurd append (by simp)

/-- **A member that is read already is the next input.** -/
theorem member_exact (reads : Reads inst object member) {q q' : Queue E L O M} {p p' : P} {A m} (took : Took object member q A) (run : Queue.member inst q m p = ok (.Ok (),q',p')) :
    Took object member q' (A ++ [.member m]) := by
  unfold Queue.member at run
  obtain ⟨⟨r,q1,p1⟩,flush,run⟩ := bind_ok.mp run
  obtain ⟨cf,branch,run⟩ := bind_ok.mp run
  rcases branched.mp branch with ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  · obtain ⟨v,push,run⟩ := bind_ok.mp run
    obtain ⟨w,push',run⟩ := bind_ok.mp run
    cases same run
    obtain ⟨⟨len,A0,rfl,before⟩,none_,none'⟩ := flush_exact reads took flush
    refine ⟨by simp [pushed push,pushed push',len],A0 ++ [.member m],by simp [none_,none'],?_⟩
    simp only [pushed push,pushed push',List.map_append]
    rw [List.zip_append (by simpa using len.symm)]
    have := before.append (B := [.member m]) (.member .nil)
    simpa using this
  · obtain ⟨_,bad,run⟩ := bind_ok.mp run
    cases same run
    exact (residual bad).elim

/-- What the loop over the inputs does with the queue, whatever else it does. It stops at the first error. -/
inductive Fed (inst : Parse P E L O M X) : Queue E L O M → List (Arrival E L M) → Prop
  | new {q : Queue E L O M} (run : Queue.new E L O M = ok q) : Fed inst q []
  | object {q q' : Queue E L O M} {p p' : P} {A e} (fed : Fed inst q A) (run : Queue.object inst q e p = ok (.Ok (),q',p')) : Fed inst q' (A ++ [.object e])
  | archive {q q' : Queue E L O M} {A ls} (fed : Fed inst q A) (run : Queue.archive q ls = ok q') : Fed inst q' (A ++ ls.val.map .waits)
  | member {q q' : Queue E L O M} {p p' : P} {A m} (fed : Fed inst q A) (run : Queue.member inst q m p = ok (.Ok (),q',p')) : Fed inst q' (A ++ [.member m])
  | flush {q q' : Queue E L O M} {p p' : P} {A} (fed : Fed inst q A) (run : Queue.flush inst q p = ok (.Ok (),q',p')) : Fed inst q' A

theorem took (reads : Reads inst object member) {q : Queue E L O M} {A} (fed : Fed inst q A) : Took object member q A := by
  induction fed with
  | new run => cases same run; exact ⟨rfl,[],rfl,.nil⟩
  | object _ run ih => exact object_exact reads ih run
  | archive _ run ih => exact archive_exact ih run
  | member _ run ih => exact member_exact reads ih run
  | flush _ run ih => exact (flush_exact reads ih run).1

/-- **In the end, the queue has all inputs in their order,** and each member knows how many objects precede it. -/
theorem queue_exact (reads : Reads inst object member) {q q' : Queue E L O M} {p p' : P} {A os ms ps} (fed : Fed inst q A) (flush : Queue.flush inst q p = ok (.Ok (),q',p'))
    (finish : Queue.finish q' = ok (os,ms,ps)) : ps.val.length = ms.val.length ∧ Read object member A 0 os.val (ms.val.zip (ps.val.map (·.val))) := by
  obtain ⟨⟨len,A0,rfl,before⟩,none_,none'⟩ := flush_exact reads (took reads fed) flush
  unfold Queue.finish at finish
  cases same finish
  exact ⟨len,by simpa [none_,none'] using before⟩

#print axioms flush_exact
#print axioms object_exact
#print axioms member_exact
#print axioms queue_exact
end WasmQueue
