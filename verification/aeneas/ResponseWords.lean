import ResponseSteps
import Straight

/-! Reading one word of a response file with the shipped loops, and reading back every word that the shipped
writer makes. `posixText` and `windowsText` are the two grammars on lists of bytes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_response_bytes bald_response_bytes.quoting
namespace CliResponse.Extracted
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Octets := List Std.U8

/-- The text of a POSIX word that starts inside `q`, and how many bytes it spans. An unquoted separator ends it. -/
def posixText (gnu : Bool) (q : Quote) : Octets → Octets × Nat
  | [] => ([],0)
  | b :: rest =>
    let step := parseStep gnu q b rest.head?
    if step.1.consumed.val = 0 then ([],0)
    else
      let more := posixText gnu step.2 (rest.drop (step.1.consumed.val - 1))
      (step.1.literal.toList ++ more.1,step.1.consumed.val + more.2)
termination_by bytes => bytes.length
decreasing_by simp

/-- The same for a Windows word, after `n` backslashes that are still to be read as such or as escapes. -/
def windowsText : Bool → Nat → Octets → Octets × Nat
  | _, n, [] => (List.replicate n 92#u8,n)
  | quoted, n, b :: rest =>
    if b = 92#u8 then windowsText quoted (n + 1) rest
    else if b = 34#u8 then
      if n % 2 = 1 then
        let more := windowsText quoted 0 rest
        (List.replicate (n / 2) 92#u8 ++ 34#u8 :: more.1,n + 1 + more.2)
      else if quoted ∧ rest.head? = some 34#u8 then
        let more := windowsText true 0 rest.tail
        (List.replicate (n / 2) 92#u8 ++ 34#u8 :: more.1,n + 2 + more.2)
      else
        let more := windowsText (!quoted) 0 rest
        (List.replicate (n / 2) 92#u8 ++ more.1,n + 1 + more.2)
    else if !quoted && windowsSpace b.val then (List.replicate n 92#u8,n)
    else
      let more := windowsText quoted 0 rest
      (List.replicate n 92#u8 ++ b :: more.1,n + 1 + more.2)
termination_by _ _ bytes => bytes.length
decreasing_by all_goals simp

/-- What the writer puts between the quotes. -/
def posixBody (word : Octets) : Octets := word.flatMap fun b => if b = 92#u8 ∨ b = 34#u8 then [92#u8,b] else [b]

def windowsBody (n : Nat) : Octets → Octets
  | [] => List.replicate (2 * n) 92#u8
  | b :: rest =>
    if b = 92#u8 then windowsBody (n + 1) rest
    else List.replicate (if b = 34#u8 then 2 * n + 1 else n) 92#u8 ++ b :: windowsBody 0 rest

def body (windows : Bool) (word : Octets) := if windows then windowsBody 0 word else posixBody word

/-- One argument in a response file. -/
def frame (windows : Bool) (word : Octets) := 34#u8 :: body windows word ++ [34#u8,10#u8]

theorem posixText_quoted (gnu : Bool) (word rest : Octets) :
    posixText gnu .Double (posixBody word ++ 34#u8 :: 10#u8 :: rest) = (word,(posixBody word).length + 1) := by
  induction word with
  | nil =>
    have stop : posixText gnu .Unquoted (10#u8 :: rest) = ([],0) := by
      rw [posixText.eq_def]; cases gnu <;> simp [parseStep,byteKind]
    simp only [posixBody,List.flatMap_nil,List.nil_append]
    rw [posixText.eq_def]
    simp [parseStep,byteKind,stop]
  | cons b word ih =>
    simp only [posixBody,List.flatMap_cons] at ih ⊢
    rw [posixText.eq_def]
    by_cases special : b = 92#u8 ∨ b = 34#u8
    · rw [ite_eq_left special]
      rcases special with rfl | rfl <;> cases gnu <;> simp [parseStep,byteKind,escape,ih] <;> omega
    · rw [ite_eq_right special]
      have a : b ≠ 92#u8 := fun h => special (.inl h)
      have c : b ≠ 34#u8 := fun h => special (.inr h)
      have step (next : Option Std.U8) : parseStep gnu .Double b next = (⟨1#usize,some b⟩,.Double) := by
        unfold parseStep
        cases byteKind gnu b.val <;> simp [a,c]
      simp [step,ih]
      omega

theorem windowsText_run (quoted : Bool) (n k : Nat) (rest : Octets) :
    windowsText quoted k (List.replicate n 92#u8 ++ rest) = windowsText quoted (k + n) rest := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,windowsText.eq_def]
    simp only [↓reduceIte,ih]
    rw [show k + 1 + n = k + (n + 1) by omega]

theorem windowsText_quoted (word rest : Octets) (n : Nat) :
    windowsText true 0 (windowsBody n word ++ 34#u8 :: 10#u8 :: rest) =
      (List.replicate n 92#u8 ++ word,(windowsBody n word).length + 1) := by
  have quote : (34#u8 : Std.U8) ≠ 92#u8 := by decide
  induction word generalizing n with
  | nil =>
    have stop : windowsText false 0 (10#u8 :: rest) = ([],0) := by
      rw [windowsText.eq_def]; simp [windowsSpace]
    rw [windowsBody,windowsText_run,windowsText.eq_def]
    simp [quote,stop,show 2 * n / 2 = n by omega]
  | cons b word ih =>
    rw [windowsBody]
    split
    · rename_i h
      subst h
      rw [ih]
      simp [List.replicate_succ']
    · rename_i h
      rw [List.append_assoc,List.cons_append,windowsText_run,windowsText.eq_def]
      by_cases q : b = 34#u8
      · subst q
        simp [quote,show (2 * n + 1) % 2 = 1 by omega,show (2 * n + 1) / 2 = n by omega,ih]
        omega
      · simp [h,q,ih]
        omega

/-! The shipped loops. -/

theorem turn {A B : Type} {f : A → Result (ControlFlow A B)} {a b : A} (step : f a = ok (cont b)) :
    loop f a = loop f b := by rw [loop.eq_def,step]; simp only [bind_ok]

theorem leave {A B : Type} {f : A → Result (ControlFlow A B)} {a : A} {b : B} (step : f a = ok (done b)) :
    loop f a = ok b := by rw [loop.eq_def,step]; simp only [bind_ok]

private theorem fetch (s : Slice Std.U8) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s i = ok (s.val.drop i.val).head? := by
  rw [List.head?_drop]
  simp [core.slice.Slice.get]

private theorem cloned (o : Option Std.U8) : core.option.Option.copied core.marker.CopyU8 o = ok o := by
  cases o <;> rfl

theorem parseStep_width (gnu : Bool) (q : Quote) (b : Std.U8) (next : Option Std.U8) :
    (parseStep gnu q b next).1.consumed.val ≤ 1 + next.toList.length := by
  unfold parseStep
  cases byteKind gnu b.val <;> cases q <;> simp only [] <;> repeat' split
  all_goals first
    | simp; done
    | (unfold escape; cases next <;> simp only [] <;> repeat' split
       all_goals simp)

theorem posix_loop (gnu : Bool) (bytes : Slice Std.U8) (i : Std.Usize) (out : alloc.vec.Vec Std.U8) (q : Quote)
    (inside : i.val ≤ bytes.val.length) (room : out.val.length + (bytes.val.length - i.val) ≤ Std.Usize.max) :
    ∃ stop v, posix_tail_loop gnu i bytes out q = ok (stop,v) ∧
      v.val = out.val ++ (posixText gnu q (bytes.val.drop i.val)).1 ∧
      stop.val = i.val + (posixText gnu q (bytes.val.drop i.val)).2 := by
  have limit := bytes.property
  induction n : bytes.val.length - i.val using Nat.strongRecOn generalizing i out q with
  | _ n ih =>
    cases tail : bytes.val.drop i.val with
    | nil =>
      refine ⟨i,out,leave ?_,by simp [posixText],by simp [posixText]⟩
      simp only [posix_tail_loop.body,fetch,tail,List.head?_nil,bind_ok]
    | cons b rest =>
      have long := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at long
      obtain ⟨j,add,addw,jv⟩ := Straight.plusSize i 1#usize (by simpa using (by omega : i.val + 1 ≤ Std.Usize.max))
      have jv : j.val = i.val + 1 := by simpa using jv
      have after : bytes.val.drop j.val = rest := by rw [jv,← List.drop_drop,tail]; rfl
      have look : (posix_tail.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU8 gnu).call_once (bytes,i) () = ok rest.head? := by
        change (posix_tail.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU8.call_once gnu (bytes,i) ()) = _
        unfold posix_tail.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU8.call_once
        simp only [uncurry,add,addw,lift,bind_ok,fetch,after,cloned]
      have wide := parseStep_width gnu q b rest.head?
      have short : rest.head?.toList.length ≤ rest.length := by cases rest <;> simp
      have step := posix (posix_tail.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU8 gnu) (bytes,i) gnu q b _ look
      rw [posixText]
      generalize parseStep gnu q b rest.head? = made at wide step ⊢
      obtain ⟨⟨width,literal⟩,next⟩ := made
      simp only at wide ⊢
      by_cases zero : width = 0#usize
      · subst zero
        refine ⟨i,out,leave ?_,by simp,by simp⟩
        simp only [posix_tail_loop.body,fetch,tail,List.head?_cons,bind_ok,step,uncurry,ite_true]
      · have wide_ : width.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
        rw [ite_eq_right wide_]
        obtain ⟨k,sum,sumw,kv⟩ := Straight.plusSize i width (by omega)
        obtain ⟨v,write,vv⟩ : ∃ v : alloc.vec.Vec Std.U8, (match literal with | none => ok out | some b => alloc.vec.Vec.push out b) = ok v ∧
            v.val = out.val ++ literal.toList := by
          cases literal with
          | none => exact ⟨out,rfl,by simp⟩
          | some b =>
            obtain ⟨v,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec out b (by omega))
            exact ⟨v,run,by rw [is]; rfl⟩
        have few : literal.toList.length ≤ 1 := by cases literal <;> simp
        have rest_eq : bytes.val.drop k.val = rest.drop (width.val - 1) := by
          rw [← after,List.drop_drop,jv,kv]; congr 1; omega
        obtain ⟨stop,w,run,wv,sv⟩ := ih (bytes.val.length - k.val) (by omega) k v next (by omega)
          (by rw [vv,List.length_append]; omega) rfl
        rw [rest_eq] at wv sv
        refine ⟨stop,w,?_,by rw [wv,vv,List.append_assoc],by rw [sv,kv]; omega⟩
        refine (turn ?_).trans run
        cases literal <;> simp only [] at write
        · have same : out = v := by simpa using write
          subst same
          simp only [posix_tail_loop.body,fetch,tail,List.head?_cons,bind_ok,step,uncurry,zero,ite_false,sum,sumw,lift]
        · simp only [posix_tail_loop.body,fetch,tail,List.head?_cons,bind_ok,step,uncurry,zero,ite_false,write,sum,sumw,lift]

theorem at_index (s : Slice Std.U8) (i : Std.Usize) (b : Std.U8) (rest : Octets) (tail : s.val.drop i.val = b :: rest) :
    Slice.index_usize s i = ok b := by
  have h := congrArg List.head? tail
  rw [List.head?_drop,List.head?_cons] at h
  simp [Slice.index_usize,h]

/-- The run of backslashes from `i` on. -/
private theorem skipped (bytes : Slice Std.U8) (i : Std.Usize) (inside : i.val ≤ bytes.val.length) :
    ∃ (j : Std.Usize) (rest : Octets), skip_backslashes_loop bytes i = ok j ∧ i.val ≤ j.val ∧ bytes.val.drop j.val = rest ∧
      bytes.val.drop i.val = List.replicate (j.val - i.val) 92#u8 ++ rest ∧ rest.head? ≠ some 92#u8 := by
  have limit := bytes.property
  induction n : bytes.val.length - i.val using Nat.strongRecOn generalizing i with
  | _ n ih =>
    cases tail : bytes.val.drop i.val with
    | nil =>
      have full : ¬ i < Slice.len bytes := by
        have := congrArg List.length tail
        rw [List.length_drop,List.length_nil] at this
        have l : (Slice.len bytes).val = bytes.val.length := rfl
        rw [UScalar.lt_equiv,l]; omega
      refine ⟨i,[],leave ?_,Nat.le_refl _,tail,by simp,by simp⟩
      simp only [skip_backslashes_loop.body,full,ite_false]
    | cons b rest =>
      have long := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at long
      have more : i < Slice.len bytes := by
        have l : (Slice.len bytes).val = bytes.val.length := rfl
        rw [UScalar.lt_equiv,l]; omega
      have read := at_index bytes i b rest tail
      by_cases slash : b = 92#u8
      · obtain ⟨k,add,addw,kv⟩ := Straight.plusSize i 1#usize (by simpa using (by omega : i.val + 1 ≤ Std.Usize.max))
        have kv : k.val = i.val + 1 := by simpa using kv
        have next : bytes.val.drop k.val = rest := by rw [kv,← List.drop_drop,tail]; rfl
        obtain ⟨j,left,run,le,at_j,split,ends⟩ := ih (bytes.val.length - k.val) (by omega) k (by omega) rfl
        refine ⟨j,left,(turn ?_).trans run,by omega,at_j,?_,ends⟩
        · simp only [skip_backslashes_loop.body,more,ite_true,read,bind_ok,slash,add,addw,lift]
        · rw [next] at split
          rw [split,slash,show j.val - i.val = j.val - k.val + 1 by omega,List.replicate_succ,List.cons_append]
      · refine ⟨i,b :: rest,leave ?_,Nat.le_refl _,tail,by simp,by simpa using slash⟩
        simp only [skip_backslashes_loop.body,more,ite_true,read,bind_ok,slash,ite_false]

theorem pasted (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val := by
  exact Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)

private theorem windowsText_cons (quoted : Bool) (n : Nat) (rest : Octets) (stop : ∀ b ∈ rest.head?, b ≠ 92#u8) :
    windowsText quoted n rest = match rest with
      | [] => (List.replicate n 92#u8,n)
      | b :: rest =>
        if b = 34#u8 then
          let step := windowsQuote quoted (decide (rest.head? = some 34#u8)) n
          let more := windowsText step.2 0 (rest.drop (step.1.consumed.val - 1))
          (List.replicate (n / 2) 92#u8 ++ step.1.literal.toList ++ more.1,n + step.1.consumed.val + more.2)
        else if !quoted && windowsSpace b.val then (List.replicate n 92#u8,n)
        else
          let more := windowsText quoted 0 rest
          (List.replicate n 92#u8 ++ b :: more.1,n + 1 + more.2) := by
  rw [windowsText.eq_def]
  cases rest with
  | nil => rfl
  | cons b rest =>
    have other : b ≠ 92#u8 := stop b (by simp)
    simp only [other,ite_false]
    split
    · unfold windowsQuote
      by_cases odd : n % 2 = 1
      · simp [odd]
      · cases quoted <;> by_cases pair : rest.head? = some 34#u8 <;> simp [odd,pair]
    · rfl

private theorem windows_body (bytes : Slice Std.U8) (i j n keep width : Std.Usize) (out : alloc.vec.Vec Std.U8) (quoted after : Bool)
    (rest : Octets) (literal : Option Std.U8) (small : bytes.val.length < Std.Usize.max) (more : i.val < bytes.val.length)
    (run : skip_backslashes_loop bytes i = ok j) (le : i.val ≤ j.val) (at_j : bytes.val.drop j.val = rest)
    (split : bytes.val.drop i.val = List.replicate (j.val - i.val) 92#u8 ++ rest) (nv : n.val = j.val - i.val)
    (step : windows_step quoted n rest.head? (decide (rest.tail.head? = some 34#u8)) = ok ((keep,⟨width,literal⟩),after))
    (kept : keep.val ≤ n.val) (few : width.val ≤ rest.length)
    (room : out.val.length + keep.val + literal.toList.length ≤ Std.Usize.max) :
    ∃ (v : alloc.vec.Vec Std.U8) (k : Std.Usize), v.val = out.val ++ List.replicate keep.val 92#u8 ++ literal.toList ∧ k.val = j.val + width.val ∧
      windows_tail_loop.body bytes out quoted i = if width = 0#usize then ok (done (k,v)) else ok (cont (v,after,k)) := by
  have l : (Slice.len bytes).val = bytes.val.length := rfl
  have go : i < Slice.len bytes := by rw [UScalar.lt_equiv,l]; exact more
  have long := congrArg List.length split
  have left := congrArg List.length at_j
  simp only [List.length_append,List.length_replicate,List.length_drop] at long left
  obtain ⟨m,sub,subw,mv⟩ := Straight.minusSize j i le
  obtain rfl : m = n := UScalar.eq_of_val_eq (by rw [mv,nv])
  obtain ⟨j',add,addw,jv⟩ := Straight.plusSize j 1#usize (by simpa using (by omega : j.val + 1 ≤ Std.Usize.max))
  have jv : j'.val = j.val + 1 := by simpa using jv
  have next : (bytes.val.drop j'.val).head? = rest.tail.head? := by rw [jv,← List.drop_drop,at_j,List.drop_one]
  have pair : core.option.PartialEqOption.eq core.cmp.PartialEqU8 rest.tail.head? (some 34#u8) = ok (decide (rest.tail.head? = some 34#u8)) := by
    cases rest.tail.head? <;> simp [core.option.PartialEqOption.eq]
  obtain ⟨e,sum,sumw,ev⟩ := Straight.plusSize i keep (by omega)
  obtain ⟨s,cut,sv,-⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i,e⟩ bytes
    (by scalar_tac) (by scalar_tac))
  have sv : s.val = List.replicate keep.val 92#u8 := by
    rw [sv,List.slice]
    simp only [ev,Nat.add_sub_cancel_left,split]
    rw [List.take_append_of_le_length (by simp; omega),List.take_replicate,Nat.min_eq_left (by omega)]
  obtain ⟨u,paste,uv⟩ := pasted out s (by rw [sv]; simp; omega)
  obtain ⟨k,past,pastw,kv⟩ := Straight.plusSize j width (by omega)
  cases literal with
  | none =>
    refine ⟨u,k,by simp [uv,sv],kv,?_⟩
    simp only [windows_tail_loop.body,go,ite_true,skip_backslashes,run,bind_ok,sub,subw,lift,fetch,at_j,cloned,add,addw,next,pair,step,
      uncurry,sum,sumw,core.slice.index.Slice.index,cut,paste,past,pastw]
  | some b =>
    obtain ⟨w,write,wv⟩ := Straight.result (alloc.vec.Vec.push_spec u b (by rw [uv,sv]; simp at room ⊢; omega))
    refine ⟨w,k,by simp [wv,uv,sv],kv,?_⟩
    simp only [windows_tail_loop.body,go,ite_true,skip_backslashes,run,bind_ok,sub,subw,lift,fetch,at_j,cloned,add,addw,next,pair,step,
      uncurry,sum,sumw,core.slice.index.Slice.index,cut,paste,past,pastw,write]

theorem windows_loop (bytes : Slice Std.U8) (i : Std.Usize) (out : alloc.vec.Vec Std.U8) (quoted : Bool)
    (small : bytes.val.length < Std.Usize.max) (inside : i.val ≤ bytes.val.length)
    (room : out.val.length + (bytes.val.length - i.val) ≤ Std.Usize.max) :
    ∃ stop v, windows_tail_loop bytes out quoted i = ok (stop,v) ∧
      v.val = out.val ++ (windowsText quoted 0 (bytes.val.drop i.val)).1 ∧
      stop.val = i.val + (windowsText quoted 0 (bytes.val.drop i.val)).2 := by
  induction n : bytes.val.length - i.val using Nat.strongRecOn generalizing i out quoted with
  | _ n ih =>
    have l : (Slice.len bytes).val = bytes.val.length := rfl
    by_cases more : i.val < bytes.val.length
    swap
    · have none_ : bytes.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      have no : ¬ i < Slice.len bytes := by rw [UScalar.lt_equiv,l]; exact more
      refine ⟨i,out,leave ?_,by simp [none_,windowsText],by simp [none_,windowsText]⟩
      simp only [windows_tail_loop.body,no,ite_false]
    obtain ⟨j,rest,run,le,at_j,split,ends⟩ := skipped bytes i inside
    have long := congrArg List.length split
    have left := congrArg List.length at_j
    simp only [List.length_append,List.length_replicate,List.length_drop] at long left
    obtain ⟨m,-,-,mv⟩ := Straight.minusSize j i le
    have text : windowsText quoted 0 (bytes.val.drop i.val) = windowsText quoted m.val rest := by
      rw [split,windowsText_run,mv,Nat.zero_add]
    rw [text,windowsText_cons quoted m.val rest (by intro b h c; subst c; exact ends h)]
    -- The loop goes on with `after` at `k`, after a step that read something.
    have onward (k : Std.Usize) (v : alloc.vec.Vec Std.U8) (after : Bool) (tail : Octets)
        (step : windows_tail_loop.body bytes out quoted i = ok (cont (v,after,k))) (kv : i.val < k.val)
        (at_k : bytes.val.drop k.val = tail) (fits : k.val ≤ bytes.val.length)
        (room : v.val.length + (bytes.val.length - k.val) ≤ Std.Usize.max) :
        ∃ stop w, windows_tail_loop bytes out quoted i = ok (stop,w) ∧
          w.val = v.val ++ (windowsText after 0 tail).1 ∧ stop.val = k.val + (windowsText after 0 tail).2 := by
      obtain ⟨stop,w,go,wv,sv⟩ := ih (bytes.val.length - k.val) (by omega) k v after fits room rfl
      rw [at_k] at wv sv
      exact ⟨stop,w,(turn step).trans go,wv,sv⟩
    cases rest with
    | nil =>
      obtain ⟨v,k,vv,kv,step⟩ := windows_body bytes i j m m 0#usize out quoted quoted [] none small more run le at_j split mv
        (windows_eof quoted _ m) (Nat.le_refl _) (by simp) (by simp; omega)
      refine ⟨k,v,leave ?_,by simp [vv],by simp at kv ⊢; omega⟩
      rw [ite_eq_left rfl] at step
      exact step
    | cons b rest =>
      simp only [List.length_cons] at long left
      by_cases quote : b = 34#u8
      · subst quote
        obtain ⟨half,hv,step⟩ := quoted_step quoted (decide (rest.head? = some 34#u8)) m
        simp only [ite_true]
        have width : (windowsQuote quoted (decide (rest.head? = some 34#u8)) m.val).1.consumed.val ≤ 1 + rest.length ∧
            1 ≤ (windowsQuote quoted (decide (rest.head? = some 34#u8)) m.val).1.consumed.val := by
          unfold windowsQuote
          split
          · simp
          · split
            · rename_i h
              cases rest <;> simp at h ⊢
              omega
            · simp
        have few : (windowsQuote quoted (decide (rest.head? = some 34#u8)) m.val).1.literal.toList.length ≤ 1 := by
          cases (windowsQuote quoted (decide (rest.head? = some 34#u8)) m.val).1.literal <;> simp
        generalize windowsQuote quoted (decide (rest.head? = some 34#u8)) m.val = made at step width few ⊢
        obtain ⟨⟨width_,literal⟩,after⟩ := made
        simp only at step width few ⊢
        obtain ⟨v,k,vv,kv,step⟩ := windows_body bytes i j m half width_ out quoted after (34#u8 :: rest) literal small more run le at_j split mv
          step (by omega) (by simp; omega) (by omega)
        rw [ite_eq_right (fun h => by subst h; simp at width)] at step
        have size := congrArg List.length vv
        simp only [List.length_append,List.length_replicate] at size
        obtain ⟨stop,w,go,wv,sv⟩ := onward k v after (rest.drop (width_.val - 1)) step (by omega)
          (by rw [kv,← List.drop_drop,at_j,show width_.val = width_.val - 1 + 1 by omega,List.drop_succ_cons]; simp) (by omega) (by omega)
        exact ⟨stop,w,go,by simp [wv,vv,hv],by rw [sv,kv]; omega⟩
      · have step := windows_other quoted (decide (rest.head? = some 34#u8)) m b quote
        simp only [quote,ite_false]
        by_cases blank : (!quoted && windowsSpace b.val) = true
        · rw [ite_eq_left blank] at step ⊢
          obtain ⟨v,k,vv,kv,step⟩ := windows_body bytes i j m m 0#usize out quoted quoted (b :: rest) none small more run le at_j split mv
            step (Nat.le_refl _) (by simp) (by simp; omega)
          rw [ite_eq_left rfl] at step
          exact ⟨k,v,leave step,by simp [vv],by simp at kv ⊢; omega⟩
        · rw [ite_eq_right blank] at step ⊢
          obtain ⟨v,k,vv,kv,step⟩ := windows_body bytes i j m m 1#usize out quoted quoted (b :: rest) (some b) small more run le at_j split mv
            step (Nat.le_refl _) (by simp) (by simp; omega)
          rw [ite_eq_right (by decide)] at step
          have kv : k.val = j.val + 1 := by simpa using kv
          have size := congrArg List.length vv
          simp at size
          obtain ⟨stop,w,go,wv,sv⟩ := onward k v quoted rest step (by omega) (by rw [kv,← List.drop_drop,at_j]; rfl) (by omega) (by omega)
          exact ⟨stop,w,go,by simp [wv,vv],by rw [sv,kv]; omega⟩

end CliResponse.Extracted

open CliResponse.Extracted
#print axioms posix_loop
#print axioms windows_loop
