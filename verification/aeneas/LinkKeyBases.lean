import LinkKeyPrefix

/-! Checked shard numbering either returns the exact number of global
slots or reports overflow. In both cases every written base is the
sum of all earlier keyed and unkeyed counts. -/
open Aeneas Aeneas.Std Result ControlFlow KeyPrefix
namespace LinkReference.Keys
set_option maxHeartbeats 5000000
variable {α : Type}

structure Recorded (ns : List (Counts α)) (bs out : Bases) (i : Nat) : Prop where
  length : out.val.length = bs.val.length
  get : ∀ j, j < bs.val.length → out.val[j]? =
    if j < i ∨ 2^32 ≤ before ns j then bs.val[j]? else some (narrow (before ns j))

private theorem store_base {ns : List (Counts α)} {bs out : Bases}
    {i : Std.Usize} (room : i.val < bs.val.length) {total : Std.U32}
    (eq : total.val = before ns i.val)
    (tail : Recorded ns (bs.set i total) out (i.val+1)) :
    Recorded ns bs out i.val := by
  refine ⟨by simpa using tail.length, ?_⟩
  intro j lt
  rw [tail.get j (by simpa using lt)]
  by_cases same : i.val = j
  · subst j
    have fit : before ns i.val < 2^32 := by rw [← eq]; scalar_tac
    have val : total = narrow (before ns i.val) :=
      UScalar.eq_of_val_eq (eq.trans (narrow_val fit).symm)
    simp [room,← val]
    exact fun over => False.elim (Nat.not_le_of_gt fit over)
  · have iff : j < i.val + 1 ↔ j < i.val := by omega
    simp [iff,same]

private theorem bases_loop (ns : Slice (Counts α))
    (i : Std.Usize) (n : Nat) (count : i.val + n = ns.val.length)
    (total : Std.U32) (eq : total.val = before ns.val i.val)
    (bs : Bases) (len : bs.val.length = ns.val.length) :
    ∃ out, global_bases_loop ns bs total i = ok (checked (sum ns.val),out) ∧
      Recorded ns.val bs out i.val := by
  induction n generalizing i total bs with
  | zero =>
    have last : i.val = ns.val.length := by omega
    rw [last,complete_sum] at eq
    have fit : sum ns.val < 2^32 := by rw [← eq]; scalar_tac
    have val : total = narrow (sum ns.val) :=
      UScalar.eq_of_val_eq (eq.trans (narrow_val fit).symm)
    refine ⟨bs,?_,rfl,fun j lt => by simp [show j < i.val by omega]⟩
    unfold global_bases_loop
    rw [loop.eq_1]
    simp [global_bases_loop.body,last,checked,val]
    exact fit
  | succ n ih =>
    have inside : i.val < ns.val.length := by omega
    have room : i.val < bs.val.length := by omega
    obtain ⟨j,inc,hj⟩ := following i (inside.trans_le ns.property)
    have step := push ns bs total inside room inc eq
    by_cases fit : before ns.val (i.val+1) < 2^32
    · obtain ⟨out,tail,record⟩ := ih j (by omega) (narrow (before ns.val (i.val+1)))
        (by rw [hj,narrow_val fit]) (bs.set i total) (by simpa using len)
      rw [hj] at record
      refine ⟨out,?_,store_base room eq record⟩
      unfold global_bases_loop
      rw [loop.eq_1]
      rw [checked,ite_eq_left fit] at step
      simp only [step,bind_ok]
      exact tail
    · have over : 2^32 ≤ sum ns.val := by
        rw [← complete_sum]
        exact (Nat.le_of_not_gt fit).trans (before_le ns.val inside)
      refine ⟨bs.set i total,?_,store_base room eq ⟨rfl,?_⟩⟩
      · unfold global_bases_loop
        rw [loop.eq_1]
        rw [checked,ite_eq_right fit] at step
        simp [step,checked]
        exact over
      · intro k _
        have prev : k < i.val + 1 ∨ 2^32 ≤ before ns.val k := by
          rcases Nat.lt_or_ge k (i.val+1) with lt | ge
          · exact .inl lt
          · exact .inr ((Nat.le_of_not_gt fit).trans (before_le _ ge))
        rw [ite_eq_left prev]

theorem before_end (ns : List (Counts α)) {i : Nat} (le : i ≤ ns.length) :
    before ns i ≤ sum ns := by
  rw [← complete_sum]
  exact before_le ns le

theorem separate {ns : List (Counts α)} {i j : Nat}
    (lt : i < j) (le : j ≤ ns.length) :
    before ns i + width ns[i] ≤ before ns j := by
  rw [← before_step (lt.trans_le le)]
  exact before_le ns lt

variable {ns : Slice (Counts α)} {bs : Bases}

theorem bases (len : bs.val.length = ns.val.length) :
    ∃ out, global_bases ns bs = ok (checked (sum ns.val),out) ∧
      Recorded ns.val bs out 0 :=
  bases_loop ns 0#usize ns.val.length (Nat.zero_add _) 0#u32
    (by simp [before,sum]) bs len

theorem bases_ok (len : bs.val.length = ns.val.length) (fit : sum ns.val < 2^32) :
    ∃ count out, global_bases ns bs = ok (some count,out) ∧
      count.val = sum ns.val ∧ out.val.length = ns.val.length ∧
      ∀ i, i < ns.val.length → (out.val[i]?.map UScalar.val) = some (before ns.val i) := by
  obtain ⟨out,call,record⟩ := bases len
  rw [checked,ite_eq_left fit] at call
  refine ⟨_,out,call,narrow_val fit,record.length.trans len,?_⟩
  intro i lt
  have small := Nat.lt_of_le_of_lt (before_end ns.val lt.le) fit
  rw [record.get i (by omega),ite_eq_right (by omega),Option.map_some,narrow_val small]

theorem bases_overflow (len : bs.val.length = ns.val.length) (over : 2^32 ≤ sum ns.val) :
    ∃ out, global_bases ns bs = ok (none,out) ∧ Recorded ns.val bs out 0 := by
  obtain ⟨out,call,record⟩ := bases len
  rw [checked,ite_eq_right (Nat.not_lt_of_ge over)] at call
  exact ⟨out,call,record⟩

end LinkReference.Keys
