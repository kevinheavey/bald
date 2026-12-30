import LeFields
import MachoLinkTablesUnwindPages
import MachoUnwindWrite

/-! What the writers of the unwind table append, as the reference's bytes,
and loops over a slice's items. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind_table
open MachoLink.Tables.Unwinding (Stored bytes bytes_cons)
namespace UnwindBytes

abbrev Item := UnwindEntry
abbrev Bytes := alloc.vec.Vec Std.U8

/-- Rust's bytes as the reference has them. -/
def raw (l : List Std.U8) : List UInt8 := l.map fun b => .ofBitVec b.bv

@[simp] theorem raw_append (l m : List Std.U8) : raw (l ++ m) = raw l ++ raw m := List.map_append

@[simp] theorem raw_length (l : List Std.U8) : (raw l).length = l.length := List.length_map _

abbrev le := MachoLink.Tables.le

theorem le_unsigned (l : List Std.U8) : raw l = le l.length (Stub.unsigned l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have small : b.val < 256 := b.hBounds
    have low : (b.val + 256 * Stub.unsigned l) % 256 = b.val := by omega
    have high : (b.val + 256 * Stub.unsigned l) / 256 = Stub.unsigned l := by omega
    simp only [raw,List.map_cons,List.length_cons,le,MachoLink.Tables.le,Stub.unsigned,low,high]
    refine congrArg₂ _ ?_ ih
    apply UInt8.toNat_inj.mp
    simp

theorem le_split (n m a b : Nat) (h : a < 256^n) : le (n+m) (a + 256^n * b) = le n a ++ le m b := by
  induction n generalizing a with
  | zero => simp at h; simp [h,le,MachoLink.Tables.le]
  | succ n ih =>
    have small : a / 256 < 256^n := by rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by omega)
    have low : (a + 256^(n+1) * b) % 256 = a % 256 := by
      rw [Nat.pow_succ,show 256^n * 256 * b = 256 * (256^n * b) by ring]; omega
    have high : (a + 256^(n+1) * b) / 256 = a / 256 + 256^n * b := by
      rw [Nat.pow_succ,show 256^n * 256 * b = 256 * (256^n * b) by ring]; omega
    rw [show n+1+m = (n+m)+1 by omega]
    simp only [le,MachoLink.Tables.le,low,high,List.cons_append] at ih ⊢
    rw [ih _ small]

theorem extend (out : Bytes) (s : Slice Std.U8) (h : out.val.length + s.val.length < 2^32) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s = ok r ∧ r.val = out.val ++ s.val := by
  have top : (2 ^ 32 - 1 : Nat) ≤ Std.Usize.max := by scalar_tac
  have room : out.length + s.length ≤ Std.Usize.max := by
    change out.val.length + s.val.length ≤ _; omega
  obtain ⟨c,run,same⟩ := Straight.result (List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) (by intro x _; rfl))
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left room]
  refine ⟨_,Straight.pass run _,?_⟩
  rw [alloc.vec.Vec.from_val,same.1]

/-- `w` appends the bytes `l`, if the table then stays below 4 GiB. -/
def Writes (w : Bytes → Result Bytes) (l : List UInt8) : Prop :=
  ∀ out, out.val.length + l.length < 2^32 → ∃ r, w out = ok r ∧ raw r.val = raw out.val ++ l

theorem Writes.length {r out : Bytes} {l : List UInt8} (h : raw r.val = raw out.val ++ l) :
    r.val.length = out.val.length + l.length := by
  have := congrArg List.length h
  simpa using this

theorem Writes.seq {w v : Bytes → Result Bytes} {l m : List UInt8} (hw : Writes w l) (hv : Writes v m) :
    Writes (fun out => w out >>= v) (l ++ m) := by
  intro out room
  rw [List.length_append] at room
  obtain ⟨r,run,is⟩ := hw out (by omega)
  obtain ⟨s,run',is'⟩ := hv r (by rw [Writes.length is]; omega)
  exact ⟨s,by simp only [run,run',bind_tc_ok],by rw [is',is,List.append_assoc]⟩

theorem Writes.of {w v : Bytes → Result Bytes} {l : List UInt8} (h : Writes v l) (same : ∀ out, w out = v out) :
    Writes w l := by
  rw [funext same]; exact h

theorem Writes.none : Writes ok [] := fun out _ => ⟨out,rfl,by simp⟩

private theorem half (v : Std.U16) : raw (Array.to_slice (core.num.U16.to_le_bytes v)).val = le 2 v.val := by
  have e : (Array.to_slice (core.num.U16.to_le_bytes v)).val = v.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.U16.to_le_bytes]
  have same : (v.bv.toLEBytes.map (@UScalar.mk .U8)).map Std.U8.bv = v.bv.toLEBytes := by
    rw [List.map_map]; exact List.map_id _
  rw [le_unsigned,e,← Stub.little,same,BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

private theorem full (v : Std.U64) : raw (Array.to_slice (core.num.U64.to_le_bytes v)).val = le 8 v.val := by
  have e : (Array.to_slice (core.num.U64.to_le_bytes v)).val = v.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp [Array.to_slice,core.num.U64.to_le_bytes]
  have same : (v.bv.toLEBytes.map (@UScalar.mk .U8)).map Std.U8.bv = v.bv.toLEBytes := by
    rw [List.map_map]; exact List.map_id _
  rw [le_unsigned,e,← Stub.little,same,BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

private theorem slice {s : Slice Std.U8} {n v : Nat} (h : raw s.val = le n v) :
    Writes (fun out => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) (le n v) := by
  intro out room
  rw [← h,raw_length] at room
  obtain ⟨r,run,is⟩ := extend out s room
  exact ⟨r,run,by rw [is,raw_append,h]⟩

theorem w16 (v : Std.U16) : Writes (write.w16 · v) (bytes [(2,v.val)]) := by
  have : bytes [(2,v.val)] = le 2 v.val := by simp [bytes]
  have run : (write.w16 · v) = fun out => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out
      (Array.to_slice (core.num.U16.to_le_bytes v)) := by
    funext out
    simp only [write.w16,lift,bind_ok]
  rw [this,run]; exact slice (half v)

theorem w32 (v : Std.U32) : Writes (write.w32 · v) (bytes [(4,v.val)]) := by
  have h : raw (LeFields.bytes v).val = le 4 v.val := by
    rw [le_unsigned,LeFields.bytes_length,LeFields.bytes_value]
  have : bytes [(4,v.val)] = le 4 v.val := by simp [bytes]
  have run : (write.w32 · v) = fun out => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (LeFields.bytes v) := by
    funext out
    simp only [write.w32,LeFields.bytes,lift,bind_ok]
  rw [this,run]; exact slice h

theorem pair (a b : Std.U32) : Writes (write.pair · a b) (bytes [(4,a.val),(4,b.val)]) := by
  have sa : a.val < 2^32 := a.hBounds
  have sb : b.val < 2^32 := b.hBounds
  let x : Std.U64 := core.convert.num.FromU64U32.from a ||| ⟨(core.convert.num.FromU64U32.from b).bv <<< 32⟩
  have value : x.val = a.val + 256^4 * b.val := by
    have shifted : (⟨(core.convert.num.FromU64U32.from b).bv <<< 32⟩ : Std.U64).val = b.val * 2^32 := by
      change BitVec.toNat _ = _
      rw [BitVec.toNat_shiftLeft]
      change ((core.convert.num.FromU64U32.from b).val <<< 32) % 2 ^ 64 = _
      have : (core.convert.num.FromU64U32.from b).val = b.val := by simp
      rw [this,Nat.shiftLeft_eq]; omega
    have wide : (core.convert.num.FromU64U32.from a).val = a.val := by simp
    rw [UScalar.val_or,wide,shifted,Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt sa]
    omega
  have h : raw (Array.to_slice (core.num.U64.to_le_bytes x)).val = le 4 a.val ++ le 4 b.val := by
    rw [full,value,← le_split 4 4 _ _ (by omega)]
  have run : ∀ out, write.pair out a b = alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out
      (Array.to_slice (core.num.U64.to_le_bytes x)) := by
    intro out
    unfold write.pair
    straight [lift]
  intro out room
  dsimp only
  rw [run]
  have e : bytes [(4,a.val),(4,b.val)] = raw (Array.to_slice (core.num.U64.to_le_bytes x)).val := by
    rw [h]; simp [bytes]
  rw [e] at room ⊢
  rw [raw_length] at room
  obtain ⟨r,run,is⟩ := extend out _ room
  exact ⟨r,run,by rw [is,raw_append]⟩

/-- The two spellings of a step that a `do` block can have. -/
theorem step_eq {A B : Type} (x : Result A) (f : A → Result B) : (x >>= f) = Std.bind x f := rfl

theorem plus16 (x y : Std.U16) (h : x.val + y.val < 2^16) : ∃ z, x + y = ok z ∧
    Std.U16.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have h : x.val + y.val ≤ UScalar.max .U16 := by scalar_tac
  obtain ⟨z,run,v⟩ := Straight.result (UScalar.add_spec h)
  have same := (Straight.add x y h).symm.trans run
  refine ⟨z,run,?_,v⟩
  simp only [ok.injEq] at same
  exact same

theorem times16 (x y : Std.U16) (h : x.val * y.val < 2^16) : ∃ z, x * y = ok z ∧
    Std.U16.wrapping_mul x y = z ∧ z.val = x.val * y.val := by
  have h : x.val * y.val ≤ UScalar.max .U16 := by scalar_tac
  obtain ⟨z,run,v⟩ := Straight.result (UScalar.mul_spec h)
  have same := (Straight.mul x y h).symm.trans run
  refine ⟨z,run,?_,v⟩
  simp only [ok.injEq] at same
  exact same

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-! Loops -/

abbrev Iter := core.slice.iter.Iter

/-- The items that an iterator still has. -/
def left {T : Type} (it : Iter T) : List T := it.slice.val.drop it.i

theorem next_none {T : Type} {it : Iter T} (h : left it = []) :
    core.slice.iter.IteratorSliceIter.next it = ok (none,it) := by
  have : ¬ it.i < it.slice.len := by
    have : it.slice.val.length ≤ it.i := List.drop_eq_nil_iff.mp h
    simp only [Slice.len]; scalar_tac
  simp only [core.slice.iter.IteratorSliceIter.next,this,_root_.dite_false]

theorem next_some {T : Type} {it : Iter T} {x : T} {xs : List T} (h : left it = x :: xs) :
    ∃ t, core.slice.iter.IteratorSliceIter.next it = ok (some x,t) ∧ left t = xs := by
  have small : it.i < it.slice.val.length := by
    by_contra n
    rw [left,List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  have bound : it.i < it.slice.len := by simp only [Slice.len]; scalar_tac
  rw [left,List.drop_eq_getElem_cons small,List.cons.injEq] at h
  refine ⟨{it with i := it.i+1},?_,h.2⟩
  simp only [core.slice.iter.IteratorSliceIter.next,bound,_root_.dite_true]
  rw [← h.1]; rfl

/-- A loop over a slice keeps `I`, which speaks about the items that are
left, until it ends early or runs out of them. -/
theorem each {T S R : Type} {body : Iter T × S → Result (ControlFlow (Iter T × S) R)}
    (I : List T → S → Prop) (Q : R → Prop)
    (stop : ∀ it s, core.slice.iter.IteratorSliceIter.next it = ok (none,it) → I [] s →
      ∃ r, body (it,s) = ok (done r) ∧ Q r)
    (step : ∀ it t x xs s, core.slice.iter.IteratorSliceIter.next it = ok (some x,t) → I (x :: xs) s →
      (∃ r, body (it,s) = ok (done r) ∧ Q r) ∨ ∃ s', body (it,s) = ok (cont (t,s')) ∧ I xs s') :
    ∀ (xs : List T) (it : Iter T) (s : S), left it = xs → I xs s → ∃ r, loop body (it,s) = ok r ∧ Q r
  | [], it, s, l, h => by
    obtain ⟨r,run,q⟩ := stop it s (next_none l) h
    exact ⟨r,by rw [loop.eq_def,run]; simp,q⟩
  | x :: xs, it, s, l, h => by
    obtain ⟨t,run,rest⟩ := next_some l
    rcases step it t x xs s run h with ⟨r,run,q⟩ | ⟨s',run,h⟩
    · exact ⟨r,by rw [loop.eq_def,run]; simp,q⟩
    · obtain ⟨r,run',q⟩ := each I Q stop step xs t s' rest h
      exact ⟨r,by rw [loop.eq_def,run]; simpa using run',q⟩

/-- A loop that writes each item. -/
theorem writes_each {T : Type} {body : Iter T × Bytes → Result (ControlFlow (Iter T × Bytes) Bytes)}
    {w : T → Bytes → Result Bytes} {f : T → List UInt8} (hw : ∀ x, Writes (w x) (f x))
    (stop : ∀ it out, core.slice.iter.IteratorSliceIter.next it = ok (none,it) → body (it,out) = ok (done out))
    (step : ∀ it t x out, core.slice.iter.IteratorSliceIter.next it = ok (some x,t) →
      body (it,out) = w x out >>= fun out => ok (cont (t,out)))
    (s : Slice T) : Writes (fun out => loop body (⟨s,0⟩,out)) (s.val.flatMap f) := by
  intro out room
  refine each (fun xs (o : Bytes) => raw o.val ++ xs.flatMap f = raw out.val ++ s.val.flatMap f)
    (fun r : Bytes => raw r.val = raw out.val ++ s.val.flatMap f) ?_ ?_ s.val _ out rfl rfl
  · intro it o run h
    exact ⟨o,stop it o run,by simpa using h⟩
  · intro it t x xs o run h
    rw [List.flatMap_cons] at h
    have size := congrArg List.length h
    simp only [List.length_append,raw_length] at size
    simp only [← raw_length] at size room
    obtain ⟨r,write,is⟩ := hw x o (by simp only [raw_length] at size room ⊢; omega)
    exact .inr ⟨r,by rw [step it t x o run,write]; simp,by rw [is,List.append_assoc,h]⟩

theorem words (s : Slice Std.U32) : Writes (write.words · s) (bytes (s.val.map fun v => (4,v.val))) := by
  have := writes_each (body := fun p => write.words_loop.body p.1 p.2) (w := fun v out => write.w32 out v)
    (fun v => w32 v) (fun it out run => Straight.pass run _) (fun it t x out run => Straight.pass run _) s
  have e : bytes (s.val.map fun v => (4,v.val)) = s.val.flatMap fun v => bytes [(4,v.val)] := by
    simp [bytes,List.flatMap_map]
  rw [e]
  exact this.of fun out => Straight.pass (x := (⟨s,0⟩ : Iter _)) rfl _

end UnwindBytes
