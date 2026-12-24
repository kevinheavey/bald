import EhFrameRuns
import LeFields
import LoopRounds

/-! An output record holds its input's bytes, but for the fields that its relocations name and an FDE's CIE pointer. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_runs bald_eh_frame_runs.stores
namespace FrameStores

def half (be : Bool) (v : Std.U16) : Slice Std.U8 := Array.to_slice (if be then core.num.U16.to_be_bytes v else core.num.U16.to_le_bytes v)
def word (be : Bool) (v : Std.U32) : Slice Std.U8 := Array.to_slice (if be then core.num.U32.to_be_bytes v else core.num.U32.to_le_bytes v)
def long (be : Bool) (v : Std.U64) : Slice Std.U8 := Array.to_slice (if be then core.num.U64.to_be_bytes v else core.num.U64.to_le_bytes v)

/-- What a store leaves of a record. -/
def put (be : Bool) : Store → List Std.U8 → List Std.U8
  | .Nothing, out => out
  | .Byte at_ v, out => out.set at_.val v
  | .Half at_ v, out => out.setSlice! at_.val (half be v).val
  | .Word at_ v, out => out.setSlice! at_.val (word be v).val
  | .Long at_ v, out => out.setSlice! at_.val (long be v).val
  | .Pointer (at_,v) (dest,w), out => (out.set at_.val v).setSlice! dest.val (long be w).val

/-- The store lies inside a record of `n` bytes. -/
def Inside (n : Nat) : Store → Prop
  | .Nothing => True
  | .Byte at_ _ => at_.val < n
  | .Half at_ _ => at_.val+2 ≤ n
  | .Word at_ _ => at_.val+4 ≤ n
  | .Long at_ _ => at_.val+8 ≤ n
  | .Pointer (at_,_) (dest,_) => at_.val < n ∧ dest.val+8 ≤ n

theorem put_length (be : Bool) (s : Store) (out : List Std.U8) : (put be s out).length = out.length := by
  cases s <;> simp [put]

private theorem byte (s : Slice Std.U8) (i : Std.Usize) (v : Std.U8) (h : i.val < s.val.length) :
    ∃ t, Slice.update s i v = ok t ∧ t.val = s.val.set i.val v := by
  obtain ⟨t,run,rfl⟩ := Straight.result (Slice.update_spec s i v h)
  exact ⟨_,run,by simp⟩

theorem word_exact (be : Bool) (out : Slice Std.U8) (at_ : Std.Usize) (v : Std.U32) (room : at_.val+4 ≤ out.val.length) :
    ∃ r, stores.word be out at_ v = ok r ∧ r.val = out.val.setSlice! at_.val (word be v).val := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,back_,is⟩ := LeFields.store out (word be v) at_ 4#usize (by simp [word]) room
  have both := And.intro add wadd
  refine ⟨r,?_,is⟩
  cases be <;> simp only [word,Bool.false_eq_true,ite_false,ite_true] at copy back_ <;>
    simp only [stores.word,both,bind_ok,lift,cut,uncurry_apply_pair,Bool.false_eq_true,ite_false,ite_true,copy,back_]

theorem long_exact (be : Bool) (out : Slice Std.U8) (at_ : Std.Usize) (v : Std.U64) (room : at_.val+8 ≤ out.val.length) :
    ∃ r, stores.long be out at_ v = ok r ∧ r.val = out.val.setSlice! at_.val (long be v).val := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,back_,is⟩ := LeFields.store out (long be v) at_ 8#usize (by simp [long]) room
  have both := And.intro add wadd
  refine ⟨r,?_,is⟩
  cases be <;> simp only [long,Bool.false_eq_true,ite_false,ite_true] at copy back_ <;>
    simp only [stores.long,both,bind_ok,lift,cut,uncurry_apply_pair,Bool.false_eq_true,ite_false,ite_true,copy,back_]

variable {R E : Type} {inst : Relocate R E}

/-- What the loop needs of the code that classifies relocations. `Inv i` holds of its state before row `i`, and `store i` is what
that row puts into a record of `n` bytes, which can depend on what the record holds. -/
def Gives (inst : Relocate R E) (Inv : Nat → R → Prop) (store : Nat → List Std.U8 → Store) (last n : Nat) (Bad : E → Prop) : Prop :=
  ∀ (i : Std.Usize) (w : R) (out : Slice Std.U8), i.val < last → Inv i.val w → out.val.length = n →
    ∃ r w', inst.store w i out = ok (r,w') ∧ (∀ e, r = .Err e → Bad e) ∧ ∀ s, r = .Ok s → s = store i.val out.val ∧ Inside n s ∧ Inv (i.val+1) w'

/-- The stores of `k` rows from `i` on, in order. -/
def applied (be : Bool) (store : Nat → List Std.U8 → Store) : Nat → Nat → List Std.U8 → List Std.U8
  | _, 0, out => out
  | i, k+1, out => applied be store (i+1) k (put be (store i out) out)

variable {Inv : Nat → R → Prop} {store : Nat → List Std.U8 → Store} {Bad : E → Prop}

theorem step (be : Bool) (w w' : R) (last row next : Std.Usize) (out : Slice Std.U8) (s : Store) (more : row < last)
    (asks : inst.store w row out = ok (.Ok s,w')) (inside : Inside out.val.length s)
    (one : row + 1#usize = ok next ∧ Std.Usize.wrapping_add row 1#usize = next) :
    ∃ out' : Slice Std.U8, relocate_loop.body be inst last w out row = ok (.cont (w',out',next)) ∧ out'.val = put be s out.val := by
  cases s with
  | Nothing =>
    exact ⟨out,by simp only [relocate_loop.body,more,ite_true,asks,bind_ok,uncurry_apply_pair,one,lift],rfl⟩
  | Byte at_ v =>
    obtain ⟨t,run,is⟩ := byte out at_ v inside
    exact ⟨t,by simp only [relocate_loop.body,more,ite_true,asks,bind_ok,uncurry_apply_pair,run,one,lift],is⟩
  | Half at_ v =>
    obtain ⟨m,a,back,r,add,wadd,cut,copy,back_,is⟩ := LeFields.store out (half be v) at_ 2#usize (by simp [half]) inside
    have both := And.intro add wadd
    refine ⟨r,?_,is⟩
    cases be <;> simp only [half,Bool.false_eq_true,ite_false,ite_true] at copy back_ <;>
      simp only [relocate_loop.body,more,ite_true,asks,bind_ok,uncurry_apply_pair,both,lift,cut,Bool.false_eq_true,ite_false,copy,back_,one]
  | Word at_ v =>
    obtain ⟨t,run,is⟩ := word_exact be out at_ v inside
    exact ⟨t,by simp only [relocate_loop.body,more,ite_true,asks,bind_ok,uncurry_apply_pair,run,one,lift],is⟩
  | Long at_ v =>
    obtain ⟨t,run,is⟩ := long_exact be out at_ v inside
    exact ⟨t,by simp only [relocate_loop.body,more,ite_true,asks,bind_ok,uncurry_apply_pair,run,one,lift],is⟩
  | Pointer p q =>
    obtain ⟨at_,v⟩ := p
    obtain ⟨dest,x⟩ := q
    obtain ⟨t,run,is⟩ := byte out at_ v inside.1
    obtain ⟨u,run',is'⟩ := long_exact be t dest x (by rw [is,List.length_set]; exact inside.2)
    exact ⟨u,by simp only [relocate_loop.body,more,ite_true,asks,bind_ok,uncurry_apply_pair,run,run',one,lift],by rw [is',is]; rfl⟩

theorem loop_exact (be : Bool) (last : Std.Usize) (n : Nat) (gives : Gives inst Inv store last.val n Bad) :
    ∀ (k : Nat) (row : Std.Usize) (w : R) (out : Slice Std.U8), last.val-row.val = k → row.val ≤ last.val → out.val.length = n →
      Inv row.val w → ∃ r w' out', relocate_loop be inst w last out row = ok (r,w',out') ∧ out'.val.length = n ∧ (∀ e, r = .Err e → Bad e) ∧
        (r = .Ok () → Inv last.val w' ∧ out'.val = applied be store row.val k out.val)
  | 0, row, w, out, left, le, len, inv => by
    have past : ¬row < last := by scalar_tac
    have same : row.val = last.val := by omega
    refine ⟨.Ok (),w,out,LoopRounds.last ?_,len,(fun _ h => by cases h),fun _ => ⟨same ▸ inv,rfl⟩⟩
    simp only [relocate_loop.body,past,ite_false]
  | k+1, row, w, out, left, le, len, inv => by
    have more : row < last := by scalar_tac
    obtain ⟨next,plus,wrap,one⟩ := Straight.plusSize row 1#usize (by scalar_tac)
    have one : next.val = row.val+1 := by simpa using one
    obtain ⟨r,w1,asks,bad,good⟩ := gives row w out (by omega) inv len
    cases r with
    | Err e =>
      refine ⟨.Err e,w1,out,LoopRounds.last ?_,len,fun _ h => bad _ (by cases h; rfl),fun h => by cases h⟩
      simp only [relocate_loop.body,more,ite_true,asks,bind_ok,uncurry_apply_pair]
    | Ok s =>
      obtain ⟨is,inside,inv1⟩ := good s rfl
      obtain ⟨out1,body,out1_⟩ := step be w w1 last row next out s more asks (by rw [len]; exact inside) ⟨plus,wrap⟩
      obtain ⟨r,w',out',run,len',bad',done_⟩ := loop_exact be last n gives k next w1 out1 (by omega) (by omega)
        (by rw [out1_,put_length]; exact len) (one ▸ inv1)
      refine ⟨r,w',out',?_,len',bad',fun h => ⟨(done_ h).1,?_⟩⟩
      · unfold relocate_loop at run ⊢
        exact (LoopRounds.more (y := (w1,out1,next)) body).trans run
      · rw [(done_ h).2,one,out1_,is]; rfl

/-- The input's bytes, one of them replaced if the output's encoding differs. -/
def start (input : List Std.U8) : Option (Std.Usize × Std.U8) → List Std.U8
  | none => input
  | some (at_,b) => input.set at_.val b

/-- **A record holds its input's bytes, changed only by the stores of its relocations.** What it held before does not matter. -/
theorem relocate_exact (be : Bool) (first last : Std.Usize) (input out : Slice Std.U8) (encoding : Option (Std.Usize × Std.U8))
    (len : out.val.length = input.val.length) (encoded : ∀ p, encoding = some p → p.1.val < input.val.length) (order : first.val ≤ last.val)
    (gives : Gives inst Inv store last.val input.val.length Bad) (w : R) (inv : Inv first.val w) :
    ∃ r w' out', relocate be inst w first last input encoding out = ok (r,w',out') ∧ out'.val.length = input.val.length ∧ (∀ e, r = .Err e → Bad e) ∧
      (r = .Ok () → Inv last.val w' ∧
        out'.val = applied be store first.val (last.val-first.val) (start input.val encoding)) := by
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out input len)
  subst same
  cases encoding with
  | none =>
    obtain ⟨r,w',out',run,rest⟩ := loop_exact be last _ gives _ first w c rfl order rfl inv
    exact ⟨r,w',out',by simp only [relocate,copy,bind_ok,run],rest⟩
  | some p =>
    obtain ⟨at_,b⟩ := p
    obtain ⟨t,set_,is⟩ := byte c at_ b (encoded _ rfl)
    obtain ⟨r,w',out',run,rest⟩ := loop_exact be last _ gives _ first w t rfl order (by rw [is,List.length_set]) inv
    rw [is] at rest
    exact ⟨r,w',out',by simp only [relocate,copy,bind_ok,uncurry_apply_pair,set_,run],rest⟩

theorem applied_nothing (be : Bool) : ∀ (k i : Nat) (out : List Std.U8), (∀ j o, i ≤ j → j < i+k → store j o = .Nothing) →
    applied be store i k out = out
  | 0, _, _, _ => rfl
  | k+1, i, out, h => by
    simp only [applied,h i out (Nat.le_refl _) (by omega),put]
    exact applied_nothing be k (i+1) out fun j o a b => h j o (by omega) (by omega)

theorem applied_one (be : Bool) (s : Store) (one : Nat) : ∀ (k i : Nat) (out : List Std.U8), i ≤ one → one < i+k →
    (∀ j o, i ≤ j → j < i+k → store j o = if j = one then s else .Nothing) → applied be store i k out = put be s out
  | 0, _, _, a, b, _ => by omega
  | k+1, i, out, a, b, h => by
    rcases Nat.eq_or_lt_of_le a with same | lt
    · subst same
      simp only [applied,h i out (Nat.le_refl _) (by omega),ite_true]
      exact applied_nothing be k (i+1) _ fun j o c d => by rw [h j o (by omega) (by omega),ite_eq_right (by omega)]
    · simp only [applied,h i out (Nat.le_refl _) (by omega),show ¬i = one by omega,ite_false,put]
      exact applied_one be s one k (i+1) out lt (by omega) fun j o c d => h j o (by omega) (by omega)

/-- **What an FDE holds whose only relocation is that of its code address**, once `link` has stored its CIE pointer. This is the
form that `FrameImage.Wrote` asks for. -/
theorem fde_exact (first last : Std.Usize) (input out : Slice Std.U8) (len : out.val.length = input.val.length)
    (long_ : 12 ≤ input.val.length) (order : first.val ≤ last.val) (one : Nat) (from_ : first.val ≤ one) (upto : one < last.val)
    (pc back : Std.U32) (known : ∀ j o, first.val ≤ j → j < last.val → store j o = if j = one then .Word 8#usize pc else .Nothing)
    (gives : Gives inst Inv store last.val input.val.length Bad) (w : R) (inv : Inv first.val w) :
    ∃ r w' out', relocate false inst w first last input none out = ok (r,w',out') ∧ out'.val.length = input.val.length ∧
      (∀ e, r = .Err e → Bad e) ∧ (r = .Ok () → Inv last.val w' ∧
      ∃ done_ : Slice Std.U8, link false out' back = ok done_ ∧
        done_.val = input.val.take 4 ++ (LeFields.bytes back).val ++ (LeFields.bytes pc).val ++ input.val.drop 12) := by
  obtain ⟨r,w',out',run,size,bad,done_⟩ := relocate_exact false first last input out none len (fun _ h => by cases h) order gives w inv
  refine ⟨r,w',out',run,size,bad,fun h => ⟨(done_ h).1,?_⟩⟩
  obtain ⟨t,link_,is⟩ := word_exact false out' 4#usize back (by rw [size]; simp; omega)
  refine ⟨t,by simpa only [link] using link_,?_⟩
  have is_ : out'.val = input.val.setSlice! 8 (LeFields.bytes pc).val := by
    rw [(done_ h).2,applied_one false (.Word 8#usize pc) one _ _ _ from_ (by omega) fun j o a b => known j o a (by omega)]
    rfl
  have a := LeFields.bytes_length pc
  have b := LeFields.bytes_length back
  rw [is,is_]
  change (input.val.setSlice! 8 (LeFields.bytes pc).val).setSlice! 4 (LeFields.bytes back).val = _
  apply List.ext_getElem?
  intro i
  simp only [List.setSlice!,List.getElem?_append,List.getElem?_take,List.getElem?_drop,List.length_append,List.length_take,List.length_drop,a,b]
  grind

#print axioms relocate_exact
#print axioms fde_exact
end FrameStores
