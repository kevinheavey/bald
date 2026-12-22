import StubBytes
import DebugCompress

/-! A cached compressed frame is restored from literal bytes and references into the source,
for any record of any length: exactly the well-formed records decode, to the bytes they describe. -/
open Aeneas Aeneas.Std Result bald_debug_compress
namespace RunRestore

set_option linter.unusedSimpArgs false

abbrev Bytes := Slice Std.U8

/-- The run records `t` describe the bytes `out`, given the source `s`. -/
inductive Restores (s : List Std.U8) : List Std.U8 → List Std.U8 → Prop
  | nil : Restores s [] []
  | literal (size data rest out : List Std.U8) (width : size.length = 4) (len : data.length = Stub.unsigned size)
      (more : Restores s rest out) : Restores s (0#u8 :: (size ++ data ++ rest)) (data ++ out)
  | reference (start size rest out : List Std.U8) (left : start.length = 4) (right : size.length = 4)
      (fits : Stub.unsigned start + Stub.unsigned size ≤ s.length) (more : Restores s rest out) :
      Restores s (1#u8 :: (start ++ size ++ rest))
        ((s.drop (Stub.unsigned start)).take (Stub.unsigned size) ++ out)

/-- `v` is `out` followed by what the remaining records `t` describe, `n` bytes in all. -/
def Goal (s t out : List Std.U8) (n : Nat) (v : List Std.U8) : Prop :=
  ∃ x, Restores s t x ∧ v = out ++ x ∧ v.length = n

def word (t : List Std.U8) : Nat := Stub.unsigned (t.take 4)

theorem parts (t : List Std.U8) (n : Nat) : t = t.take 4 ++ (t.drop 4).take n ++ t.drop (4+n) := by
  rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

theorem goal_literal (s t out : List Std.U8) (n : Nat) (v : List Std.U8) :
    Goal s (0#u8 :: t) out n v ↔ 4 + word t ≤ t.length ∧ out.length + word t ≤ n ∧
      Goal s (t.drop (4 + word t)) (out ++ (t.drop 4).take (word t)) n v := by
  constructor
  · rintro ⟨x,r,rfl,len⟩
    generalize e : 0#u8 :: t = u at r
    cases r with
    | nil => cases e
    | reference => simp at e
    | literal size data rest x' width fit more =>
      injection e with _ e
      subst e
      have w : word (size ++ data ++ rest) = data.length := by
        rw [word,List.append_assoc,← width,List.take_left,fit]
      rw [w]
      simp only [List.length_append] at len ⊢
      refine ⟨by omega,by omega,x',?_,?_,by simp only [List.length_append]; omega⟩
      · rw [show 4 + data.length = (size ++ data).length by simp [width],List.drop_left]
        exact more
      · rw [List.append_assoc size,← width,List.drop_left,List.take_left,List.append_assoc]
  · rintro ⟨room,_,x,r,rfl,len⟩
    refine ⟨(t.drop 4).take (word t) ++ x,?_,by rw [List.append_assoc],by rw [← len,List.append_assoc]⟩
    have whole := Restores.literal (t.take 4) ((t.drop 4).take (word t)) _ _ (by simp; omega) (by simp [word]; unfold word at room; omega) r
    rwa [← parts] at whole

theorem goal_reference (s t out : List Std.U8) (n : Nat) (v : List Std.U8) :
    Goal s (1#u8 :: t) out n v ↔ 8 ≤ t.length ∧ word t + word (t.drop 4) ≤ s.length ∧ out.length + word (t.drop 4) ≤ n ∧
      Goal s (t.drop 8) (out ++ (s.drop (word t)).take (word (t.drop 4))) n v := by
  constructor
  · rintro ⟨x,r,rfl,len⟩
    generalize e : 1#u8 :: t = u at r
    cases r with
    | nil => cases e
    | literal => simp at e
    | reference start size rest x' left right fits more =>
      injection e with _ e
      subst e
      have w : word (start ++ size ++ rest) = Stub.unsigned start := by
        rw [word,List.append_assoc,← left,List.take_left]
      have d : (start ++ size ++ rest).drop 4 = size ++ rest := by
        rw [List.append_assoc,← left,List.drop_left]
      have z : word (size ++ rest) = Stub.unsigned size := by rw [word,← right,List.take_left]
      rw [d,w,z]
      simp only [List.length_append,List.length_take,List.length_drop] at len ⊢
      refine ⟨by omega,fits,by omega,x',?_,?_,by simp only [List.length_append,List.length_take,List.length_drop]; omega⟩
      · rw [show 8 = (start ++ size).length by simp [left,right],List.drop_left]
        exact more
      · rw [List.append_assoc]
  · rintro ⟨room,fits,_,x,r,rfl,len⟩
    refine ⟨(s.drop (word t)).take (word (t.drop 4)) ++ x,?_,by rw [List.append_assoc],by rw [← len,List.append_assoc]⟩
    have whole := Restores.reference (t.take 4) ((t.drop 4).take 4) _ _ (by simp; omega) (by simp; omega) fits r
    rwa [← parts t 4] at whole

theorem goal_nil (s out : List Std.U8) (n : Nat) (v : List Std.U8) : Goal s [] out n v ↔ v = out ∧ out.length = n := by
  constructor
  · rintro ⟨x,r,rfl,len⟩
    cases r
    simp_all
  · rintro ⟨rfl,len⟩
    exact ⟨[],.nil,by simp,len⟩

theorem goal_other (s t out : List Std.U8) (n : Nat) (v : List Std.U8) (k : Std.U8) (h0 : k ≠ 0#u8) (h1 : k ≠ 1#u8) :
    ¬ Goal s (k :: t) out n v := by
  rintro ⟨x,r,_⟩
  generalize e : k :: t = u at r
  cases r with
  | nil => cases e
  | literal => injection e with e _; exact h0 e
  | reference => injection e with e _; exact h1 e

theorem get (s : Bytes) (a b : Std.Usize) :
    (core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok none ∧
      ¬(a.val ≤ b.val ∧ b.val ≤ s.val.length)) ∨
    ∃ t, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok (some t) ∧
      a.val ≤ b.val ∧ b.val ≤ s.val.length ∧ t.val = (s.val.drop a.val).take (b.val - a.val) := by
  change (core.slice.index.SliceIndexRangeUsizeSlice.get ⟨a,b⟩ s = ok none ∧ _) ∨
    ∃ t, core.slice.index.SliceIndexRangeUsizeSlice.get ⟨a,b⟩ s = ok (some t) ∧ _
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  split
  · rename_i h
    exact .inr ⟨_,rfl,h.1,h.2,by simp [List.slice]⟩
  · rename_i h
    exact .inl ⟨rfl,h⟩

theorem add (x y : Std.Usize) :
    (Usize.checked_add x y = none ∧ Std.Usize.max < x.val + y.val) ∨
    ∃ z, Usize.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have spec := Usize.checked_add_bv_spec x y
  cases h : Usize.checked_add x y with
  | none => rw [h] at spec; exact .inl ⟨rfl,by simpa using spec⟩
  | some z => rw [h] at spec; exact .inr ⟨z,rfl,by simpa using spec.2.1⟩

/-- Reading a length: the value and the position after it, or nothing. -/
theorem read (b : Bytes) (k : Std.Usize) :
    (store.word b k = ok (none,k) ∧ b.val.length < k.val + 4) ∨
    ∃ v j, store.word b k = ok (some v,j) ∧ j.val = k.val + 4 ∧ j.val ≤ b.val.length ∧ v.val = word (b.val.drop k.val) := by
  have cap : b.val.length ≤ Std.Usize.max := b.property
  rcases add k 4#usize with ⟨e,big⟩ | ⟨j,e,isj⟩
  · left
    have big : Std.Usize.max < k.val + 4 := big
    refine ⟨?_,by omega⟩
    simp only [store.word,lift,bind_ok,e,core.option.Try.branch,core.option.FromResidual.from_residual]
  · have isj : j.val = k.val + 4 := isj
    rcases get b k j with ⟨g,bad⟩ | ⟨t,g,lo,hi,ist⟩
    · left
      refine ⟨?_,by omega⟩
      simp only [store.word,lift,bind_ok,e,g,core.option.Try.branch,core.option.FromResidual.from_residual]
    · right
      have ist : t.val = (b.val.drop k.val).take 4 := by rw [ist,isj,Nat.add_sub_cancel_left]
      obtain ⟨a,conv,isa⟩ := Stub.four t (by rw [ist]; simp; omega)
      refine ⟨UScalar.cast .Usize (core.num.U32.from_le_bytes a),j,?_,isj,hi,?_⟩
      · simp only [store.word,lift,bind_ok,e,g,conv,core.option.Try.branch,core.result.Result.ok]
      · rw [word,← ist,← isa,← Stub.word32]
        simp

theorem extend (v : alloc.vec.Vec Std.U8) (s : Bytes) (room : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec _ _ _ (by intros; rfl) room)

abbrev State := Std.Usize × alloc.vec.Vec Std.U8

/-- The result `r` holds the value `v`. -/
def Holds (r : Option (alloc.vec.Vec Std.U8)) (v : List Std.U8) : Prop := ∃ w, r = some w ∧ w.val = v

theorem holds_none (v : List Std.U8) : ¬ Holds none v := by rintro ⟨_,e,_⟩; cases e

/-- What one round does. -/
def Round (s b : Bytes) (n : Std.Usize) (k : Std.Usize) (out : alloc.vec.Vec Std.U8) :
    ControlFlow State (Option (alloc.vec.Vec Std.U8)) → Prop
  | .done r => ∀ v, Holds r v ↔ Goal s.val (b.val.drop k.val) out.val n.val v
  | .cont (k',out') => k.val < k'.val ∧ k'.val ≤ b.val.length ∧ out'.val.length ≤ n.val ∧
      ∀ v, Goal s.val (b.val.drop k'.val) out'.val n.val v ↔ Goal s.val (b.val.drop k.val) out.val n.val v

theorem none_round (s b : Bytes) (n k : Std.Usize) (out : alloc.vec.Vec Std.U8)
    (h : ∀ v, ¬ Goal s.val (b.val.drop k.val) out.val n.val v) : Round s b n k out (.done none) :=
  fun v => ⟨fun a => (holds_none v a).elim,fun a => (h v a).elim⟩

theorem round (s b : Bytes) (n k : Std.Usize) (out : alloc.vec.Vec Std.U8) (inside : k.val ≤ b.val.length) :
    ∃ c, store.unpack_loop.body s b n k out = ok c ∧ Round s b n k out c := by
  have capn : n.val ≤ Std.Usize.max := by scalar_tac
  have capb : b.val.length ≤ Std.Usize.max := b.property
  have caps : s.val.length ≤ Std.Usize.max := s.property
  by_cases more : k.val < b.val.length
  · have lt : k < Slice.len b := by simpa using more
    have at_k : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) b k = ok (some b.val[k.val]) := by
      simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,more]
      rfl
    have split : b.val.drop k.val = b.val[k.val] :: b.val.drop (k.val+1) := List.drop_eq_getElem_cons more
    generalize b.val[k.val] = c at at_k split
    obtain ⟨k1,inc,winc,isk1⟩ := Straight.plusSize k 1#usize (by simp; omega)
    have isk1 : k1.val = k.val + 1 := isk1
    have olen : (alloc.vec.Vec.len out).val = out.val.length := by simp
    have drops (i j : Nat) : (b.val.drop i).drop j = b.val.drop (i+j) := List.drop_drop
    have lens (i : Nat) : (b.val.drop i).length = b.val.length - i := List.length_drop
    by_cases h1 : c = 1#u8
    · subst h1
      rcases read b k1 with ⟨e1,sh⟩ | ⟨start,k2,e1,isk2,hk2,iss⟩
      · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,uncurry,e1,core.option.Try.branch,core.option.FromResidual.from_residual]
        · rw [split,goal_reference,lens] at g
          omega
      rcases read b k2 with ⟨e2,sh⟩ | ⟨size,k3,e2,isk3,hk3,isz⟩
      · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,uncurry,e1,e2,core.option.Try.branch,core.option.FromResidual.from_residual]
        · rw [split,goal_reference,lens] at g
          omega
      rw [isk1] at iss
      rw [isk2,isk1] at isz
      rcases add (alloc.vec.Vec.len out) size with ⟨e3,big⟩ | ⟨total,e3,ist⟩
      · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,uncurry,e1,e2,e3,core.option.Try.branch,core.option.FromResidual.from_residual]
        · rw [split,goal_reference,drops,← isz] at g
          omega
      by_cases over : total > n
      · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,uncurry,e1,e2,e3,over,core.option.Try.branch,core.option.FromResidual.from_residual]
        · rw [split,goal_reference,drops,← isz] at g
          have over : n.val < total.val := over
          omega
      have fits : total.val ≤ n.val := Nat.le_of_not_lt over
      rcases add start size with ⟨e4,big⟩ | ⟨stop,e4,isp⟩
      · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,uncurry,e1,e2,e3,over,ite_false,e4,core.option.Try.branch,core.option.FromResidual.from_residual]
          rfl
        · rw [split,goal_reference,drops,← isz,← iss] at g
          omega
      rcases get s start stop with ⟨e5,bad⟩ | ⟨part,e5,lo,hi,isp'⟩
      · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,uncurry,e1,e2,e3,over,ite_false,e4,e5,core.option.Try.branch,core.option.FromResidual.from_residual]
          rfl
        · rw [split,goal_reference,drops,← isz,← iss] at g
          omega
      have isp' : part.val = (s.val.drop start.val).take size.val := by rw [isp',isp,Nat.add_sub_cancel_left]
      have plen : part.val.length = size.val := by rw [isp',List.length_take,List.length_drop]; omega
      obtain ⟨out1,e6,iso⟩ := extend out part (by omega)
      refine ⟨.cont (k3,out1),?_,by omega,hk3,by rw [iso,List.length_append]; omega,fun v => ?_⟩
      · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,uncurry,e1,e2,e3,over,ite_false,e4,e5,e6,core.option.Try.branch]
        rfl
      · rw [split,goal_reference,drops,drops,lens,← isz,← iss,iso,isp',show k3.val = k.val + 1 + 8 by omega]
        exact ⟨fun g => ⟨by omega,by omega,by omega,g⟩,fun g => g.2.2.2⟩
    · rcases read b k1 with ⟨e1,sh⟩ | ⟨size,k2,e1,isk2,hk2,isz⟩
      · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,h1,ite_false,uncurry,e1,core.option.Try.branch,core.option.FromResidual.from_residual]
        · by_cases h0 : c = 0#u8
          · subst h0
            rw [split,goal_literal,lens] at g
            omega
          · rw [split] at g
            exact goal_other _ _ _ _ _ _ h0 h1 g
      rw [isk1] at isz
      by_cases h0 : c = 0#u8
      · subst h0
        rcases add (alloc.vec.Vec.len out) size with ⟨e3,big⟩ | ⟨total,e3,ist⟩
        · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
          · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,h1,ite_false,uncurry,e1,e3,core.option.Try.branch,core.option.FromResidual.from_residual]
          · rw [split,goal_literal,← isz] at g
            omega
        by_cases over : total > n
        · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
          · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,h1,ite_false,uncurry,e1,e3,over,core.option.Try.branch,core.option.FromResidual.from_residual]
          · rw [split,goal_literal,← isz] at g
            have over : n.val < total.val := over
            omega
        have fits : total.val ≤ n.val := Nat.le_of_not_lt over
        rcases add k2 size with ⟨e4,big⟩ | ⟨stop,e4,isp⟩
        · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
          · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,h1,ite_false,uncurry,e1,e3,over,e4,core.option.Try.branch,core.option.FromResidual.from_residual]
            rfl
          · rw [split,goal_literal,lens,← isz] at g
            omega
        rcases get b k2 stop with ⟨e5,bad⟩ | ⟨part,e5,lo,hi,isp'⟩
        · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
          · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,h1,ite_false,uncurry,e1,e3,over,e4,e5,core.option.Try.branch,core.option.FromResidual.from_residual]
            rfl
          · rw [split,goal_literal,lens,← isz] at g
            omega
        have isp' : part.val = (b.val.drop k2.val).take size.val := by rw [isp',isp,Nat.add_sub_cancel_left]
        have plen : part.val.length = size.val := by rw [isp',List.length_take,List.length_drop]; omega
        obtain ⟨out1,e6,iso⟩ := extend out part (by omega)
        refine ⟨.cont (stop,out1),?_,by omega,hi,by rw [iso,List.length_append]; omega,fun v => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,h1,ite_false,uncurry,e1,e3,over,e4,e5,e6,core.option.Try.branch]
          rfl
        · rw [split,goal_literal,drops,drops,lens,← isz,iso,isp',show stop.val = k.val + 1 + (4 + size.val) by omega,
            show k2.val = k.val + 1 + 4 by omega]
          exact ⟨fun g => ⟨by omega,by omega,g⟩,fun g => g.2.2⟩
      · refine ⟨.done none,?_,none_round _ _ _ _ _ fun v g => ?_⟩
        · simp only [store.unpack_loop.body,lt,ite_true,lift,bind_ok,at_k,inc,winc,h1,ite_false,uncurry,e1,core.option.Try.branch,core.option.FromResidual.from_residual]
          rcases add (alloc.vec.Vec.len out) size with ⟨e3,_⟩ | ⟨total,e3,_⟩
          · simp only [e3,bind_ok,core.option.FromResidual.from_residual]
          · simp only [e3,bind_ok,core.option.FromResidual.from_residual]
            split
            · rfl
            · split
              · exact (h0 rfl).elim
              · exact (h1 rfl).elim
              · rfl
        · rw [split] at g
          exact goal_other _ _ _ _ _ _ h0 h1 g
  · have ge : ¬ k < Slice.len b := by simpa using more
    have over : b.val.drop k.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨.done (if alloc.vec.Vec.len out = n then some out else none),?_,fun v => ?_⟩
    · simp [store.unpack_loop.body,ge,core.bool.Bool.then_some]
    · rw [over,goal_nil]
      have same : alloc.vec.Vec.len out = n ↔ out.val.length = n.val := by
        rw [UScalar.eq_equiv]; simp
      by_cases eq : alloc.vec.Vec.len out = n
      · rw [ite_eq_left eq]
        exact ⟨fun ⟨w,e,is⟩ => by injection e with e; subst e; exact ⟨is.symm,same.mp eq⟩,fun ⟨is,_⟩ => ⟨out,rfl,is.symm⟩⟩
      · rw [ite_eq_right eq]
        exact ⟨fun a => (holds_none v a).elim,fun a => (eq (same.mpr a.2)).elim⟩

theorem finish (s b : Bytes) (n : Std.Usize) (left : Nat) (k : Std.Usize) (out : alloc.vec.Vec Std.U8)
    (inside : k.val ≤ b.val.length) (room : out.val.length ≤ n.val) (fuel : b.val.length - k.val ≤ left) :
    ∃ r, store.unpack_loop s b k n out = ok r ∧ ∀ v, Holds r v ↔ Goal s.val (b.val.drop k.val) out.val n.val v := by
  induction left generalizing k out with
  | zero =>
    obtain ⟨c,run,is⟩ := round s b n k out inside
    cases c with
    | done r => exact ⟨r,by rw [store.unpack_loop,loop.eq_def]; simp only [run,bind_ok,bind_tc_ok],is⟩
    | cont st => obtain ⟨k',out'⟩ := st; obtain ⟨lt,le,_⟩ := is; omega
  | succ left ih =>
    obtain ⟨c,run,is⟩ := round s b n k out inside
    cases c with
    | done r => exact ⟨r,by rw [store.unpack_loop,loop.eq_def]; simp only [run,bind_ok,bind_tc_ok],is⟩
    | cont st =>
      obtain ⟨k',out'⟩ := st
      obtain ⟨lt,le,room',same⟩ := is
      obtain ⟨r,go,spec⟩ := ih k' out' le room' (by omega)
      refine ⟨r,?_,fun v => (spec v).trans (same v)⟩
      rw [← go,store.unpack_loop,store.unpack_loop,loop.eq_def]
      simp only [run,bind_ok,bind_tc_ok]

theorem first (t : Bytes) : (core.slice.Slice.split_first t = ok none ∧ t.val = []) ∨
    ∃ k body, core.slice.Slice.split_first t = ok (some (k,body)) ∧ t.val = k :: body.val := by
  unfold core.slice.Slice.split_first
  split
  · rename_i h
    exact .inl ⟨rfl,h⟩
  · rename_i h
    exact .inr ⟨_,_,rfl,by simpa using h⟩

/-- A record: version 1, the output's length and the runs. -/
def Record (s : List Std.U8) (least : Nat) (t v : List Std.U8) : Prop :=
  ∃ size rest, t = 1#u8 :: (size ++ rest) ∧ size.length = 4 ∧ Stub.unsigned size = v.length ∧
    least ≤ v.length ∧ v.length ≤ 2 * s.length + 4096 ∧ size.length + rest.length ≤ 2 * s.length + 4096 ∧ Restores s rest v

/-- Unpacking never panics, and it returns `v` exactly if the bytes are a record of `v`. -/
theorem unpacked (s t : Bytes) (least : Std.Usize) (small : 2 * s.val.length + 4096 ≤ Std.Usize.max) :
    ∃ r, store.unpack s t least = ok r ∧ ∀ v, Holds r v ↔ Record s.val least.val t.val v := by
  have refuse (h : ∀ v, ¬ Record s.val least.val t.val v) : ∀ v, Holds none v ↔ Record s.val least.val t.val v :=
    fun v => ⟨fun a => (holds_none v a).elim,fun a => (h v a).elim⟩
  obtain ⟨twice,m,ism⟩ : ∃ z, Usize.checked_mul (Slice.len s) 2#usize = some z ∧ z.val = 2 * s.val.length := by
    have spec := Usize.checked_mul_bv_spec (Slice.len s) 2#usize
    cases h : Usize.checked_mul (Slice.len s) 2#usize with
    | none => rw [h] at spec; simp at spec; omega
    | some z => rw [h] at spec; simp at spec; exact ⟨z,rfl,by omega⟩
  obtain ⟨cap,p,isp⟩ : ∃ z, Usize.checked_add twice 4096#usize = some z ∧ z.val = 2 * s.val.length + 4096 := by
    rcases add twice 4096#usize with ⟨_,big⟩ | ⟨z,e,is⟩
    · have big : Std.Usize.max < twice.val + 4096 := big
      omega
    · have is : z.val = twice.val + 4096 := is
      exact ⟨z,e,by omega⟩
  rcases first t with ⟨sf,ht⟩ | ⟨kind,body,sf,ht⟩
  · refine ⟨none,?_,refuse fun v => ?_⟩
    · simp only [store.unpack,sf,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]
    · rintro ⟨_,_,e,_⟩
      rw [ht] at e
      cases e
  rw [ht] at refuse ⊢
  have blen : (Slice.len body).val = body.val.length := by simp
  by_cases long : Slice.len body > cap
  · refine ⟨none,?_,refuse fun v => ?_⟩
    · simp only [store.unpack,sf,bind_ok,lift,uncurry,m,p,long,ite_true,core.option.Try.branch]
    · rintro ⟨size,rest,e,_,_,_,_,l,_⟩
      injection e with _ e
      have long : cap.val < (Slice.len body).val := long
      rw [blen,e,List.length_append] at long
      omega
  have short : body.val.length ≤ 2 * s.val.length + 4096 := by
    have : (Slice.len body).val ≤ cap.val := Nat.le_of_not_lt long
    omega
  by_cases one : kind = 1#u8
  swap
  · refine ⟨none,?_,refuse fun v => ?_⟩
    · simp only [store.unpack,sf,bind_ok,lift,uncurry,m,p,long,ite_false,one,bne_iff_ne,ne_eq,not_false_eq_true,ite_true,core.option.Try.branch]
    · rintro ⟨_,_,e,_⟩
      injection e with e _
      exact one e
  subst one
  rcases read body 0#usize with ⟨e1,sh⟩ | ⟨n,k,e1,isk,hk,isn⟩
  · refine ⟨none,?_,refuse fun v => ?_⟩
    · simp only [store.unpack,sf,bind_ok,lift,uncurry,m,p,long,ite_false,bne_self_eq_false,Bool.false_eq_true,e1,core.option.Try.branch,core.option.FromResidual.from_residual]
    · rintro ⟨size,rest,e,l,_⟩
      injection e with _ e
      have sh : body.val.length < 0 + 4 := sh
      rw [e,List.length_append] at sh
      omega
  have isk : k.val = 4 := by rw [isk]; rfl
  have isn : n.val = word body.val := isn
  /- The header's length field, for any reading of the bytes as a record. -/
  have header (v : List Std.U8) : Record s.val least.val (1#u8 :: body.val) v ↔
      least.val ≤ n.val ∧ n.val ≤ cap.val ∧ Goal s.val (body.val.drop 4) [] n.val v := by
    constructor
    · rintro ⟨size,rest,e,l,is,lo,hi,_,r⟩
      injection e with _ e
      have w : word body.val = v.length := by rw [word,e,← l,List.take_left,is]
      rw [isn,w]
      refine ⟨lo,by omega,v,?_,rfl,rfl⟩
      rw [e,← l,List.drop_left]
      exact r
    · rintro ⟨lo,hi,x,r,rfl,len⟩
      refine ⟨body.val.take 4,body.val.drop 4,by rw [List.take_append_drop],by simp; omega,?_,by omega,by omega,?_,r⟩
      · rw [len,isn,word]
      · rw [← List.length_append,List.take_append_drop]; exact short
  by_cases lo : n < least
  · refine ⟨none,?_,refuse fun v => ?_⟩
    · simp only [store.unpack,sf,bind_ok,lift,uncurry,m,p,long,ite_false,bne_self_eq_false,Bool.false_eq_true,e1,lo,ite_true,core.option.Try.branch]
    · rw [header]
      have lo : n.val < least.val := lo
      omega
  have lo' : least.val ≤ n.val := Nat.le_of_not_lt lo
  by_cases hi : n > cap
  · refine ⟨none,?_,refuse fun v => ?_⟩
    · simp only [store.unpack,sf,bind_ok,lift,uncurry,m,p,long,ite_false,bne_self_eq_false,Bool.false_eq_true,e1,lo,hi,ite_true,core.option.Try.branch]
    · rw [header]
      have hi : cap.val < n.val := hi
      omega
  have hi' : n.val ≤ cap.val := Nat.le_of_not_lt hi
  have fresh : (alloc.vec.Vec.with_capacity Std.U8 n).val = [] := rfl
  obtain ⟨r,go,spec⟩ := finish s body n _ k (alloc.vec.Vec.with_capacity Std.U8 n) hk (by rw [fresh]; exact Nat.zero_le _) (Nat.le_refl _)
  refine ⟨r,?_,fun v => ?_⟩
  · simp only [store.unpack,sf,bind_ok,lift,uncurry,m,p,long,ite_false,bne_self_eq_false,Bool.false_eq_true,e1,lo,hi,core.option.Try.branch]
    exact go
  · rw [spec,header,isk,fresh]
    exact ⟨fun g => ⟨lo',hi',g⟩,fun g => g.2.2⟩

#print axioms unpacked

end RunRestore
