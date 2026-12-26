import NativeWords

/-! The parser gives a registered word its native bytes once, and leaves every other word alone. -/
open Aeneas Aeneas.Std Result bald_native_argv
namespace NativeReads
set_option linter.unusedSimpArgs false
open NativeMarks NativeHex NativeWords

variable {σ : Type} [Foreign σ]

/-- Whether the parser wrote this text down as native when it read the snapshot. -/
def Noted (p : Parse) (t : Str) (yes : Bool) : Prop :=
  p.active = true ∧ ∃ i, identity t = ok i ∧ decide (i ∈ p.tokens.val) = yes

private theorem look (p : Parse) (i : Std.Usize × Std.Usize) :
    core.slice.Slice.contains (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize core.cmp.PartialEqUsize)
      (alloc.vec.Vec.deref p.tokens) i = ok (decide (i ∈ p.tokens.val)) := by
  refine (contains _ (fun x y => ?_) p.tokens i).trans (congrArg ok (by congr))
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  by_cases h : a = c <;> by_cases k : b = d <;> simp [core.tuple.PartialEqPair.eq,h,k]

theorem other (p : Parse) (t : Str) (h : Noted p t false) : Parse.bytes p t = ok (.Ok none,p) := by
  obtain ⟨on,i,run,out⟩ := h
  unfold Parse.bytes
  simp only [on,ite_true,run,bind_ok,look,out,Bool.false_eq_true,ite_false]

theorem idle (p : Parse) (t : Str) (off : p.active = false) : Parse.word_bytes p t = ok (.Ok none,p) := by
  simp only [Parse.word_bytes,off,Bool.false_eq_true,ite_false]

/-- One token gives back its bytes and counts once. A NUL is refused. -/
theorem decode_exact (p : Parse) (t : Str) (m bs : List Std.U8) (known : m = mark ∨ m = whole) (is : Slice.val t = m ++ digits bs)
    (room : p.consumed.val < Std.Usize.max) :
    if 0#u8 ∈ bs then ∃ e, Parse.decode p t = ok (.Err e,p) else
      ∃ (w : alloc.vec.Vec Std.U8) (c : Std.Usize), Parse.decode p t = ok (.Ok w,{ p with consumed := c }) ∧ w.val = bs ∧
        c.val = p.consumed.val + 1 := by
  obtain ⟨⟨a1,a2⟩,-⟩ := markers
  have cut : ∃ r : Str, Slice.val r = digits bs ∧
      (do
        let o ← core.str.Str.strip_prefix core.str.pattern.PatternStr t FILE
        core.option.Option.or_else Parse.decode.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared2Str o t) = ok (some r) := by
    refine ⟨Str.dropBytes t m.length,by simp [Str.dropBytes,is],?_⟩
    rw [strip_str,bind_ok]
    rcases known with rfl | rfl
    · have : Slice.val FILE <+: Slice.val t := by rw [is]; exact List.prefix_append ..
      rw [ite_eq_left this]
      rfl
    · have here : whole <+: Slice.val t := by rw [is]; exact List.prefix_append ..
      have : ¬ Slice.val FILE <+: Slice.val t := fun k => (List.prefix_or_prefix_of_prefix k here).elim a1 a2
      rw [ite_eq_right this]
      simp only [core.option.Option.or_else,Parse.decode.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared2Str.call_once,strip_str]
      exact congrArg ok (ite_eq_left here)
  obtain ⟨r,rv,cut⟩ := cut
  obtain ⟨c,add,addw,cv⟩ := Straight.plusSize p.consumed 1#usize (by simp; omega)
  have start : Parse.decode p t = (do
      let r1 ← payload_bytes r
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok val1, { p with consumed := c })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame String) residual
        ok (r2, p)) := by
    unfold Parse.decode
    rw [strip_str,bind_ok] at cut
    simp only [bind_ok,strip_str,cut,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,add,addw,lift]
    rfl
  have read := payload_exact r bs rv
  rw [start]
  split
  · next nul =>
    rw [ite_eq_left nul] at read
    obtain ⟨e,read⟩ := read
    exact ⟨e,by simp [read,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]⟩
  · next nul =>
    rw [ite_eq_right nul] at read
    obtain ⟨w,read,wv⟩ := read
    exact ⟨w,c,by simp only [read,bind_ok,core.result.Result.Insts.CoreOpsTry.branch],wv,by simpa using cv⟩

theorem bytes_exact (p : Parse) (t : Str) (m bs : List Std.U8) (known : m = mark ∨ m = whole) (is : Slice.val t = m ++ digits bs)
    (h : Noted p t true) (room : p.consumed.val < Std.Usize.max) :
    if 0#u8 ∈ bs then ∃ e, Parse.bytes p t = ok (.Err e,p) else
      ∃ (w : alloc.vec.Vec Std.U8) (c : Std.Usize), Parse.bytes p t = ok (.Ok (some w),{ p with consumed := c }) ∧ w.val = bs ∧
        c.val = p.consumed.val + 1 := by
  obtain ⟨on,i,run,out⟩ := h
  have read := decode_exact p t m bs known is room
  unfold Parse.bytes
  simp only [on,ite_true,run,bind_ok,look,out]
  split
  · next nul =>
    rw [ite_eq_left nul] at read
    obtain ⟨e,read⟩ := read
    exact ⟨e,by simp [read,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]⟩
  · next nul =>
    rw [ite_eq_right nul] at read
    obtain ⟨w,c,read,wv,cv⟩ := read
    exact ⟨w,c,by simp [on,read,core.result.Result.Insts.CoreOpsTry.branch],wv,cv⟩

/-- An option that claims a word reads its text and its native bytes together, wherever it starts to read. The words
that hold the same text without being native are not `Noted`. -/
theorem word_exact (p : Parse) (s : Str) (pre m suf : List Std.U8) (known : m = mark ∨ m = whole ∧ pre = [])
    (is : Slice.val s = pre ++ m ++ digits suf) (h : ∀ t : Str, Slice.val t = m ++ digits suf → Noted p t true)
    (plain_ : pre ≠ [] → Noted p s false) (room : p.consumed.val < Std.Usize.max) :
    if 0#u8 ∈ suf then ∃ e, Parse.word_bytes p s = ok (.Err e,p) else
      ∃ (w : alloc.vec.Vec Std.U8) (c : Std.Usize), Parse.word_bytes p s = ok (.Ok (some w),{ p with consumed := c }) ∧ w.val = pre ++ suf ∧
        c.val = p.consumed.val + 1 := by
  by_cases empty : pre = []
  · subst empty
    rw [List.nil_append] at is
    have noted := h s is
    have here : mark <+: Slice.val s ∨ whole <+: Slice.val s := by
      rcases known with rfl | ⟨rfl,-⟩
      · exact .inl (by rw [is]; exact List.prefix_append ..)
      · exact .inr (by rw [is]; exact List.prefix_append ..)
    have read := bytes_exact p s m suf (known.imp id (·.1)) is noted room
    have start (r q) (run : Parse.bytes p s = ok (r,q)) : Parse.word_bytes p s = (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          if core.option.Option.is_some val then ok (core.result.Result.Ok val,q) else Parse.joined_bytes q s
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame String) residual
          ok (r1,q)) := by
      unfold Parse.word_bytes
      rw [ite_eq_left noted.1]
      simp only [token_exact,here,decide_true,ite_true,bind_ok,run,uncurry]
      rfl
    split
    · next nul =>
      rw [ite_eq_left nul] at read
      obtain ⟨e,read⟩ := read
      exact ⟨e,by simp [start _ _ read,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]⟩
    · next nul =>
      rw [ite_eq_right nul] at read
      obtain ⟨w,c,read,wv,cv⟩ := read
      exact ⟨w,c,by simp [start _ _ read,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.is_some],by simpa using wv,cv⟩
  · obtain rfl : m = mark := known.resolve_right fun k => empty k.2
    obtain ⟨on,i,run,out⟩ := plain_ empty
    have start : Parse.word_bytes p s = Parse.joined_bytes p s := by
      have none_ := other p s ⟨on,i,run,out⟩
      unfold Parse.word_bytes
      rw [ite_eq_left on]
      simp only [token_exact,bind_ok]
      split
      · simp [none_,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.is_some]
      · simp [core.option.Option.is_some]
    obtain ⟨q,t,cut,qv,tv⟩ := embedded_exact s pre (digits suf) is (fun d k => (plain suf d k).2)
    have some_ : core.str.Str.is_empty q = ok false := by
      simp only [core.str.Str.is_empty]
      rw [show (Slice.val q).isEmpty = false by rw [qv]; simpa using empty]
    have read := bytes_exact p t mark suf (.inl rfl) tv (h t tv) room
    have size : pre.length + suf.length ≤ Std.Usize.max := by
      have a := Slice.length_ineq s
      have b := congrArg List.length is
      simp only [List.length_append,count,mark_length] at b
      omega
    rw [start]
    split
    · next nul =>
      rw [ite_eq_left nul] at read
      obtain ⟨e,read⟩ := read
      exact ⟨e,by simp [Parse.joined_bytes,cut,some_,uncurry,read,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]⟩
    · next nul =>
      rw [ite_eq_right nul] at read
      obtain ⟨w,c,read,wv,cv⟩ := read
      obtain ⟨v,copy,vv⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 (q : Slice Std.U8) (fun _ _ => rfl))
      have vv : v.val = pre := by rw [← qv]; exact (congrArg Slice.val vv).symm
      have dv : (alloc.vec.Vec.deref w).val = suf := (Slice.from_val ..).trans wv
      obtain ⟨u,more,uv⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v (alloc.vec.Vec.deref w) (fun _ _ => rfl)
        (by rw [vv,dv]; exact size))
      refine ⟨u,c,?_,by rw [uv,vv,dv],cv⟩
      unfold Parse.joined_bytes
      simp only [cut,some_,uncurry,read,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false]
      refine (Straight.pass (x := (q : Slice Std.U8)) rfl _).trans ?_
      refine (Straight.pass copy _).trans ?_
      exact (Straight.pass more _).trans rfl

/-- Reading ends well exactly when every native token was read. -/
theorem finish_exact (p : Parse) : ∃ r, Parse.finish p = ok r ∧ (r = .Ok () ↔ p.tokens.val.length = p.consumed.val) := by
  have len : alloc.vec.Vec.len p.tokens = p.consumed ↔ p.tokens.val.length = p.consumed.val := by
    rw [UScalar.eq_equiv]; simp
  unfold Parse.finish
  by_cases h : alloc.vec.Vec.len p.tokens = p.consumed
  · exact ⟨.Ok (),by simp [h],⟨fun _ => len.mp h,fun _ => rfl⟩⟩
  · have text := OwnedText.owned "a non-UTF-8 argument was used where native filename bytes are unsupported" (by rw [U32.max_eq]; decide +kernel)
    refine ⟨.Err "a non-UTF-8 argument was used where native filename bytes are unsupported",?_,⟨fun e => (nomatch e),fun e => absurd (len.mpr e) h⟩⟩
    dsimp only
    rw [show (alloc.vec.Vec.len p.tokens != p.consumed) = true by simpa using h]
    simp only [ite_true,toStrChunks_eq]
    exact Straight.pass text _

end NativeReads

open NativeReads
#print axioms bytes_exact
#print axioms word_exact
#print axioms finish_exact
