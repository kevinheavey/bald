import PeDefinition
import DefinitionLexes
import ByteText
import StubBytes
import Straight
import LoopRounds
import OpenHead

/-! **Bald cuts a definition file into the same tokens as the Lean linker**, one line at a time. -/
open Aeneas Aeneas.Std Result bald_pe_definition
open ByteText (text)
open DefinitionLexes
open PeLink.Link.Definition (stops blank)
namespace DefinitionTokens
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev chars (l : List Std.U8) : List Char := l.map fun b => Char.ofNat b.val

/-- What a token stands for. -/
def view (t : Token) : PeLink.Link.Definition.Token :=
  match t with
  | .Word s q => .word (text (show Slice Std.U8 from s).val) q
  | .Equal => .equal
  | .EqualEqual => .twice
  | .Comma => .comma

/-- What ends a word. -/
def ends (b : Std.U8) : Bool := stops (Char.ofNat b.val)

private theorem ends_all : ∀ n : Fin 256, stops (Char.ofNat n.val) = decide (n.val = 32 ∨ n.val = 9 ∨ n.val = 13 ∨ n.val = 10 ∨ n.val = 11 ∨ n.val = 61 ∨ n.val = 44 ∨ n.val = 59) := by
  decide +kernel

theorem ends_iff (b : Std.U8) : ends b = decide (b.val = 32 ∨ b.val = 9 ∨ b.val = 13 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 61 ∨ b.val = 44 ∨ b.val = 59) :=
  ends_all ⟨b.val,ByteText.low b⟩

/-! ### The table -/

/-- A loop with a number that counts up and a table. -/
private theorem counts {α : Type} {body : α × Std.Usize → Result (ControlFlow (α × Std.Usize) α)} (P : Nat → α → Prop) (top : Nat)
    (more : ∀ t (k : Std.Usize), k.val < top → P k.val t → ∃ s, body (t,k) = ok (.cont s) ∧ s.2.val = k.val+1 ∧ P (k.val+1) s.1)
    (last : ∀ t (k : Std.Usize), k.val = top → body (t,k) = ok (.done t)) :
    ∀ n t (k : Std.Usize), top-k.val = n → k.val ≤ top → P k.val t → ∃ t', loop body (t,k) = ok t' ∧ P top t' := by
  intro n
  induction n with
  | zero =>
    intro t k e le p
    have : k.val = top := by omega
    exact ⟨t,LoopRounds.last (last t k this),this ▸ p⟩
  | succ n ih =>
    intro t k e le p
    obtain ⟨⟨t',k'⟩,run,kv,p'⟩ := more t k (by omega) p
    dsimp only at kv p'
    obtain ⟨t'',rest,q⟩ := ih t' k' (by omega) (by omega) (by rw [kv]; exact p')
    exact ⟨t'',by rw [LoopRounds.more run]; exact rest,q⟩

/-- The same, as a goal about a table that is not known yet. -/
private theorem counted {α : Type} {body : α × Std.Usize → Result (ControlFlow (α × Std.Usize) α)} (P : Nat → α → Prop) (top : Nat) {Q : α → Prop} {t : α} {k : Std.Usize}
    (start : k.val = 0) (first : P 0 t) (done_ : ∀ t, P top t → Q t)
    (more : ∀ t (k : Std.Usize), k.val < top → P k.val t → ∃ s, body (t,k) = ok (.cont s) ∧ s.2.val = k.val+1 ∧ P (k.val+1) s.1)
    (last : ∀ t (k : Std.Usize), k.val = top → body (t,k) = ok (.done t)) : ∃ t', loop body (t,k) = ok t' ∧ Q t' := by
  obtain ⟨t',run,p⟩ := counts P top more last _ t k rfl (by omega) (by rw [start]; exact first)
  exact ⟨t',run,done_ t' p⟩

private theorem cont_then {α σ β : Type} {m : Result α} {f : α → Result (ControlFlow σ β)} (R : α → Prop) {Q : σ → Prop} (h : ∃ x, m = ok x ∧ R x)
    (next : ∀ x, R x → ∃ s, f x = ok (.cont s) ∧ Q s) : ∃ s, (m >>= f) = ok (.cont s) ∧ Q s := by
  obtain ⟨x,run,r⟩ := h
  obtain ⟨s,then_,q⟩ := next x r
  exact ⟨s,by rw [Straight.pass run]; exact then_,q⟩

/-- What the first row of the table has at a byte. -/
private def held (t : Array (Array Bool 256#usize) 2#usize) (b : Nat) : Option Bool := (t.val[0]?).bind fun row => row.val[b]?

private def Filled (n : Nat) (t : Array (Array Bool 256#usize) 2#usize) : Prop := ∀ b < n, held t b = some (stops (Char.ofNat b))

private theorem separator_exact (b : Std.U8) : separator b false = ok (decide (b.val = 32 ∨ b.val = 9 ∨ b.val = 13 ∨ b.val = 10 ∨ b.val = 11)) := by
  unfold separator
  simp only [Bool.false_eq_true,ite_false]
  split
  iterate 5 rfl
  rename_i h1 h2 h3 h4 h5
  have no : ¬ (b.val = 32 ∨ b.val = 9 ∨ b.val = 13 ∨ b.val = 10 ∨ b.val = 11) := by
    rintro (e | e | e | e | e)
    exacts [h1 (UScalar.eq_of_val_eq e),h2 (UScalar.eq_of_val_eq e),h3 (UScalar.eq_of_val_eq e),h4 (UScalar.eq_of_val_eq e),h5 (UScalar.eq_of_val_eq e)]
  rw [decide_eq_false no]

private theorem separator_some (b : Std.U8) : ∃ v, separator b true = ok v := by
  unfold separator core.num.U8.is_ascii_whitespace
  simp only [ite_true,bind_ok,bind_tc_ok]
  split <;> exact ⟨_,rfl⟩

private theorem word_some (b : Std.U8) : ∃ v, gnu_word_byte b = ok v := by
  unfold gnu_word_byte core.num.U8.is_ascii_alphanumeric
  simp only [bind_ok,bind_tc_ok]
  split
  · exact ⟨_,rfl⟩
  · split <;> exact ⟨_,rfl⟩

/-- One byte gets its mark. -/
private theorem marked {t : Array (Array Bool 256#usize) 2#usize} {f k : Std.Usize} (hf : f.val < 2) (hk : k.val < 256) (v : Bool) :
    ∃ row back row', Array.index_mut_usize t f = ok (row,back) ∧ Array.update row k v = ok row' ∧
      (∀ b, held (back row') b = if f.val = 0 ∧ b = k.val then some v else held t b) := by
  have l1 := t.property
  have fl : f.val < t.val.length := by rw [l1]; exact hf
  have rl : k.val < (t.val[f.val]).val.length := by rw [(t.val[f.val]).property]; exact hk
  refine ⟨t.val[f.val],t.set f,(t.val[f.val]).set k v,?_,?_,?_⟩
  · unfold Array.index_mut_usize Array.index_usize
    simp [List.getElem?_eq_getElem fl]
  · unfold Array.update
    simp [List.getElem?_eq_getElem rl]
    rfl
  · intro b
    unfold held
    rw [Array.set_val_eq]
    by_cases z : f.val = 0
    · have e : (t.val.set f.val ((t.val[f.val]).set k v))[0]? = some ((t.val[f.val]).set k v) := by rw [← z,List.getElem?_set_self fl]
      have o : t.val[0]? = some t.val[f.val] := by rw [← z,List.getElem?_eq_getElem fl]
      rw [e,o,Option.bind_some,Option.bind_some,Array.set_val_eq,List.getElem?_set]
      by_cases y : b = k.val
      · rw [ite_eq_left y.symm,ite_eq_left (by omega),ite_eq_left ⟨z,y⟩]
      · rw [ite_eq_right (fun h => y h.symm),ite_eq_right (fun h => y h.2)]
    · rw [List.getElem?_set_ne (by omega),ite_eq_right (fun h => z h.1)]

/-- **The table that Bald looks bytes up in.** Its first row is for LLD. -/
theorem table_exact : ∃ t row, WORD_END = ok t ∧ Array.index_usize t 0#usize = ok row ∧ ∀ c : Std.U8, Array.index_usize row (UScalar.cast .Usize c) = ok (ends c) := by
  have made : ∃ t, WORD_END = ok t ∧ Filled 256 t := by
    unfold WORD_END
    open_loops
    dsimp only
    refine counted (fun k t => k = 0 ∨ Filled 256 t) 2 rfl (.inl rfl) (fun t p => p.resolve_left (by decide)) (fun t f lt p => ?_) (fun t k e => ?_)
    · have here : f < 2#usize := by simpa [UScalar.lt_equiv] using lt
      obtain ⟨g,g1,g2,gv⟩ := Straight.plusSize f 1#usize (by scalar_tac)
      open_round
      simp only [here,ite_true]
      refine cont_then (Filled 256) ?_ fun t' q => ⟨(t',g),by simp only [g1,g2,lift,bind_ok,bind_tc_ok],gv,.inr q⟩
      open_loops
      refine counted (fun k t => (f.val = 0 → Filled k t) ∧ (f.val = 1 → Filled 256 t)) 256 rfl ⟨fun _ b lt => absurd lt (by simp),fun e => p.resolve_left (by omega)⟩
        (fun t q => ?_) (fun t k lt p => ?_) (fun t k e => ?_)
      · rcases (by omega : f.val = 0 ∨ f.val = 1) with h | h; exacts [q.1 h,q.2 h]
      · open_round
        have here : k < 256#usize := by simpa [UScalar.lt_equiv] using lt
        obtain ⟨k',k1,k2,kv⟩ := Straight.plusSize k 1#usize (by scalar_tac)
        have small : (UScalar.cast .U8 k : Std.U8).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using lt)
        rcases (by omega : f.val = 0 ∨ f.val = 1) with z | z
        · have no : ¬ f = 1#usize := fun e => by rw [e] at z; simp at z
          obtain ⟨row,back,row',a1,a2,a3⟩ := marked (t := t) (f := f) (by omega) lt (ends (UScalar.cast .U8 k))
          have filled : Filled (k.val+1) (back row') := by
            intro b lt'
            rw [a3]
            by_cases y : b = k.val
            · rw [ite_eq_left ⟨z,y⟩,y,ends,small]
            · rw [ite_eq_right (fun h => y h.2)]; exact p.1 z b (by omega)
          refine ⟨(back row',k'),?_,kv,fun _ => filled,fun e => absurd e (by omega)⟩
          simp only [here,ite_true,lift,separator_exact,no,decide_false,Bool.false_eq_true,ite_false,a1,k1,k2,bind_ok,bind_tc_ok,uncurry_apply_pair]
          generalize UScalar.cast .U8 k = i at *
          by_cases w : i.val = 32 ∨ i.val = 9 ∨ i.val = 13 ∨ i.val = 10 ∨ i.val = 11
          · have : ends i = true := by rw [ends_iff,decide_eq_true_eq]; omega
            rw [this] at a2
            simp only [w,decide_true,ite_true,a2,bind_ok,bind_tc_ok]
          · simp only [w,decide_false,Bool.false_eq_true,ite_false]
            split
            iterate 3 (rw [show ends _ = true from rfl] at a2; simp only [a2,bind_ok,bind_tc_ok])
            rename_i h1 h2 h3
            have : ends i = false := by
              rw [ends_iff,decide_eq_false_iff_not]
              have h1 : i.val ≠ 61 := fun e => h1 (UScalar.eq_of_val_eq e)
              have h2 : i.val ≠ 44 := fun e => h2 (UScalar.eq_of_val_eq e)
              have h3 : i.val ≠ 59 := fun e => h3 (UScalar.eq_of_val_eq e)
              omega
            rw [this] at a2
            simp only [a2,bind_ok,bind_tc_ok]
        · have yes : f = 1#usize := UScalar.eq_of_val_eq z
          obtain ⟨s1,e1⟩ := separator_some (UScalar.cast .U8 k)
          obtain ⟨s2,e2⟩ := word_some (UScalar.cast .U8 k)
          have fin (v : Bool) : ∃ s, (do
              let (a,back) ← Array.index_mut_usize t f
              let a1 ← Array.update a k v
              let b ← k + 1#usize
              (ok (ControlFlow.cont (back a1,b)) : Result (ControlFlow _ (Array (Array Bool 256#usize) 2#usize)))) = ok (.cont s) ∧ s.2.val = k.val+1 ∧ (f.val = 0 → Filled (k.val+1) s.1) ∧ (f.val = 1 → Filled 256 s.1) := by
            obtain ⟨row,back,row',a1,a2,a3⟩ := marked (t := t) (f := f) (by omega) lt v
            refine ⟨(back row',k'),by simp only [a1,a2,k1,bind_ok,bind_tc_ok,uncurry_apply_pair],kv,fun e => absurd e (by omega),fun _ b lt => ?_⟩
            rw [a3,ite_eq_right (fun h => by omega)]
            exact p.2 z b lt
          simp only [k1,bind_ok,bind_tc_ok] at fin
          rw [yes] at fin ⊢
          simp only [here,ite_true,lift,decide_true,e1,e2,k1,k2,bind_ok,bind_tc_ok]
          repeat' split
          all_goals (simp only [bind_ok,bind_tc_ok]; exact fin _)
      · have : ¬ k < 256#usize := by simp [UScalar.lt_equiv,e]
        open_round
        simp [this]
    · have : ¬ k < 2#usize := by simp [UScalar.lt_equiv,e]
      open_round
      simp [this]
  obtain ⟨t,run,filled⟩ := made
  have l1 := t.property
  have fl : 0 < t.val.length := by rw [l1]; decide
  refine ⟨t,t.val[0],run,?_,fun c => ?_⟩
  · unfold Array.index_usize; simp [List.getElem?_eq_getElem fl]
  · have cv : (UScalar.cast .Usize c : Std.Usize).val = c.val := by simp
    have small := ByteText.low c
    have := filled c.val small
    unfold held at this
    rw [List.getElem?_eq_getElem fl,Option.bind_some] at this
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp this
    obtain ⟨x,run,xv⟩ := Straight.result (Array.index_usize_spec (t.val[0]) (UScalar.cast .Usize c) (by rw [cv]; exact lt))
    rw [run,xv]
    simp only [cv,is]; rfl

#print axioms table_exact

/-! ### Loops that look for a byte -/

/-- Whatever a computation returns is good. -/
def Post {α : Type} (good : α → Prop) (m : Result α) : Prop := ∀ r, m = ok r → good r

private theorem back {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | _ => simp_all

theorem Post.done {α : Type} {good : α → Prop} {r : α} (h : good r) : Post good (ok r) := fun x e => by
  have e : r = x := by simpa using e
  rw [← e]; exact h

theorem Post.after {α β : Type} {good : β → Prop} (R : α → Prop) {m : Result α} {f : α → Result β} (h : ∃ x, m = ok x ∧ R x) (next : ∀ x, R x → Post good (f x)) :
    Post good (m >>= f) := by
  obtain ⟨x,run,r⟩ := h
  rw [Straight.pass run]; exact next x r

/-- For a result that nothing depends on. -/
theorem Post.any {α β : Type} {good : β → Prop} {m : Result α} {f : α → Result β} (next : ∀ x, Post good (f x)) : Post good (m >>= f) := by
  intro r e
  obtain ⟨x,_,e⟩ := back e
  exact next x r e

theorem Post.run {α β : Type} {good : β → Prop} {m : Result α} {f : α → Result β} (next : ∀ x, m = ok x → Post good (f x)) : Post good (m >>= f) := by
  intro r e
  obtain ⟨x,ran,e⟩ := back e
  exact next x ran r e

/-- The first byte from `start` on that has `stop`, or the end. -/
structure Found (l : List Std.U8) (stop : Std.U8 → Bool) (start e : Nat) : Prop where
  after : start ≤ e
  within : e ≤ l.length
  none_ : ∀ x ∈ (l.drop start).take (e-start), stop x = false
  last : ∀ x, (l.drop e).head? = some x → stop x = true

private theorem seek (l : Slice Std.U8) (stop : Std.U8 → Bool) {body : Std.Usize → Result (ControlFlow Std.Usize Std.Usize)}
    (here : ∀ (k : Std.Usize) (lt : k.val < l.val.length), stop l.val[k.val] = true → body k = ok (.done k))
    (next : ∀ (k : Std.Usize) (lt : k.val < l.val.length), stop l.val[k.val] = false → ∃ k', body k = ok (.cont k') ∧ k'.val = k.val+1)
    (out : ∀ k : Std.Usize, k.val = l.val.length → body k = ok (.done k)) :
    ∀ n (k : Std.Usize), l.val.length-k.val = n → k.val ≤ l.val.length → ∃ e, loop body k = ok e ∧ Found l.val stop k.val e.val := by
  intro n
  induction n with
  | zero =>
    intro k eq le
    have : k.val = l.val.length := by omega
    exact ⟨k,LoopRounds.last (out k this),Nat.le_refl _,le,by simp,by rw [this,List.drop_length]; simp⟩
  | succ n ih =>
    intro k eq le
    have lt : k.val < l.val.length := by omega
    cases s : stop l.val[k.val] with
    | true =>
      refine ⟨k,LoopRounds.last (here k lt s),Nat.le_refl _,le,by simp,fun x e => ?_⟩
      rw [List.drop_eq_getElem_cons lt] at e; cases e; exact s
    | false =>
      obtain ⟨k',run,kv⟩ := next k lt s
      obtain ⟨e,rest,a,b,c,d⟩ := ih k' (by omega) (by omega)
      refine ⟨e,by rw [LoopRounds.more run]; exact rest,by omega,b,fun x m => ?_,d⟩
      rw [List.drop_eq_getElem_cons lt,show e.val-k.val = (e.val-k'.val)+1 by omega,List.take_succ_cons] at m
      rcases List.mem_cons.mp m with rfl | m
      · exact s
      · rw [kv] at c; exact c x (by rw [show e.val-(k.val+1) = e.val-k'.val by omega]; exact m)

/-! ### One token -/

abbrev Tokens := alloc.vec.Vec (Std.Usize × Token)

/-- The tokens grew by those that the Lean linker finds between two places. -/
def Went (l : List Std.U8) (start : Nat) (old new : List (Std.Usize × Token)) (e : Nat) : Prop :=
  start < e ∧ e ≤ l.length ∧ ∃ more, new = old ++ more ∧ ∀ ts, Lexes (chars (l.drop e)) ts → Lexes (chars (l.drop start)) (more.map (view ·.2) ++ ts)

def Round (l : List Std.U8) (start : Nat) (old : Tokens) : ControlFlow (Std.Usize × Tokens × Std.Usize) (core.result.Result (Tokens × Std.Usize × Std.Usize) anyhow.Error) → Prop
  | .cont (_,new,e) => Went l start old.val new.val e.val
  | .done (.Ok (new,e,_)) => Went l start old.val new.val e.val
  | .done (.Err _) => True

/-- A blank. -/
private theorem went_blank {l : List Std.U8} {start e : Nat} (lt : start < l.length) (after : e = start+1) {b : Std.U8} (is : b = l[start])
    (blank_ : b.val = 32 ∨ b.val = 9 ∨ b.val = 13 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12) (old : List (Std.Usize × Token)) : Went l start old old e := by
  refine ⟨by omega,by omega,[],by simp,fun ts h => ?_⟩
  rw [List.drop_eq_getElem_cons lt,← is,chars,List.map_cons]
  refine Lexes.skip ?_ (by rw [after] at h; exact h)
  rcases blank_ with v | v | v | v | v | v <;> rw [v] <;> decide

private theorem pushed {old new : Tokens} {x : Std.Usize × Token} (h : alloc.vec.Vec.push old x = ok new) : new.val = old.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [Result.ok.injEq] at h
    rw [← h]; simp
  · simp at h

/-- The bytes of a word, and what follows them. -/
private theorem parts {l : List Std.U8} {stop : Std.U8 → Bool} {k e : Nat} (f : Found l stop k e) : l.drop k = (l.drop k).take (e-k) ++ l.drop e := by
  have := f.after
  conv => lhs; rw [← List.take_append_drop (e-k) (l.drop k),List.drop_drop,show k+(e-k) = e by omega]

/-- A word goes to the next byte that ends one. -/
private theorem word_round {l : Slice Std.U8} {n start : Std.Usize} {old : Tokens} (lt : start.val < l.val.length) (plain : ends l.val[start.val] = false)
    (f : l.val[start.val].val ≠ 12) (q : l.val[start.val].val ≠ 34) {m : Result Std.Usize} (found : ∃ e, m = ok e ∧ Found l.val ends start.val e.val) :
    Post (Round l.val start.val old) (do
      let k ← m
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l {start := start, «end» := k}
      let w ← bstr.ext_slice.ByteSlice.as_bstr.default SliceU8.Insts.BstrExt_sliceByteSlice s
      let new ← alloc.vec.Vec.push old (n,Token.Word w false)
      ok (.cont (n,new,k))) := by
  refine Post.after _ found fun e fe => ?_
  obtain ⟨s,cut,sv⟩ := Stub.middle l start e fe.after fe.within
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l {start := start, «end» := e} = ok s := cut
  refine Post.after (· = s) ⟨s,cut,rfl⟩ fun x same => ?_
  rw [show x = s from same]
  refine Post.after (· = s) ⟨s,rfl,rfl⟩ fun x same => ?_
  rw [show x = s from same]
  refine Post.run fun new ran => Post.done ?_
  have grew := pushed ran
  -- The first byte does not end the word, so the word is not empty.
  have some_ : start.val < e.val := by
    refine Nat.lt_of_le_of_ne fe.after fun same => ?_
    have := fe.last l.val[start.val] (by rw [← same,List.drop_eq_getElem_cons lt]; rfl)
    rw [plain] at this; cases this
  refine ⟨some_,fe.within,[(n,Token.Word s false)],grew,fun ts h => ?_⟩
  have whole := parts fe
  rw [← sv] at whole
  have first : s.val = l.val[start.val] :: s.val.tail := by
    rw [sv,List.drop_eq_getElem_cons lt,show e.val-start.val = (e.val-start.val-1)+1 by omega]; rfl
  rw [whole,chars,List.map_append]
  have := Lexes.plain (c := Char.ofNat l.val[start.val].val) (w := chars s.val.tail) (cs := chars (l.val.drop e.val)) (ts := ts) ?_ ?_ ?_ ?_ h
  · have same : view (Token.Word s false) = .word (String.ofList (Char.ofNat l.val[start.val].val :: chars s.val.tail)) false := by
      show PeLink.Link.Definition.Token.word (String.ofList (chars s.val)) false = _
      rw [first]; rfl
    show Lexes _ (view (Token.Word s false) :: ts)
    rw [same,first]; exact this
  · intro x m
    have m : x ∈ chars s.val := by rw [first]; exact m
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
    rw [sv] at mem
    exact fe.none_ b mem
  · intro e; rw [ByteText.is_char] at e; exact f e
  · intro e; rw [ByteText.is_char] at e; exact q e
  · intro x e
    rw [chars,List.head?_map] at e
    obtain ⟨b,h1,rfl⟩ := Option.map_eq_some_iff.mp e
    exact fe.last b h1

/-- Close a goal about a loop that goes to the end of a word. -/
local macro "to_end" l:ident lt:ident : tactic => `(tactic| (
  obtain ⟨table,row,made,top,marks⟩ := table_exact
  open_loops
  refine seek $l ends (fun k here s => ?_) (fun k here s => ?_) (fun k e => ?_) _ _ rfl (Nat.le_of_lt $lt)
  · obtain ⟨c,read,cv⟩ := Straight.result (Slice.index_usize_spec $l k here)
    have inside : k < Slice.len $l := by simpa [UScalar.lt_equiv] using here
    have yes := marks c
    rw [show ends c = true from cv ▸ s] at yes
    have zero : core.convert.num.FromUsizeBool.from false = 0#usize := rfl
    open_round
    simp only [inside,ite_true,made,read,lift,zero,top,yes,bind_ok,bind_tc_ok]
  · obtain ⟨c,read,cv⟩ := Straight.result (Slice.index_usize_spec $l k here)
    have inside : k < Slice.len $l := by simpa [UScalar.lt_equiv] using here
    have yes := marks c
    rw [show ends c = false from cv ▸ s] at yes
    have zero : core.convert.num.FromUsizeBool.from false = 0#usize := rfl
    obtain ⟨k',p1,p2,kv⟩ := Straight.plusSize k 1#usize (by have := Slice.property $l; scalar_tac)
    refine ⟨k',?_,kv⟩
    open_round
    simp only [inside,ite_true,made,read,lift,zero,top,yes,p1,p2,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  · have outside : ¬ k < Slice.len $l := by simp [UScalar.lt_equiv,e]
    open_round
    simp only [outside,ite_false]))

/-- Where a byte is first. -/
private theorem find_exact (s : Slice Std.U8) (b : Std.U8) : ∃ o, bstr.ext_slice.ByteSlice.find_byte.default SliceU8.Insts.BstrExt_sliceByteSlice s b = ok o ∧
    ((∃ k : Std.Usize, o = some k ∧ ∃ w u, s.val = w ++ b :: u ∧ b ∉ w ∧ k.val = w.length) ∨ o = none ∧ b ∉ s.val) := by
  unfold bstr.ext_slice.ByteSlice.find_byte.default
  refine ⟨_,Straight.pass (x := s) rfl _,?_⟩
  by_cases h : s.val.findIdx (· == b) < s.val.length
  · left
    have at_ : s.val[s.val.findIdx (· == b)] = b := by simpa using List.findIdx_getElem (w := h)
    refine ⟨_,dite_eq_left h,s.val.take (s.val.findIdx (· == b)),s.val.drop (s.val.findIdx (· == b)+1),?_,fun mem => ?_,?_⟩
    · conv => lhs; rw [← List.take_append_drop (s.val.findIdx (· == b)) s.val,List.drop_eq_getElem_cons h,at_]
    · obtain ⟨i,lt,is⟩ := List.getElem_of_mem mem
      rw [List.length_take] at lt
      rw [List.getElem_take] at is
      have := List.not_of_lt_findIdx (p := (· == b)) (xs := s.val) (i := i) (by omega)
      simp [is] at this
    · rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]; rfl
  · right
    exact ⟨dite_eq_right h,fun mem => h (List.findIdx_lt_length_of_exists ⟨b,mem,by simp⟩)⟩

/-- Close a goal about a loop that goes to a quotation mark. -/
local macro "to_quote" l:ident : tactic => `(tactic| (
  open_loops
  refine seek $l (· == 34#u8) (fun k here s => ?_) (fun k here s => ?_) (fun k e => ?_) _ _ rfl (by omega)
  · obtain ⟨c,read,cv⟩ := Straight.result (Slice.index_usize_spec $l k here)
    have inside : k < Slice.len $l := by simpa [UScalar.lt_equiv] using here
    have is : c = 34#u8 := by rw [cv]; exact beq_iff_eq.mp s
    open_round
    simp only [show (⟨34#8⟩ : Std.U8) = 34#u8 from rfl,inside,ite_true,read,is,bne_self_eq_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  · obtain ⟨c,read,cv⟩ := Straight.result (Slice.index_usize_spec $l k here)
    have inside : k < Slice.len $l := by simpa [UScalar.lt_equiv] using here
    have is : (c != 34#u8) = true := by rw [cv,bne]; exact congrArg Bool.not s
    obtain ⟨k',p1,p2,kv⟩ := Straight.plusSize k 1#usize (by have := Slice.property $l; scalar_tac)
    refine ⟨k',?_,kv⟩
    open_round
    simp only [show (⟨34#8⟩ : Std.U8) = 34#u8 from rfl,inside,ite_true,read,is,lift,p1,p2,bind_ok,bind_tc_ok]
  · have outside : ¬ k < Slice.len $l := by simp [UScalar.lt_equiv,e]
    open_round
    simp only [outside,ite_false]))

/-- The loop over a line, and what one round of it does. -/
theorem rounds_exact (source : Str) (l : Slice Std.U8) : ∃ body, (∀ n, lex_line false source n l = loop body (n,alloc.vec.Vec.new _,0#usize)) ∧
    (∀ (n : Std.Usize) (old : Tokens) (start : Std.Usize), start.val < l.val.length → Post (Round l.val start.val old) (body (n,old,start))) ∧
    ∀ (n : Std.Usize) (old : Tokens) (start : Std.Usize), ¬ start < l.len → body (n,old,start) = ok (.done (.Ok (old,start,n))) := by
  refine ⟨_,fun n => by unfold lex_line; open_loops; rfl,fun n old start lt => ?_,fun n old start out => by open_round; simp only [out,ite_false]⟩
  open_round
  have here : start < l.len := by simpa [UScalar.lt_equiv] using lt
  obtain ⟨b,read,bv⟩ := Straight.result (Slice.index_usize_spec l start lt)
  obtain ⟨k1,p1,p2,k1v⟩ := Straight.plusSize start 1#usize (by have := l.property; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at k1v
  simp only [here,ite_true,read,p1,p2,lift,separator_exact,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
  split
  · rename_i e
    first
      | exact Post.done (went_blank lt k1v bv (by rw [e]; decide) _)
      | exact Post.any fun _ => Post.done (went_blank lt k1v bv (by rw [e]; decide) _)
  rename_i no10
  split
  · rename_i e
    exact Post.done (went_blank lt k1v bv (by have := of_decide_eq_true e; omega) _)
  rename_i no
  split
  · rename_i e
    exact Post.done (went_blank lt k1v bv (by rw [e]; decide) _)
  rename_i no12
  have size : (Slice.len l).val = l.val.length := by simp
  -- What the Lean linker sees at this place.
  have view_ : chars (l.val.drop start.val) = Char.ofNat b.val :: chars (l.val.drop (start.val+1)) := by
    rw [List.drop_eq_getElem_cons lt,← bv]; rfl
  split
  · -- A comment
    obtain ⟨s,cut,sv⟩ := Stub.tail l start (by omega)
    refine Post.after (· = s) ⟨s,cut,rfl⟩ fun x same => ?_
    rw [show x = s from same]
    have rest : s.val = 59#u8 :: l.val.drop (start.val+1) := by rw [sv,List.drop_eq_getElem_cons lt,← bv]; rfl
    -- Where the line ends.
    refine Post.after _ (find_exact s 10#u8) fun o found => ?_
    rcases found with ⟨k,rfl,w,u,whole,no',kv⟩ | ⟨rfl,no'⟩
    · obtain ⟨v,rfl⟩ : ∃ v, w = 59#u8 :: v := by
        rw [rest] at whole
        cases w with
        | nil => simp at whole
        | cons x w => simp only [List.cons_append,List.cons.injEq] at whole; exact ⟨w,by rw [whole.1]⟩
      have line : l.val.drop (start.val+1) = v ++ 10#u8 :: u := by rw [rest,List.cons_append,List.cons.injEq] at whole; exact whole.2
      have len := congrArg List.length line
      simp only [List.length_drop,List.length_append,List.length_cons] at len kv
      have bound := l.property
      obtain ⟨z1,a1,a2,z1v⟩ := Straight.plusSize start k (by omega)
      obtain ⟨z2,c1,c2,z2v⟩ := Straight.plusSize z1 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at z2v
      have after : u = l.val.drop z2.val := by
        rw [z2v,z1v,show start.val+k.val+1 = start.val+1+(v.length+1) by omega,← List.drop_drop,line]; simp
      have good : Went l.val start.val old.val old.val z2.val := by
        refine ⟨by omega,by omega,[],by simp,fun ts h => ?_⟩
        rw [view_,line]
        refine Lexes.comment ?_
        have skip : (chars (v ++ 10#u8 :: u)).dropWhile (· != '\n') = '\n' :: chars u := by
          rw [chars,List.map_append,List.dropWhile_append_of_pos]
          · rfl
          · intro x m
            obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
            have ne : y ≠ 10#u8 := fun e => no' (List.mem_cons_of_mem _ (e ▸ mem))
            have : Char.ofNat y.val ≠ '\n' := fun e => ne (UScalar.eq_of_val_eq ((ByteText.is_char y '\n').mp e))
            simpa using this
        rw [skip,after]
        exact Lexes.skip (by decide) h
      simp only [map_or_state,lex_line.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,a1,a2,c1,c2,lift,bind_ok,bind_tc_ok,uncurry_apply_pair]
      first
        | exact Post.done good
        | (simp only [Std.bind_assoc]
           refine Post.any fun _ => ?_
           simp only [bind_ok,bind_tc_ok,uncurry_apply_pair]
           exact Post.done good)
    · simp only [map_or_state,bind_ok,bind_tc_ok,uncurry_apply_pair]
      refine Post.done ⟨by omega,by omega,[],by simp,fun ts h => ?_⟩
      rw [view_]
      refine Lexes.comment ?_
      have skip : (chars (l.val.drop (start.val+1))).dropWhile (· != '\n') = [] := by
        have all : ∀ x ∈ chars (l.val.drop (start.val+1)), (x != '\n') = true := ?_
        · simpa using List.dropWhile_append_of_pos (l₂ := []) all
        intro x m
        obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
        have ne : y ≠ 10#u8 := fun e => no' (by rw [rest]; exact List.mem_cons_of_mem _ (e ▸ mem))
        have : Char.ofNat y.val ≠ '\n' := fun e => ne (UScalar.eq_of_val_eq ((ByteText.is_char y '\n').mp e))
        simpa using this
      rw [skip]
      rw [size,List.drop_length] at h; exact h
  · -- `=` or `==`
    refine Post.after (· = l.val[k1.val]?) ⟨_,by simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get],rfl⟩ fun o next => ?_
    refine Post.after (· = decide (o = some 61#u8)) ⟨_,?_,rfl⟩ fun v is => ?_
    · cases o with
      | none => simp only [core.option.PartialEqOption.eq]; rfl
      | some x =>
        simp only [core.option.PartialEqOption.eq,core.cmp.PartialEqShared,core.cmp.impls.PartialEqShared.eq,core.cmp.PartialEqU8,liftFun2,core.cmp.impls.PartialEqU8.eq,Option.some.injEq]
    have next : (l.val.drop (start.val+1)).head? = o := by rw [next,List.head?_drop,k1v]
    rw [show v = decide (o = some 61#u8) from is]
    by_cases twice : o = some 61#u8
    · simp only [twice,decide_true,ite_true]
      obtain ⟨u,more⟩ : ∃ u, l.val.drop (start.val+1) = 61#u8 :: u := by
        rw [twice] at next
        cases e : l.val.drop (start.val+1) with
        | nil => rw [e] at next; cases next
        | cons x u => rw [e] at next; cases next; exact ⟨u,rfl⟩
      have len := congrArg List.length more
      simp only [List.length_drop,List.length_cons] at len
      have after : u = l.val.drop (start.val+2) := by
        have := congrArg List.tail more
        rw [List.tail_drop] at this; exact this.symm
      obtain ⟨k2,q1,q2,k2v⟩ := Straight.plusSize start 2#usize (by have := l.property; simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at k2v
      refine Post.run fun new ran => ?_
      simp only [q1,q2,bind_ok,bind_tc_ok]
      refine Post.done ⟨by omega,by omega,[(n,.EqualEqual)],pushed ran,fun ts h => ?_⟩
      rw [view_,more,after]
      exact Lexes.twice (by rw [k2v] at h; exact h)
    · simp only [twice,decide_false,Bool.false_eq_true,ite_false]
      refine Post.run fun new ran => Post.done ⟨by omega,by omega,[(n,.Equal)],pushed ran,fun ts h => ?_⟩
      rw [view_]
      refine Lexes.equal ?_ (by rw [k1v] at h; exact h)
      rw [chars,List.head?_map,next]
      intro e
      obtain ⟨x,ox,xv⟩ := Option.map_eq_some_iff.mp e
      have value : x.val = 61 := (ByteText.is_char x '=').mp xv
      exact twice (ox.trans (congrArg some (UScalar.eq_of_val_eq value)))
  · -- A comma
    refine Post.run fun new ran => Post.done ⟨by omega,by omega,[(n,.Comma)],pushed ran,fun ts h => ?_⟩
    rw [view_]
    exact Lexes.comma (by rw [k1v] at h; exact h)
  · -- A quotation
    split
    case isFalse no => exact absurd rfl no
    refine Post.after (fun e : Std.Usize => Found l.val (· == 34#u8) k1.val e.val) ?_ fun e fe => ?_
    · to_quote l
    have bound := l.property
    have after := fe.after
    have within := fe.within
    by_cases last : e = l.len
    · -- It does not end.
      simp only [last,ite_true]
      exact Post.any fun _ => Post.any fun _ => Post.any fun _ => Post.any fun _ => Post.done trivial
    simp only [last,ite_false]
    have inside : e.val < l.val.length := by
      refine Nat.lt_of_le_of_ne within fun same => last (UScalar.eq_of_val_eq (by rw [size]; exact same))
    obtain ⟨s,cut,sv⟩ := Stub.middle l k1 e after within
    refine Post.after (· = s) ⟨s,cut,rfl⟩ fun x same => ?_
    rw [show x = s from same]
    refine Post.after (· = s) ⟨s,rfl,rfl⟩ fun x same => ?_
    rw [show x = s from same]
    refine Post.run fun new ran => ?_
    refine Post.any fun _ => Post.any fun _ => Post.any fun _ => Post.any fun _ => ?_
    obtain ⟨z,a1,a2,zv⟩ := Straight.plusSize e 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at zv
    have good : Went l.val start.val old.val new.val z.val := by
      refine ⟨by omega,by omega,[(n,Token.Word s true)],pushed ran,fun ts h => ?_⟩
      have whole := parts fe
      have quote : l.val[e.val] = 34#u8 := beq_iff_eq.mp (fe.last _ (by rw [List.drop_eq_getElem_cons inside]; rfl))
      rw [← sv,List.drop_eq_getElem_cons inside,quote,k1v] at whole
      rw [view_,whole,chars,List.map_append]
      refine Lexes.quoted (w := chars s.val) (fun m => ?_) (by rw [zv] at h; exact h)
      obtain ⟨y,mem,e'⟩ := List.mem_map.mp m
      rw [sv] at mem
      have := fe.none_ y mem
      have value : y.val = 34 := (ByteText.is_char y '"').mp e'
      rw [show y = 34#u8 from UScalar.eq_of_val_eq value] at this
      simp at this
    first
      | (simp only [a2]; exact Post.done good)
      | (refine Post.any fun _ => ?_
         simp only [a1,bind_ok,bind_tc_ok]
         exact Post.done good)
  · -- An apostrophe is part of a word.
    refine word_round lt (by rw [← bv]; decide) (by rw [← bv]; decide) (by rw [← bv]; decide) ?_
    to_end l lt
  · rename_i h1 h2 h3 h4 h5
    have v1 : b.val ≠ 59 := fun e => h1 (UScalar.eq_of_val_eq e)
    have v2 : b.val ≠ 61 := fun e => h2 (UScalar.eq_of_val_eq e)
    have v3 : b.val ≠ 44 := fun e => h3 (UScalar.eq_of_val_eq e)
    have v4 : b.val ≠ 34 := fun e => h4 (UScalar.eq_of_val_eq e)
    have v5 : b.val ≠ 12 := fun e => no12 (UScalar.eq_of_val_eq e)
    have plain : ends b = false := by
      rw [ends_iff,decide_eq_false_iff_not]
      have : ¬ (b.val = 32 ∨ b.val = 9 ∨ b.val = 13 ∨ b.val = 10 ∨ b.val = 11) := fun e => no (decide_eq_true e)
      omega
    refine word_round lt (bv ▸ plain) (bv ▸ v5) (bv ▸ v4) ?_
    to_end l lt

private theorem Went.trans {l : List Std.U8} {a b c : Nat} {x y z : List (Std.Usize × Token)} (h : Went l a x y b) (k : Went l b y z c) : Went l a x z c := by
  obtain ⟨h1,_,m,rfl,h3⟩ := h
  obtain ⟨k1,k2,m',rfl,k3⟩ := k
  refine ⟨by omega,k2,m ++ m',by simp,fun ts t => ?_⟩
  rw [List.map_append,List.append_assoc]
  exact h3 _ (k3 ts t)

private theorem all_rounds {l : Slice Std.U8} {body} (round : ∀ (n : Std.Usize) (old : Tokens) (start : Std.Usize), start.val < l.val.length → Post (Round l.val start.val old) (body (n,old,start)))
    (stop : ∀ (n : Std.Usize) (old : Tokens) (start : Std.Usize), ¬ start < l.len → body (n,old,start) = ok (.done (.Ok (old,start,n)))) :
    ∀ size (n : Std.Usize) (old : Tokens) (start : Std.Usize), l.val.length-start.val = size →
    start.val < l.val.length → Post (fun r => match r with | .Ok (new,e,_) => Went l.val start.val old.val new.val e.val | .Err _ => True)
      (loop body (n,old,start)) := by
  intro size
  induction size using Nat.strong_induction_on with
  | _ size ih =>
    intro n old start eq lt r run
    rw [loop.eq_1] at run
    obtain ⟨step,ran,run⟩ := back run
    have good := round n old start lt step ran
    match step with
    | .done r' =>
      have : r' = r := by simpa using run
      subst this
      match r' with
      | .Err _ => trivial
      | .Ok (new,e,_) => exact good
    | .cont (n',old',start') =>
      have good : Went l.val start.val old.val old'.val start'.val := good
      have run : loop body (n',old',start') = ok r := run
      by_cases last : start'.val < l.val.length
      · have := ih _ (by have := good.1; omega) n' old' start' rfl last r run
        match r, this with
        | .Err _, _ => trivial
        | .Ok (new,e,_), rest => exact good.trans rest
      · have out : ¬ start' < l.len := by simpa [UScalar.lt_equiv] using last
        rw [LoopRounds.last (stop n' old' start' out)] at run
        have : core.result.Result.Ok (old',start',n') = r := by simpa using run
        subst this
        exact good

/-- **One line.** The Lean linker finds the same tokens in it, and goes on at the same place. -/
theorem line_exact {source : Str} {l : Slice Std.U8} {n m : Std.Usize} {tokens : Tokens} {e : Std.Usize} (some_ : l.val ≠ [])
    (run : lex_line false source n l = ok (.Ok (tokens,e,m))) :
    0 < e.val ∧ e.val ≤ l.val.length ∧ ∀ ts, Lexes (chars (l.val.drop e.val)) ts → Lexes (chars l.val) (tokens.val.map (view ·.2) ++ ts) := by
  have lt : (0#usize : Std.Usize).val < l.val.length := by
    cases h : l.val with
    | nil => exact absurd h some_
    | cons _ _ => simp
  obtain ⟨body,opened,round,stop⟩ := rounds_exact source l
  rw [opened] at run
  have good : Went l.val 0 [] tokens.val e.val := all_rounds round stop _ n (alloc.vec.Vec.new _) 0#usize rfl lt _ run
  obtain ⟨a,b,more,is,h⟩ := good
  refine ⟨a,b,fun ts t => ?_⟩
  have := h ts t
  rw [is]; simpa using this
#print axioms line_exact


end DefinitionTokens
