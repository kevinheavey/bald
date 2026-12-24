import LibraryScript
import Straight
import ScriptSplit

/-! Bald splits a library script into the words that the reference reads. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_script ScriptSplit
set_option linter.unusedSimpArgs false
namespace ScriptWords
open private closeComment from DynScriptParse

def chr (b : Std.U8) : Char := Char.ofNat b.val

/-- The characters of the text. -/
def chars (text : Slice Std.U8) : List Char := text.val.map chr

theorem length_chars (text : Slice Std.U8) : (chars text).length = text.val.length := by simp [chars]

theorem drop_chars {text : Slice Std.U8} {i : Nat} (h : i < text.val.length) :
    (chars text).drop i = chr text.val[i] :: (chars text).drop (i+1) := by
  rw [List.drop_eq_getElem_cons (by rw [length_chars]; exact h)]
  simp [chars]

theorem all_bytes {p : Std.U8 → Prop} (h : ∀ n : Fin 256, p ⟨BitVec.ofFin n⟩) (b : Std.U8) : p b := h b.bv.toFin

theorem ite_ok {c : Prop} [Decidable c] (a b : Bool) : (if c then (ok a : Result Bool) else ok b) = ok (if c then a else b) :=
  (apply_ite ok c a b).symm

theorem space_run (b : Std.U8) : is_space b = ok (space (chr b)) := by
  unfold is_space
  simp only [ite_ok]
  congr 1
  revert b
  apply all_bytes
  decide +kernel

theorem lower_run (b : Std.U8) : is_lower b = ok (chr b).isLower := by
  unfold is_lower
  simp only [ite_ok]
  congr 1
  revert b
  apply all_bytes
  decide +kernel

theorem name_run (b : Std.U8) : in_name b = ok (named (chr b)) := by
  unfold in_name
  rw [lower_run,bind_ok]
  simp only [ite_ok]
  congr 1
  revert b
  apply all_bytes
  decide +kernel

theorem byte (text : Slice Std.U8) (i : Std.Usize) (h : i.val < text.val.length) :
    ∃ b, Slice.index_usize text i = ok b ∧ text.val[i.val]? = some b ∧
      (chars text).drop i.val = chr b :: (chars text).drop (i.val+1) := by
  obtain ⟨b,run,e⟩ := Straight.result (Slice.index_usize_spec text i h)
  exact ⟨b,run,by rw [e,List.getElem?_eq_getElem h],by rw [e]; exact drop_chars h⟩

theorem bound (text : Slice Std.U8) : text.val.length ≤ Std.Usize.max := text.property

theorem after (p k : Std.Usize) (text : Slice Std.U8) (h : p.val + k.val ≤ text.val.length) :
    ∃ q, p + k = ok q ∧ Std.Usize.wrapping_add p k = q ∧ q.val = p.val + k.val := by
  obtain ⟨q,add,wrap,q_is⟩ := Straight.plusSize p k (by have := bound text; omega)
  exact ⟨q,add,wrap,q_is⟩

theorem no_more {text : Slice Std.U8} {i : Nat} (h : ¬ i < text.val.length) : (chars text).drop i = [] :=
  List.drop_eq_nil_of_le (by rw [length_chars]; omega)

/-- The end of a name. -/
theorem name_end_run (text : Slice Std.U8) (at_ : Std.Usize) (le : at_.val ≤ text.val.length) :
    ∃ e, name_end text at_ = ok e ∧ e.val ≤ text.val.length ∧
      ∃ n, (chars text).drop at_.val = n ++ (chars text).drop e.val ∧ e.val = at_.val + n.length ∧ (∀ c ∈ n, named c = true) ∧
        ∀ c, ((chars text).drop e.val).head? = some c → named c = false := by
  apply Straight.result
  unfold name_end name_end_loop
  apply loop.spec_decr_nat (fun p => text.val.length - p.val) (fun p => p.val ≤ text.val.length ∧
      ∃ n, (chars text).drop at_.val = n ++ (chars text).drop p.val ∧ p.val = at_.val + n.length ∧ ∀ c ∈ n, named c = true)
  · rintro p ⟨le,n,whole,len,all⟩
    unfold name_end_loop.body
    by_cases more : p.val < text.val.length
    · have c : p < Slice.len text := by simpa using more
      obtain ⟨b,read,_,d⟩ := byte text p more
      simp only [c,ite_true,read,bind_ok,name_run]
      by_cases yes : named (chr b) = true
      · obtain ⟨q,add,wrap,q_is⟩ := after p 1#usize text (by simpa using more)
        have q_is : q.val = p.val + 1 := by simpa using q_is
        simp only [yes,ite_true,add,wrap,lift,bind_ok,WP.spec_ok]
        refine ⟨⟨by omega,n ++ [chr b],?_,by simp; omega,?_⟩,by omega⟩
        · rw [whole,d,q_is]; simp
        · intro c m
          rcases List.mem_append.mp m with m | m
          · exact all c m
          · rw [List.mem_singleton.mp m]; exact yes
      · simp only [yes,Bool.false_eq_true,ite_false,WP.spec_ok]
        refine ⟨le,n,whole,len,all,fun c e => ?_⟩
        rw [d] at e
        cases e
        simpa using yes
    · have c : ¬ p < Slice.len text := by simpa using more
      simp only [c,ite_false,WP.spec_ok]
      refine ⟨le,n,whole,len,all,fun c e => ?_⟩
      rw [no_more more] at e
      cases e
  · exact ⟨le,[],by simp,by simp,by simp⟩

/-- The end of a comment depends on nothing after it. -/
theorem close_local {xs : List Char} {m : Nat} (h : closeComment xs = some m) :
    m ≤ xs.length ∧ ∀ ys, closeComment (xs.take m ++ ys) = some m := by
  fun_induction closeComment xs generalizing m with
  | case1 xs => cases h; exact ⟨by simp,fun ys => by simp [closeComment]⟩
  | case2 x xs other ih =>
    cases e : closeComment xs with
    | none => rw [e] at h; cases h
    | some k =>
      rw [e] at h
      cases h
      obtain ⟨le,same⟩ := ih e
      refine ⟨by simpa using le,fun ys => ?_⟩
      rw [List.take_succ_cons,List.cons_append,closeComment,same]
      · rfl
      · intro zs c e'
        subst c
        have pos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | p
          · exfalso
            revert e
            clear * -
            cases xs with
            | nil => simp [closeComment]
            | cons y ys => unfold closeComment; split <;> simp
          · exact p
        cases xs with
        | nil => simp [closeComment] at e
        | cons y ys =>
          obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
          simp only [List.take_succ_cons,List.cons_append,List.cons.injEq] at e'
          exact other ys rfl (by rw [e'.1])
  | case3 => cases h

/-- The bytes up to here are ASCII. -/
def Ascii (text : Slice Std.U8) (n : Nat) : Prop := ∀ b ∈ text.val.take n, b.val < 128

theorem Ascii.next {text : Slice Std.U8} {n : Nat} (h : Ascii text n) {b : Std.U8} (e : text.val[n]? = some b) (small : b.val < 128) :
    Ascii text (n+1) := by
  intro c m
  rw [List.take_add_one,e] at m
  rcases List.mem_append.mp m with m | m
  · exact h c m
  · have same : c = b := by simpa using m
    rw [same]; exact small

theorem star_eq (b : Std.U8) : b = 42#u8 ↔ chr b = '*' := by
  revert b; apply all_bytes; decide +kernel
theorem slash_eq (b : Std.U8) : b = 47#u8 ↔ chr b = '/' := by
  revert b; apply all_bytes; decide +kernel

/-- The end of a comment, if it has one and holds only ASCII. -/
theorem comment_run (text : Slice Std.U8) (at_ : Std.Usize) (le : at_.val ≤ text.val.length) (small : Ascii text at_.val) :
    ∃ r, comment text at_ = ok r ∧ ∀ e, r = some e → e.val ≤ text.val.length ∧ at_.val < e.val ∧ Ascii text e.val ∧
      ∃ body, (chars text).drop at_.val = body ++ (chars text).drop e.val ∧ Closed body := by
  suffices h : ∃ r, comment text at_ = ok r ∧ ∀ e, r = some e → e.val ≤ text.val.length ∧ at_.val < e.val ∧ Ascii text e.val ∧
      closeComment ((chars text).drop at_.val) = some (e.val - at_.val) by
    obtain ⟨r,run,out⟩ := h
    refine ⟨r,run,fun e is => ?_⟩
    obtain ⟨a,b,c,d⟩ := out e is
    refine ⟨a,b,c,((chars text).drop at_.val).take (e.val - at_.val),?_,?_⟩
    · conv => lhs; rw [← List.take_append_drop (e.val - at_.val) ((chars text).drop at_.val)]
      rw [List.drop_drop]
      congr 2
      omega
    · intro cs
      have l := close_local d
      rw [l.2 cs,List.length_take,Nat.min_eq_left l.1]
  apply Straight.result
  unfold comment comment_loop
  apply loop.spec_decr_nat (fun p => text.val.length - p.val) (fun p => p.val ≤ text.val.length ∧ at_.val ≤ p.val ∧ Ascii text p.val ∧
      ∀ m, closeComment ((chars text).drop p.val) = some m → closeComment ((chars text).drop at_.val) = some (p.val - at_.val + m))
  · rintro p ⟨le,low,small,steps⟩
    unfold comment_loop.body
    by_cases more : p.val < text.val.length
    · have c : p < Slice.len text := by simpa using more
      obtain ⟨b,read,b_is,d⟩ := byte text p more
      obtain ⟨q,add,wrap,q_is⟩ := after p 1#usize text (by simpa using more)
      have q_is : q.val = p.val + 1 := by simpa using q_is
      -- The loop goes on behind a character that does not close the comment.
      have go : b.val < 128 → (chr b = '*' → ((chars text).drop (p.val+1)).head? ≠ some '/') →
          (q.val ≤ text.val.length ∧ at_.val ≤ q.val ∧ Ascii text q.val ∧
            ∀ m, closeComment ((chars text).drop q.val) = some m → closeComment ((chars text).drop at_.val) = some (q.val - at_.val + m)) ∧
          text.val.length - q.val < text.val.length - p.val := by
        intro s open_
        refine ⟨⟨by omega,by omega,q_is ▸ small.next b_is s,fun m h => ?_⟩,by omega⟩
        rw [q_is] at h
        rw [steps (m+1) ?_]
        · congr 1; omega
        · rw [d]
          unfold closeComment
          split
          · rename_i x e
            obtain ⟨e1,e2⟩ := List.cons.inj e
            exact (open_ e1 (by rw [e2]; rfl)).elim
          · rename_i e
            obtain ⟨_,rfl⟩ := List.cons.inj e
            rw [h]; rfl
          · rename_i e
            cases e
      simp only [c,ite_true,read,bind_ok]
      by_cases star : b = 42#u8
      · simp only [star,ite_true,add,wrap,lift,bind_ok]
        by_cases more' : q.val < text.val.length
        · have c' : q < Slice.len text := by simpa using more'
          obtain ⟨b',read',b_is',d'⟩ := byte text q more'
          rw [q_is] at d' b_is'
          simp only [c',ite_true,read',bind_ok]
          by_cases slash : b' = 47#u8
          · obtain ⟨e,add2,wrap2,e_is⟩ := after p 2#usize text (by simp; omega)
            have e_is : e.val = p.val + 2 := by simpa using e_is
            simp only [slash,ite_true,add2,wrap2,lift,bind_ok,WP.spec_ok]
            intro e' same
            cases same
            refine ⟨by omega,by omega,?_,?_⟩
            · rw [e_is]
              refine (small.next b_is ?_).next b_is' ?_
              · subst star; decide
              · subst slash; decide
            · rw [steps 2 ?_]
              · congr 1; omega
              · rw [d,d',(star_eq b).mp star,(slash_eq b').mp slash]
                rfl
          · have s : ¬ (42#u8 : Std.U8) ≥ 128#u8 := by decide
            simp only [slash,ite_false,s,WP.spec_ok]
            refine go (by subst star; decide) fun _ => ?_
            rw [d']
            simpa using fun h => slash ((slash_eq b').mpr h)
        · have c' : ¬ q < Slice.len text := by simpa using more'
          have s : ¬ (42#u8 : Std.U8) ≥ 128#u8 := by decide
          simp only [c',ite_false,s,WP.spec_ok]
          refine go (by subst star; decide) fun _ => ?_
          rw [no_more (by omega)]
          simp
      · simp only [star,ite_false]
        by_cases big : b ≥ 128#u8
        · simp only [big,ite_true,WP.spec_ok]
          intro e h; cases h
        · simp only [big,ite_false,add,wrap,lift,bind_ok,WP.spec_ok]
          exact go (by simpa using big) fun h => (star ((star_eq b).mpr h)).elim
    · have c : ¬ p < Slice.len text := by simpa using more
      simp only [c,ite_false,WP.spec_ok]
      intro e h; cases h
  · exact ⟨le,Nat.le_refl _,small,fun m h => by simpa using h⟩

/-! ## The words -/

/-- The characters of a word. -/
def spell (text : Slice Std.U8) (w : Word) : List Char := ((chars text).drop w.start.val).take (w.«end».val - w.start.val)

/-- A word lies in the text and is not empty. -/
def Inside (text : Slice Std.U8) (w : Word) : Prop := w.start.val < w.«end».val ∧ w.«end».val ≤ text.val.length

theorem apart_split {cs : List Char} {ws : List (List Char)} (h : Split cs ws) (none_ : ∀ c, cs.head? = some c → named c = false) : Apart cs := by
  intro c e
  have n := none_ c e
  cases h with
  | nil => cases e
  | space s => cases e; exact .inl s
  | paren p => cases e; exact .inr p
  | comment => cases e; exact absurd n (by decide +kernel)
  | @word m cs ws some_ all =>
    cases m with
    | nil => exact (some_ rfl).elim
    | cons d m => cases e; rw [all c (by simp)] at n; cases n

theorem ascii_name {text : Slice Std.U8} {i e : Nat} {n : List Char} (small : Ascii text i) (all : ∀ c ∈ n, named c = true)
    (len : e = i + n.length) (whole : (chars text).drop i = n ++ (chars text).drop e) : Ascii text e := by
  intro b m
  rw [len,List.take_add] at m
  rcases List.mem_append.mp m with m | m
  · exact small b m
  · have : chr b ∈ n := by
      have h := congrArg (List.take n.length) whole
      rw [List.take_left] at h
      rw [← h,chars,← List.map_drop,← List.map_take]
      exact List.mem_map_of_mem m
    have t := all _ this
    have table : ∀ b : Std.U8, named (chr b) = true → b.val < 128 := by
      apply all_bytes; decide +kernel
    exact table b t

theorem paren_eq (b : Std.U8) : (b = 40#u8 ∨ b = 41#u8) → chr b = '(' ∨ chr b = ')' := by
  rintro (rfl | rfl) <;> decide +kernel

theorem ascii_space (b : Std.U8) : space (chr b) = true → b.val < 128 := by
  revert b; apply all_bytes; decide +kernel

/-- What the loop has read up to a position. -/
structure Upto (text : Slice Std.U8) (ws : List Word) (at_ : Nat) : Prop where
  le : at_ ≤ text.val.length
  few : ws.length ≤ at_
  small : Ascii text at_
  inside : ∀ w ∈ ws, Inside text w
  rest : ∀ more, Split ((chars text).drop at_) more → Split (chars text) (ws.map (spell text) ++ more)

theorem words_run (text : Slice Std.U8) : ∃ r, words text = ok r ∧ ∀ ws, r = some ws →
    Split (chars text) (ws.val.map (spell text)) ∧ (∀ w ∈ ws.val, Inside text w) ∧ Ascii text text.val.length ∧
      ws.val.length ≤ text.val.length := by
  apply Straight.result
  unfold words words_loop
  apply loop.spec_decr_nat (fun p => text.val.length - p.2.val) (fun p => Upto text p.1.val p.2.val)
  · rintro ⟨ws,p⟩ ⟨le,few,small,inside,rest⟩
    dsimp only at le few small inside rest ⊢
    unfold words_loop.body
    by_cases more : p.val < text.val.length
    · have c : p < Slice.len text := by simpa using more
      obtain ⟨b,read,b_is,d⟩ := byte text p more
      obtain ⟨q,add,wrap,q_is⟩ := after p 1#usize text (by simpa using more)
      have q_is : q.val = p.val + 1 := by simpa using q_is
      have room : ws.val.length < Std.Usize.max := by have := bound text; omega
      simp only [c,ite_true,read,bind_ok,space_run]
      by_cases s : space (chr b) = true
      · simp only [s,ite_true,add,wrap,lift,bind_ok,WP.spec_ok]
        refine ⟨⟨by omega,by omega,q_is ▸ small.next b_is (ascii_space b s),inside,fun ws' h => rest ws' ?_⟩,by omega⟩
        rw [d]; exact .space s (q_is ▸ h)
      simp only [s,Bool.false_eq_true,ite_false]
      -- A word is added, and the loop goes on behind it.
      have push (e : Std.Usize) (lt : p.val < e.val) (le' : e.val ≤ text.val.length) (small' : Ascii text e.val)
          (go : ∀ ws', Split ((chars text).drop e.val) ws' →
            Split ((chars text).drop p.val) (((chars text).drop p.val).take (e.val - p.val) :: ws')) :
          ∃ ws2, alloc.vec.Vec.push ws ({ start := p, «end» := e } : Word) = ok ws2 ∧ Upto text ws2.val e.val ∧
            text.val.length - e.val < text.val.length - p.val := by
        obtain ⟨ws2,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec ws ({ start := p, «end» := e } : Word) room)
        refine ⟨ws2,run,⟨le',by rw [is]; simp; omega,small',?_,fun ws' h => ?_⟩,by omega⟩
        · intro w m
          rw [is] at m
          rcases List.mem_append.mp m with m | m
          · exact inside w m
          · rw [List.mem_singleton.mp m]; exact ⟨lt,le'⟩
        · rw [is]
          simpa [spell] using rest _ (go ws' h)
      have paren (h : b = 40#u8 ∨ b = 41#u8) : ∃ ws2, alloc.vec.Vec.push ws ({ start := p, «end» := q } : Word) = ok ws2 ∧
          Upto text ws2.val q.val ∧ text.val.length - q.val < text.val.length - p.val := by
        refine push q (by omega) (by omega) (q_is ▸ small.next b_is (by rcases h with rfl | rfl <;> decide)) fun ws' h' => ?_
        rw [d,show q.val - p.val = 1 by omega]
        exact .paren (paren_eq b h) (q_is ▸ h')
      by_cases open_ : b = 40#u8
      · obtain ⟨ws2,run,good⟩ := paren (.inl open_)
        simp only [open_,ite_true,add,wrap,lift,bind_ok,run,WP.spec_ok]
        exact good
      by_cases close : b = 41#u8
      · obtain ⟨ws2,run,good⟩ := paren (.inr close)
        rw [ite_eq_right open_,ite_eq_left close]
        simp only [add,wrap,lift,bind_ok,run,WP.spec_ok]
        exact good
      simp only [open_,close,ite_false]
      obtain ⟨e,ran,e_le,n,whole,len,all,stop⟩ := name_end_run text p (by omega)
      have reads : e = p ∨ e ≠ p ∧ ∃ ws2, alloc.vec.Vec.push ws ({ start := p, «end» := e } : Word) = ok ws2 ∧
          Upto text ws2.val e.val ∧ text.val.length - e.val < text.val.length - p.val := by
        by_cases same : e = p
        · exact .inl same
        · have ne : e.val ≠ p.val := fun h => same (UScalar.eq_of_val_eq h)
          refine .inr ⟨same,push e (by omega) e_le (ascii_name small all len whole) fun ws' h => ?_⟩
          have cut : ((chars text).drop p.val).take (e.val - p.val) = n := by
            rw [whole,show e.val - p.val = n.length by omega,List.take_left]
          rw [cut,whole]
          exact .word (by rintro rfl; simp at len; omega) all (apart_split h stop) h
      by_cases slash : b = 47#u8
      · simp only [slash,ite_true,add,wrap,lift,bind_ok]
        by_cases more' : q.val < text.val.length
        · have c' : q < Slice.len text := by simpa using more'
          obtain ⟨b',read',b_is',d'⟩ := byte text q more'
          rw [q_is] at d' b_is'
          simp only [c',ite_true,read',bind_ok]
          by_cases star : b' = 42#u8
          · obtain ⟨f,add2,wrap2,f_is⟩ := after p 2#usize text (by simp; omega)
            have f_is : f.val = p.val + 2 := by simpa using f_is
            have small2 : Ascii text f.val := by
              rw [f_is]
              exact (small.next b_is (by subst slash; decide)).next b_is' (by subst star; decide)
            obtain ⟨r,ran',out⟩ := comment_run text f (by omega) small2
            simp only [star,ite_true,add2,wrap2,lift,bind_ok,ran']
            cases r with
            | none =>
              simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,WP.spec_ok]
              intro ws h; cases h
            | some e =>
              obtain ⟨le',lt,small',body,whole',closed⟩ := out e rfl
              simp only [core.option.Try.branch,bind_ok,WP.spec_ok]
              refine ⟨⟨le',by omega,small',inside,fun ws' h => rest ws' ?_⟩,by omega⟩
              rw [d,d',(star_eq b').mp star,(slash_eq b).mp slash,show p.val + 1 + 1 = f.val by omega,whole']
              exact .comment closed h
          · simp only [star,ite_false]
            rcases reads with same | ⟨ne,ws2,run,good⟩
            · simp only [ran,bind_ok,same,ite_true,WP.spec_ok]
              intro ws h; cases h
            · simp only [ran,bind_ok,ne,ite_false,run,WP.spec_ok]
              exact good
        · have c' : ¬ q < Slice.len text := by simpa using more'
          simp only [c',ite_false]
          rcases reads with same | ⟨ne,ws2,run,good⟩
          · simp only [ran,bind_ok,same,ite_true,WP.spec_ok]
            intro ws h; cases h
          · simp only [ran,bind_ok,ne,ite_false,run,WP.spec_ok]
            exact good
      · simp only [slash,ite_false]
        rcases reads with same | ⟨ne,ws2,run,good⟩
        · simp only [ran,bind_ok,same,ite_true,WP.spec_ok]
          intro ws h; cases h
        · simp only [ran,bind_ok,ne,ite_false,run,WP.spec_ok]
          exact good
    · have c : ¬ p < Slice.len text := by simpa using more
      simp only [c,ite_false,WP.spec_ok]
      intro ws' h
      cases h
      have full : p.val = text.val.length := by omega
      refine ⟨?_,inside,full ▸ small,by omega⟩
      simpa using rest [] (by rw [no_more more]; exact .nil)
  · exact ⟨Nat.zero_le _,by simp,by intro b m; simp at m,by simp,fun ws h => by simpa using h⟩

/-! ## The text of the reference -/

/-- The bytes of ASCII characters. -/
theorem encode (bs : List Std.U8) (small : ∀ b ∈ bs, b.val < 128) : (String.ofList (bs.map chr)).toByteArray.data.toList = bs.map (·.val.toUInt8) := by
  rw [String.toByteArray_ofList]
  revert small
  induction bs with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro h
    have one : ∀ b : Std.U8, b.val < 128 → String.utf8EncodeChar (chr b) = [b.val.toUInt8] := by
      apply all_bytes; decide +kernel
    have rest := ih fun c m => h c (by simp [m])
    simp only [List.utf8Encode,List.data_toByteArray,List.map_cons,List.flatMap_cons,one b (h b (by simp))] at rest ⊢
    simpa using rest

/-- ASCII bytes are the characters of the text. -/
theorem chars_text {text : Slice Std.U8} {src : String} (bytes : text.val.map (·.val.toUInt8) = src.toByteArray.data.toList)
    (small : Ascii text text.val.length) : src.toList = chars text := by
  have all : ∀ b ∈ text.val, b.val < 128 := fun b m => small b (by simpa using m)
  have same : (String.ofList (chars text)).toByteArray = src.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [chars,encode _ all,bytes]
  have e : String.ofList (chars text) = src := String.toByteArray_inj.mp same
  rw [← e,String.toList_ofList]

#print axioms words_run
#print axioms chars_text
end ScriptWords
