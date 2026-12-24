import LibraryScript
import Straight
import LinkReferenceLibraryScript

/-! Bald and the reference split the script of a library into the same words. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_script
open LinkReference.LibraryScript (Token space marks digit letter named tokens)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace ScriptWords

/-! ## Bytes -/

/-- The same byte. -/
def u (b : Std.U8) : UInt8 := b.val.toUInt8
def raw (bs : List Std.U8) : List UInt8 := bs.map u

theorem all_bytes {p : Std.U8 → Prop} (h : ∀ n : Fin 256, p ⟨BitVec.ofFin n⟩) (b : Std.U8) : p b := h b.bv.toFin

theorem u_injective : Function.Injective u := by
  intro a b h
  have back : ∀ b : Std.U8, (u b).toNat = b.val := by apply all_bytes; decide +kernel
  exact UScalar.eq_of_val_eq (by rw [← back a,← back b,h])

/-- Comparisons with a fixed byte. -/
theorem lit (b c : Std.U8) : b = c ↔ u b = u c := u_injective.eq_iff.symm

theorem lit_ne (b c : Std.U8) : (b != c) = (u b != u c) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,lit]

theorem raw_injective : Function.Injective raw := List.map_injective_iff.mpr u_injective

theorem ite_ok {c : Prop} [Decidable c] (a b : Bool) : (if c then (ok a : Result Bool) else ok b) = ok (if c then a else b) :=
  (apply_ite ok c a b).symm

macro "every_byte" b:ident : tactic => `(tactic| (congr 1; revert $b; apply all_bytes; decide +kernel))

theorem space_run (b : Std.U8) : is_space b = ok (space (u b)) := by
  unfold is_space
  simp only [ite_ok]
  every_byte b

theorem mark_run (b : Std.U8) : is_mark b = ok (marks (u b)) := by
  unfold is_mark
  simp only [ite_ok]
  every_byte b

theorem digit_run (b : Std.U8) : is_digit b = ok (digit (u b)) := by
  unfold is_digit
  simp only [ite_ok]
  every_byte b

theorem letter_run (b : Std.U8) : is_letter b = ok (letter (u b)) := by
  unfold is_letter
  simp only [ite_ok]
  every_byte b

theorem named_run (b : Std.U8) : in_name b = ok (named (u b)) := by
  unfold in_name
  simp only [letter_run,digit_run,bind_ok,ite_ok]
  every_byte b

/-! ## One word -/

theorem byte (text : Slice Std.U8) (i : Std.Usize) (h : i.val < text.val.length) :
    ∃ b, Slice.index_usize text i = ok b ∧ text.val[i.val]'h = b ∧
      raw (text.val.drop i.val) = u b :: raw (text.val.drop (i.val+1)) := by
  obtain ⟨b,run,e⟩ := Straight.result (Slice.index_usize_spec text i h)
  exact ⟨b,run,e.symm,by rw [List.drop_eq_getElem_cons h,e]; rfl⟩

theorem after (p k : Std.Usize) (text : Slice Std.U8) (h : p.val + k.val ≤ text.val.length) :
    ∃ q, p + k = ok q ∧ Std.Usize.wrapping_add p k = q ∧ q.val = p.val + k.val :=
  Straight.plusSize p k (by have := text.property; scalar_tac)

/-- A loop that goes on while the bytes have a property. -/
theorem scan (text : Slice Std.U8) (p : UInt8 → Bool) (step : Std.Usize → Result (ControlFlow Std.Usize Std.Usize))
    (stop : ∀ i : Std.Usize, text.val.length ≤ i.val → step i = ok (done i))
    (more : ∀ (i : Std.Usize) (h : i.val < text.val.length), ∃ j : Std.Usize, j.val = i.val+1 ∧
      step i = if p (u text.val[i.val]) then ok (cont j) else ok (done i))
    (i : Std.Usize) (h : i.val ≤ text.val.length) : ∃ e : Std.Usize, loop step i = ok e ∧ i.val ≤ e.val ∧ e.val ≤ text.val.length ∧
      raw (text.val.drop e.val) = (raw (text.val.drop i.val)).dropWhile p ∧
      raw ((text.val.drop i.val).take (e.val - i.val)) = (raw (text.val.drop i.val)).takeWhile p := by
  induction k : text.val.length - i.val generalizing i with
  | zero =>
    have all : text.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨i,by rw [loop.eq_def,stop i (by omega)]; simp only [Std.bind_ok],le_refl _,h,by simp [all,raw],by simp [all,raw]⟩
  | succ k ih =>
    obtain ⟨j,jv,one⟩ := more i (by omega)
    have head : text.val.drop i.val = text.val[i.val]'(by omega) :: text.val.drop (i.val+1) := List.drop_eq_getElem_cons (by omega)
    have bytes : raw (text.val.drop i.val) = u (text.val[i.val]'(by omega)) :: raw (text.val.drop (i.val+1)) := by rw [head]; rfl
    rw [loop.eq_def,one,bytes,List.dropWhile_cons,List.takeWhile_cons]
    cases q : p (u (text.val[i.val]'(by omega))) with
    | false =>
      exact ⟨i,by simp only [Bool.false_eq_true,ite_false,Std.bind_ok],le_refl _,h,bytes,by rw [Nat.sub_self]; rfl⟩
    | true =>
      obtain ⟨e,run,lo,hi,rest,word⟩ := ih j (by omega) (by omega)
      refine ⟨e,by simp only [ite_true,Std.bind_ok]; exact run,by omega,hi,?_,?_⟩
      · rw [rest,jv]; rfl
      · rw [show e.val - i.val = (e.val - j.val) + 1 by omega,head,List.take_succ_cons]
        rw [jv] at word ⊢
        change u _ :: raw _ = _
        rw [word]; rfl

theorem name_end_run (text : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ text.val.length) : ∃ e : Std.Usize, name_end text i = ok e ∧
    i.val ≤ e.val ∧ e.val ≤ text.val.length ∧ raw (text.val.drop e.val) = (raw (text.val.drop i.val)).dropWhile named ∧
      raw ((text.val.drop i.val).take (e.val - i.val)) = (raw (text.val.drop i.val)).takeWhile named :=
  scan text named (name_end_loop.body text)
    (fun i h => by simp [name_end_loop.body,show ¬ i.val < text.val.length by omega])
    (fun i h => by
      obtain ⟨b,read,is_,_⟩ := byte text i h
      obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
      refine ⟨j,by simpa using jv,?_⟩
      have : i < Slice.len text := by simpa using h
      simp only [name_end_loop.body,this,ite_true,read,named_run,add,wrap,lift,bind_ok,is_]) i h

theorem line_run (text : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ text.val.length) : ∃ e : Std.Usize, line text i = ok e ∧
    i.val ≤ e.val ∧ e.val ≤ text.val.length ∧ raw (text.val.drop e.val) = (raw (text.val.drop i.val)).dropWhile (· != 10) := by
  obtain ⟨e,run,lo,hi,rest,_⟩ := scan text (· != 10) (line_loop.body text)
    (fun i h => by simp [line_loop.body,show ¬ i.val < text.val.length by omega])
    (fun i h => by
      obtain ⟨b,read,is_,_⟩ := byte text i h
      obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
      refine ⟨j,by simpa using jv,?_⟩
      have : i < Slice.len text := by simpa using h
      have ne := lit_ne b 10#u8
      rw [show u 10#u8 = 10 from rfl] at ne
      simp only [line_loop.body,this,ite_true,read,add,wrap,lift,bind_ok,is_,ne]) i h
  exact ⟨e,run,lo,hi,rest⟩

/-- The end of a comment, if the reference finds one. -/
theorem comment_run (text : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ text.val.length) {r : List UInt8}
    (ends : LinkReference.LibraryScript.comment (raw (text.val.drop i.val)) = some r) :
    ∃ e : Std.Usize, comment text i = ok (some e) ∧ i.val ≤ e.val ∧ e.val ≤ text.val.length ∧ raw (text.val.drop e.val) = r := by
  unfold comment comment_loop
  induction k : text.val.length - i.val generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)] at ends
    cases ends
  | succ k ih =>
    have l : i.val < text.val.length := by omega
    obtain ⟨b,read,_,head⟩ := byte text i l
    obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
    have jv : j.val = i.val + 1 := by simpa using jv
    have in_ : i < Slice.len text := by simpa using l
    have star := lit b 42#u8
    have go : LinkReference.LibraryScript.comment (raw (text.val.drop j.val)) = some r →
        comment_loop.body text i = ok (cont j) →
        ∃ e : Std.Usize, loop (fun at1 => comment_loop.body text at1) i = ok (some e) ∧ i.val ≤ e.val ∧ e.val ≤ text.val.length ∧
          raw (text.val.drop e.val) = r := by
      intro ends one
      obtain ⟨e,run,lo,hi,rest⟩ := ih j (by omega) ends (by omega)
      exact ⟨e,by rw [loop.eq_def]; simp only [one,Std.bind_ok]; exact run,by omega,hi,rest⟩
    rw [head,← jv] at ends
    by_cases s : b = 42#u8
    · have s' : u b = 42 := star.mp s
      by_cases l' : j.val < text.val.length
      · obtain ⟨c,read',_,head'⟩ := byte text j l'
        have in' : j < Slice.len text := by simpa using l'
        have slash := lit c 47#u8
        by_cases z : c = 47#u8
        · obtain ⟨q,add2,wrap2,qv⟩ := after i 2#usize text (by simp; omega)
          have qv : q.val = i.val + 2 := by simpa using qv
          have one : comment_loop.body text i = ok (done (some q)) := by
            simp only [comment_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok,in',read',z,add2,wrap2]
          refine ⟨q,by rw [loop.eq_def]; simp only [one,Std.bind_ok],by omega,by omega,?_⟩
          rw [head',s',slash.mp z] at ends
          rw [qv,show i.val+2 = j.val+1 by omega]
          exact Option.some.inj ends
        · refine go ?_ (by simp only [comment_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok,in',read',z,ite_false])
          rw [head'] at ends ⊢
          have : u c ≠ 47 := fun h => z (slash.mpr h)
          simpa [LinkReference.LibraryScript.comment,this] using ends
      · have in' : ¬ j < Slice.len text := by simpa using l'
        rw [List.drop_eq_nil_of_le (show text.val.length ≤ j.val by omega)] at ends
        simp [raw,LinkReference.LibraryScript.comment] at ends
    · refine go ?_ (by simp only [comment_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok,ite_false])
      have : u b ≠ 42 := fun h => s (star.mpr h)
      simpa [LinkReference.LibraryScript.comment,this] using ends

/-- The end of a quoted word. -/
theorem quote_run (text : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ text.val.length) {w r : List UInt8}
    (ends : LinkReference.LibraryScript.quote (raw (text.val.drop i.val)) = some (w,r)) :
    ∃ e : Std.Usize, quote text i = ok (some e) ∧ i.val < e.val ∧ e.val ≤ text.val.length ∧ raw (text.val.drop e.val) = r ∧
      raw ((text.val.drop i.val).take (e.val - 1 - i.val)) = w := by
  unfold quote quote_loop
  induction k : text.val.length - i.val generalizing i w with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)] at ends
    cases ends
  | succ k ih =>
    have l : i.val < text.val.length := by omega
    obtain ⟨b,read,is_,head⟩ := byte text i l
    obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
    have jv : j.val = i.val + 1 := by simpa using jv
    have in_ : i < Slice.len text := by simpa using l
    have mark := lit b 34#u8
    rw [head,LinkReference.LibraryScript.quote] at ends
    by_cases s : b = 34#u8
    · have s' : u b = 34 := mark.mp s
      simp only [s',beq_self_eq_true,ite_true,Option.some.injEq,Prod.mk.injEq] at ends
      have one : quote_loop.body text i = ok (done (some j)) := by
        simp only [quote_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok]
      exact ⟨j,by rw [loop.eq_def]; simp only [one,Std.bind_ok],by omega,by omega,by rw [jv]; exact ends.2,
        by rw [← ends.1,show j.val - 1 - i.val = 0 by omega]; rfl⟩
    · have ne : u b ≠ 34 := fun h => s (mark.mpr h)
      have s' : (u b == 34) = false := by simpa using ne
      simp only [s',Bool.false_eq_true,ite_false,Option.map_eq_some_iff,Prod.mk.injEq] at ends
      obtain ⟨⟨w',r'⟩,ends,rfl,rfl⟩ := ends
      have one : quote_loop.body text i = ok (cont j) := by
        simp only [quote_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok,ite_false]
      obtain ⟨e,run,lo,hi,rest,word⟩ := ih j (by omega) (by rw [jv]; exact ends) (by omega)
      refine ⟨e,by rw [loop.eq_def]; simp only [one,Std.bind_ok]; exact run,by omega,hi,rest,?_⟩
      rw [show e.val - 1 - i.val = (e.val - 1 - j.val) + 1 by omega,List.drop_eq_getElem_cons l,is_,List.take_succ_cons,← jv]
      change u b :: raw _ = _
      rw [word]

/-! ## All words -/

/-- The bytes of a word. -/
def bytes (text : Slice Std.U8) (w : Word) : List UInt8 := raw ((text.val.drop w.start.val).take (w.end.val - w.start.val))

/-- What stands at a word. A quoted one has its quotes at the ends. -/
structure Is (text : Slice Std.U8) (w : Word) (t : Token) : Prop where
  lt : w.start.val < w.end.val
  le : w.end.val ≤ text.val.length
  same : match t with
    | .mark b => marks b = true ∧ bytes text w = [b]
    | .plain bs => bs.all named = true ∧ bytes text w = bs ∧ (raw (text.val.drop w.end.val)).head?.all (!named ·) = true
    | .quoted bs => bytes text w = 34 :: (bs ++ [34])

/-- The bytes up to the end of a quoted word. -/
theorem quote_last (text : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ text.val.length) {w r : List UInt8}
    (ends : LinkReference.LibraryScript.quote (raw (text.val.drop i.val)) = some (w,r)) {e : Std.Usize} (run : quote text i = ok (some e)) :
    ∃ _ : i.val < e.val, raw ((text.val.drop i.val).take (e.val - i.val)) = w ++ [34] := by
  obtain ⟨e',run',lo,hi,rest,_⟩ := quote_run text i h ends
  obtain rfl : e = e' := by rw [run] at run'; simpa using run'
  refine ⟨lo,?_⟩
  have all : ∀ (l w r : List UInt8), LinkReference.LibraryScript.quote l = some (w,r) → l = w ++ [34] ++ r := by
    intro l
    induction l with
    | nil => intro w r h; cases h
    | cons b l ih =>
      intro w r h
      rw [LinkReference.LibraryScript.quote] at h
      by_cases s : (b == 34) = true
      · simp only [s,ite_true,Option.some.injEq,Prod.mk.injEq] at h
        rw [← h.1,← h.2,beq_iff_eq.mp s]; rfl
      · simp only [s,ite_false,Bool.false_eq_true,Option.map_eq_some_iff,Prod.mk.injEq] at h
        obtain ⟨⟨w',r'⟩,h,rfl,rfl⟩ := h
        rw [ih _ _ h]; rfl
  have whole := all _ _ _ ends
  have cut : raw (text.val.drop i.val) = raw ((text.val.drop i.val).take (e.val - i.val)) ++ raw (text.val.drop e.val) := by
    have := List.take_append_drop (e.val - i.val) (text.val.drop i.val)
    rw [List.drop_drop,show i.val + (e.val - i.val) = e.val by omega] at this
    unfold raw
    rw [← List.map_append,this]
  rw [cut,rest] at whole
  exact List.append_cancel_right whole

theorem all_takeWhile (p : UInt8 → Bool) (l : List UInt8) : (l.takeWhile p).all p = true := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a = true <;> simp_all [List.takeWhile_cons]

theorem head_dropWhile (p : UInt8 → Bool) (l : List UInt8) : (l.dropWhile p).head?.all (!p ·) = true := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a = true <;> simp_all [List.dropWhile_cons]

theorem push (ws : alloc.vec.Vec Word) (w : Word) (text : Slice Std.U8) (few : ws.val.length < text.val.length) :
    ∃ ws', alloc.vec.Vec.push ws w = ok ws' ∧ ws'.val = ws.val ++ [w] :=
  Straight.result (alloc.vec.Vec.push_spec ws w (by have := text.property; scalar_tac))

theorem words_end (text : Slice Std.U8) (k d : Nat) (ws : alloc.vec.Vec Word) (p : Std.Usize) (ts : List Token)
    (stop : ¬ p.val < text.val.length) (few : ws.val.length ≤ text.val.length) (reads : tokens k d (raw (text.val.drop p.val)) = some ts) :
    ∃ ws', words_loop text ws p = ok (some ws') ∧ ws'.val.length ≤ text.val.length ∧
      ∃ new, ws'.val = ws.val ++ new ∧ List.Forall₂ (Is text) new ts := by
  rw [List.drop_eq_nil_of_le (by omega)] at reads
  have reads : ts = [] := by cases k <;> simpa [raw,tokens] using reads.symm
  refine ⟨ws,?_,few,[],by simp,by rw [reads]; exact .nil⟩
  have c : ¬ p < Slice.len text := by simpa using stop
  unfold words_loop
  rw [loop.eq_def]
  simp only [words_loop.body,c,ite_false,Std.bind_ok]

theorem words_loop_run (text : Slice Std.U8) (k d : Nat) (ws : alloc.vec.Vec Word) (p : Std.Usize) (ts : List Token)
    (le : p.val ≤ text.val.length) (few : ws.val.length ≤ p.val) (reads : tokens k d (raw (text.val.drop p.val)) = some ts) :
    ∃ ws', words_loop text ws p = ok (some ws') ∧ ws'.val.length ≤ text.val.length ∧
      ∃ new, ws'.val = ws.val ++ new ∧ List.Forall₂ (Is text) new ts := by
  induction k generalizing d ws p ts with
  | zero =>
    by_cases more : p.val < text.val.length
    · obtain ⟨b,read,b_is,head⟩ := byte text p more
      rw [head] at reads
      cases reads
    · exact words_end text 0 d ws p ts more (by omega) reads
  | succ k ih =>
    by_cases more : p.val < text.val.length
    swap
    · exact words_end text (k+1) d ws p ts more (by omega) reads
    obtain ⟨b,read,b_is,head⟩ := byte text p more
    rw [head] at reads
    have c : p < Slice.len text := by simpa using more
    obtain ⟨q,add,wrap,qv⟩ := after p 1#usize text (by simp; omega)
    have qv : q.val = p.val + 1 := by simpa using qv
    rw [← qv] at reads
    -- One step that adds no word, and one that adds a word.
    have skip_ (e : Std.Usize) (lo : p.val ≤ e.val) (hi : e.val ≤ text.val.length) (rest : tokens k d (raw (text.val.drop e.val)) = some ts)
        (one : words_loop.body text ws p = ok (cont (ws,e))) : ∃ ws', words_loop text ws p = ok (some ws') ∧ ws'.val.length ≤ text.val.length ∧
          ∃ new, ws'.val = ws.val ++ new ∧ List.Forall₂ (Is text) new ts := by
      obtain ⟨ws',run,out⟩ := ih d ws e ts hi (by omega) rest
      refine ⟨ws',?_,out⟩
      unfold words_loop at run ⊢
      rw [loop.eq_def]
      simp only [one,Std.bind_ok]
      exact run
    have add_ (e : Std.Usize) (t : Token) (ts' : List Token) (is_ : Is text { start := p, «end» := e } t)
        {d' : Nat} (rest : tokens k d' (raw (text.val.drop e.val)) = some ts') (all : ts = t :: ts')
        (one : ∀ ws', alloc.vec.Vec.push ws { start := p, «end» := e } = ok ws' → words_loop.body text ws p = ok (cont (ws',e))) :
        ∃ ws', words_loop text ws p = ok (some ws') ∧ ws'.val.length ≤ text.val.length ∧
          ∃ new, ws'.val = ws.val ++ new ∧ List.Forall₂ (Is text) new ts := by
      have lt : p.val < e.val := is_.lt
      obtain ⟨ws1,pushed,ws1_is⟩ := push ws { start := p, «end» := e } text (by omega)
      obtain ⟨ws',run,short,new,new_is,good⟩ := ih d' ws1 e ts' is_.le (by rw [ws1_is]; simp; omega) rest
      refine ⟨ws',?_,short,{ start := p, «end» := e } :: new,by rw [new_is,ws1_is]; simp,by rw [all]; exact .cons is_ good⟩
      unfold words_loop at run ⊢
      rw [loop.eq_def]
      simp only [one ws1 pushed,Std.bind_ok]
      exact run
    simp only [tokens] at reads
    by_cases blank : space (u b) = true
    · simp only [blank,ite_true] at reads
      exact skip_ q (by omega) (by omega) reads (by simp only [words_loop.body,c,ite_true,read,space_run,bind_ok,blank,add,wrap,lift])
    simp only [blank,ite_false,Bool.false_eq_true] at reads
    by_cases marked : marks (u b) = true
    · simp only [marked,ite_true,Option.map_eq_some_iff] at reads
      obtain ⟨ts',reads,all⟩ := reads
      refine add_ q (.mark (u b)) ts' ⟨by simp; omega,by simp; omega,marked,?_⟩ reads all.symm fun ws' pushed => ?_
      · unfold bytes
        rw [show q.val - p.val = 0 + 1 by omega,List.drop_eq_getElem_cons more,b_is]; rfl
      · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,add,wrap,lift,pushed]
    simp only [marked,ite_false,Bool.false_eq_true] at reads
    have hash := lit b 35#u8
    by_cases h : b = 35#u8
    · have h' : u b = 35 := hash.mp h
      simp only [h',beq_self_eq_true,ite_true] at reads
      by_cases outside : (d == 0) = true
      swap
      · simp only [outside,ite_false,Bool.false_eq_true] at reads; cases reads
      simp only [outside,ite_true] at reads
      obtain ⟨e,run,lo,hi,rest⟩ := line_run text q (by omega)
      rw [← rest] at reads
      exact skip_ e (by omega) hi reads (by
        simp only [words_loop.body,c,ite_true,read,space_run,mark_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_true h,add,wrap,lift,run])
    have h' : (u b == 35) = false := beq_false_of_ne fun e => h (hash.mpr e)
    simp only [h',ite_false,Bool.false_eq_true] at reads
    have slash := lit b 47#u8
    have quote_ := lit b 34#u8
    by_cases note : b = 47#u8 ∧ (raw (text.val.drop q.val)).head? = some 42
    · obtain ⟨s,star⟩ := note
      have s' : u b = 47 := slash.mp s
      by_cases more' : q.val < text.val.length
      swap
      · rw [List.drop_eq_nil_of_le (by omega)] at star; cases star
      obtain ⟨b',read',_,head'⟩ := byte text q more'
      have c' : q < Slice.len text := by simpa using more'
      rw [head'] at reads star
      have star : u b' = 42 := by simpa using star
      have s2 : b' = 42#u8 := (lit b' 42#u8).mpr star
      obtain ⟨f,add2,wrap2,fv⟩ := after p 2#usize text (by simp; omega)
      have fv : f.val = p.val + 2 := by simpa using fv
      simp only [s',star,List.head?_cons,beq_self_eq_true,Bool.and_self,ite_true,List.tail_cons,show q.val + 1 = f.val by omega,Option.bind_eq_some_iff] at reads
      obtain ⟨r,ends,reads⟩ := reads
      obtain ⟨e,run,lo,hi,rest⟩ := comment_run text f (by omega) ends
      rw [← rest] at reads
      exact skip_ e (by omega) hi reads (by
        simp only [words_loop.body,c,ite_true,read,space_run,mark_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,eq_true s,
          add,wrap,lift,c',read',s2,add2,wrap2,run,core.option.Try.branch])
    have note' : (u b == 47 && (raw (text.val.drop q.val)).head? == some 42) = false := by
      rw [Bool.eq_false_iff]
      intro yes
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      exact note ⟨slash.mpr yes.1,yes.2⟩
    simp only [note',ite_false,Bool.false_eq_true] at reads
    -- Where Bald looks for a comment.
    have look : (b = 47#u8) = False ∨ (b = 47#u8) = True ∧ ((q < Slice.len text) = False ∨
        ∃ b', (q < Slice.len text) = True ∧ Slice.index_usize text q = ok b' ∧ (b' = 42#u8) = False) := by
      by_cases s : b = 47#u8
      · refine .inr ⟨eq_true s,?_⟩
        by_cases more' : q.val < text.val.length
        · obtain ⟨b',read',_,head'⟩ := byte text q more'
          refine .inr ⟨b',eq_true (by simpa using more'),read',eq_false fun star => note ⟨s,?_⟩⟩
          rw [head',star]; rfl
        · exact .inl (eq_false (by simpa using more'))
      · exact .inl (eq_false s)
    by_cases s : b = 34#u8
    · have s' : u b = 34 := quote_.mp s
      have no : (b = 47#u8) = False := eq_false (by rw [s]; decide)
      simp only [s',beq_self_eq_true,ite_true,Option.bind_eq_some_iff,Option.map_eq_some_iff] at reads
      obtain ⟨⟨w,r⟩,ends,ts',reads,all⟩ := reads
      obtain ⟨e,run,lo,hi,rest,word⟩ := quote_run text q (by omega) ends
      rw [← rest] at reads
      refine add_ e (.quoted w) ts' ⟨by simp; omega,hi,?_⟩ reads all.symm fun ws' pushed => ?_
      · obtain ⟨last,last_is⟩ := quote_last text q (by omega) ends run
        unfold bytes
        rw [show e.val - p.val = (e.val - q.val) + 1 by omega,List.drop_eq_getElem_cons more,b_is,List.take_succ_cons,← qv]
        change u b :: raw _ = _
        rw [s',last_is]
      · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,no,eq_true s,
          add,wrap,lift,run,core.option.Try.branch,pushed]
    have s' : (u b == 34) = false := beq_false_of_ne fun e => s (quote_.mpr e)
    simp only [s',ite_false,Bool.false_eq_true] at reads
    obtain ⟨e,run,lo,hi,rest,word⟩ := name_end_run text p le
    rw [head,← qv] at rest word
    rw [← rest,← word] at reads
    by_cases bad : (raw ((text.val.drop p.val).take (e.val - p.val))).isEmpty || ((raw (text.val.drop e.val)).head? == some 44 && !digit (u b))
    · simp only [bad,ite_true] at reads; cases reads
    simp only [bad,ite_false,Bool.false_eq_true,Option.map_eq_some_iff] at reads
    obtain ⟨ts',reads,all⟩ := reads
    simp only [Bool.or_eq_true,Bool.and_eq_true,not_or,not_and,Bool.not_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,beq_iff_eq,Bool.not_eq_false] at bad
    have lt : p.val < e.val := by
      by_contra ge
      rw [show e.val - p.val = 0 by omega] at bad
      exact absurd bad.1 (by simp [raw])
    have ne : (e = p) = False := eq_false fun e => by rw [e] at lt; omega
    have comma : (e < Slice.len text) = False ∨ ∃ b', (e < Slice.len text) = True ∧ Slice.index_usize text e = ok b' ∧
        ((b' = 44#u8) = False ∨ (b' = 44#u8) = True ∧ digit (u b) = true) := by
      by_cases more' : e.val < text.val.length
      · obtain ⟨b',read',_,head'⟩ := byte text e more'
        refine .inr ⟨b',eq_true (by simpa using more'),read',?_⟩
        by_cases s : b' = 44#u8
        · exact .inr ⟨eq_true s,bad.2 (by rw [head',s]; rfl)⟩
        · exact .inl (eq_false s)
      · exact .inl (eq_false (by simpa using more'))
    refine add_ e (.plain _) ts' ⟨lt,hi,?_,rfl,?_⟩ reads all.symm fun ws' pushed => ?_
    · change (raw _).all named = true
      rw [word]; exact all_takeWhile _ _
    · rw [rest]; exact head_dropWhile _ _
    rcases look with a | ⟨a,a' | ⟨b1,a',a2,a3⟩⟩ <;> rcases comma with d | ⟨b2,d,d1,d2 | ⟨d2,d3⟩⟩
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,d]
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,d,d1,d2]
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,d,d1,d2,d3]
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,a',d]
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,a',d,d1,d2]
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,a',d,d1,d2,d3]
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,a',a2,a3,d]
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,a',a2,a3,d,d1,d2]
    · simp only [words_loop.body,c,ite_true,read,space_run,mark_run,digit_run,bind_ok,blank,ite_false,Bool.false_eq_true,marked,eq_false h,
        eq_false s,add,wrap,lift,run,ne,pushed,a,a',a2,a3,d,d1,d2,d3]

/-- **Bald's words.** Bald splits each script that the reference splits, and gets the same words. -/
theorem words_run (text : Slice Std.U8) {k d : Nat} {ts : List Token} (reads : tokens k d (raw text.val) = some ts) :
    ∃ ws, words text = ok (some ws) ∧ ws.val.length ≤ text.val.length ∧ List.Forall₂ (Is text) ws.val ts := by
  obtain ⟨ws,run,short,new,is_,good⟩ := words_loop_run text k d (alloc.vec.Vec.new Word) 0#usize ts (by simp) (by simp) (by simpa using reads)
  exact ⟨ws,run,short,by rw [is_]; simpa using good⟩

#print axioms words_run
end ScriptWords
