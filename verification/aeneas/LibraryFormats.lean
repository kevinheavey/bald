import LibraryTarget
import Straight
import LinkReferenceSuits

/-! Bald reads the names of the formats in a library script as the reference does. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_target
open LinkReference.ScriptSource (startsName inName blank digit afterComment Said formatsSuit)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace LibraryFormats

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

theorem space_run (b : Std.U8) : is_space b = ok (blank (u b)) := by
  unfold is_space
  simp only [ite_ok]
  congr 1
  revert b
  apply all_bytes
  decide +kernel

theorem starts_run (b : Std.U8) : starts_name b = ok (startsName (u b)) := by
  unfold starts_name
  simp only [ite_ok]
  congr 1
  revert b
  apply all_bytes
  decide +kernel

theorem digit_run (b : Std.U8) : is_digit b = ok (digit (u b)) := by
  unfold is_digit
  simp only [ite_ok]
  congr 1
  revert b
  apply all_bytes
  decide +kernel

theorem name_run (b : Std.U8) : in_name b = ok (inName (u b)) := by
  unfold in_name
  simp only [starts_run,digit_run,bind_ok,ite_ok]
  congr 1
  revert b
  apply all_bytes
  decide +kernel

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
    i.val ≤ e.val ∧ e.val ≤ text.val.length ∧ raw (text.val.drop e.val) = (raw (text.val.drop i.val)).dropWhile inName ∧
      raw ((text.val.drop i.val).take (e.val - i.val)) = (raw (text.val.drop i.val)).takeWhile inName :=
  scan text inName (name_end_loop.body text)
    (fun i h => by simp [name_end_loop.body,show ¬ i.val < text.val.length by omega])
    (fun i h => by
      obtain ⟨b,read,is_,_⟩ := byte text i h
      obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
      refine ⟨j,by simpa using jv,?_⟩
      have : i < Slice.len text := by simpa using h
      simp only [name_end_loop.body,this,ite_true,read,name_run,add,wrap,lift,bind_ok,is_]) i h

theorem quote_end_run (text : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ text.val.length) : ∃ e : Std.Usize, quote_end text i = ok e ∧
    i.val ≤ e.val ∧ e.val ≤ text.val.length ∧ raw (text.val.drop e.val) = (raw (text.val.drop i.val)).dropWhile (· != 34) ∧
      raw ((text.val.drop i.val).take (e.val - i.val)) = (raw (text.val.drop i.val)).takeWhile (· != 34) :=
  scan text _ (quote_end_loop.body text)
    (fun i h => by simp [quote_end_loop.body,show ¬ i.val < text.val.length by omega])
    (fun i h => by
      obtain ⟨b,read,is_,_⟩ := byte text i h
      obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
      refine ⟨j,by simpa using jv,?_⟩
      have : i < Slice.len text := by simpa using h
      have same : (b != 34#u8) = (u b != 34) := lit_ne b 34#u8
      simp only [quote_end_loop.body,this,ite_true,read,add,wrap,lift,bind_ok,is_,same]) i h

theorem line_end_run (text : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ text.val.length) : ∃ e : Std.Usize, line_end text i = ok e ∧
    i.val ≤ e.val ∧ e.val ≤ text.val.length ∧ raw (text.val.drop e.val) = (raw (text.val.drop i.val)).dropWhile (· != 10) ∧
      raw ((text.val.drop i.val).take (e.val - i.val)) = (raw (text.val.drop i.val)).takeWhile (· != 10) :=
  scan text _ (line_end_loop.body text)
    (fun i h => by simp [line_end_loop.body,show ¬ i.val < text.val.length by omega])
    (fun i h => by
      obtain ⟨b,read,is_,_⟩ := byte text i h
      obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
      refine ⟨j,by simpa using jv,?_⟩
      have : i < Slice.len text := by simpa using h
      have same : (b != 10#u8) = (u b != 10) := lit_ne b 10#u8
      simp only [line_end_loop.body,this,ite_true,read,add,wrap,lift,bind_ok,is_,same]) i h

theorem comment_end_run (text : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ text.val.length) : ∃ e : Std.Usize, comment_end text i = ok e ∧
    i.val ≤ e.val ∧ e.val ≤ text.val.length ∧ raw (text.val.drop e.val) = afterComment (raw (text.val.drop i.val)) := by
  unfold comment_end comment_end_loop
  induction k : text.val.length - i.val generalizing i with
  | zero =>
    have : ¬ i < Slice.len text := by simp; omega
    refine ⟨i,by rw [loop.eq_def]; simp only [comment_end_loop.body,this,ite_false,Std.bind_ok],le_refl _,h,?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    obtain ⟨b,read,_,head⟩ := byte text i (by omega)
    obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
    have jv : j.val = i.val + 1 := by simpa using jv
    have in_ : i < Slice.len text := by simp; omega
    obtain ⟨e,run,lo,hi,rest⟩ := ih j (by omega) (by omega)
    have star : b = 42#u8 ↔ u b = 42 := lit b 42#u8
    rw [loop.eq_def,head]
    by_cases s : b = 42#u8
    · by_cases l : j.val < text.val.length
      · obtain ⟨c,read',_,head'⟩ := byte text j l
        have slash : c = 47#u8 ↔ u c = 47 := lit c 47#u8
        have in' : j < Slice.len text := by simpa using l
        by_cases z : c = 47#u8
        · obtain ⟨q,add2,wrap2,qv⟩ := after i 2#usize text (by simp; omega)
          have qv : q.val = i.val + 2 := by simpa using qv
          refine ⟨q,by simp only [comment_end_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok,in',read',z,add2,wrap2,Std.bind_ok],
            by omega,by omega,?_⟩
          rw [← jv,head',star.mp s,slash.mp z,qv,show i.val+2 = j.val+1 by omega]
          rfl
        · refine ⟨e,by simp only [comment_end_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok,in',read',z,ite_false,Std.bind_ok]; first | exact run | (simp only [comment_end_loop.body,lift,bind_ok] at run; exact run),
            by omega,hi,?_⟩
          rw [rest,← jv,head',star.mp s]
          have : u c ≠ 47 := fun h => z (slash.mpr h)
          simp [afterComment,this]
      · have in' : ¬ j < Slice.len text := by simpa using l
        refine ⟨e,by simp only [comment_end_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok,in',ite_false,Std.bind_ok]; first | exact run | (simp only [comment_end_loop.body,lift,bind_ok] at run; exact run),
          by omega,hi,?_⟩
        rw [rest,← jv,List.drop_eq_nil_of_le (show text.val.length ≤ j.val by omega)]
        simp [raw,afterComment]
    · refine ⟨e,by simp only [comment_end_loop.body,in_,ite_true,read,s,add,wrap,lift,bind_ok,ite_false,Std.bind_ok]; first | exact run | (simp only [comment_end_loop.body,lift,bind_ok] at run; exact run),by omega,hi,?_⟩
      rw [rest,← jv]
      have : u b ≠ 42 := fun h => s (star.mpr h)
      simp [afterComment,this]

theorem comment_run (text : Slice Std.U8) (i : Std.Usize) (h : i.val < text.val.length) : starts_comment text i =
    ok (u text.val[i.val] == 47 && (raw (text.val.drop (i.val+1))).head? == some 42) := by
  obtain ⟨b,read,is_,_⟩ := byte text i h
  obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
  have jv : j.val = i.val + 1 := by simpa using jv
  rw [is_,← jv]
  have slash : b = 47#u8 ↔ u b = 47 := lit b 47#u8
  simp only [starts_comment,read,add,wrap,lift,bind_ok]
  by_cases s : b = 47#u8
  · simp only [s,ite_true]
    have : (u 47#u8 == 47) = true := rfl
    rw [this,Bool.true_and]
    by_cases l : j.val < text.val.length
    · obtain ⟨c,read',_,head'⟩ := byte text j l
      have in' : j < Slice.len text := by simpa using l
      have star : c = 42#u8 ↔ u c = 42 := lit c 42#u8
      simp only [in',ite_true,read',bind_ok,head',List.head?_cons]
      congr 1
      rw [Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq,Option.some.injEq,star]
    · have in' : ¬ j < Slice.len text := by simpa using l
      simp only [in',ite_false]
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  · simp only [s,ite_false]
    have : (u b == 47) = false := by rw [beq_eq_false_iff_ne]; exact fun h => s (slash.mpr h)
    rw [this,Bool.false_and]

theorem same_run (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (raw a.val == raw b.val) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,raw_injective.eq_iff,
    (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]

/-- The names of the format, as bytes. -/
def named (format alias_ : Slice Std.U8) (w : List UInt8) : Bool := w == raw format.val || w == raw alias_.val

theorem fits_run (w format alias_ : Slice Std.U8) : bald_library_target.fits w format alias_ = ok (named format alias_ (raw w.val)) := by
  unfold bald_library_target.fits named
  simp only [same_run,bind_ok]
  cases raw w.val == raw format.val <;> simp

theorem command_run (w : Slice Std.U8) : is_command w = ok (raw w.val == "OUTPUT_FORMAT".toUTF8.data.toList) := by
  unfold is_command
  rw [same_run]
  congr 2
  simp only [COMMAND]
  decide +kernel

theorem cut_run (text : Slice Std.U8) (i e : Std.Usize) (lo : i.val ≤ e.val) (hi : e.val ≤ text.val.length) :
    ∃ s : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) text
      { start := i, «end» := e } = ok s ∧ s.val = (text.val.drop i.val).take (e.val - i.val) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left ⟨by scalar_tac,hi⟩]
  exact ⟨_,rfl,by simp [List.slice]⟩

/-! ## All words -/

def code : Said → Std.U8
  | .nothing => 0#u8 | .command => 1#u8 | .open => 2#u8

theorem code_open (s : Said) : (code s = 2#u8) ↔ s = .open := by cases s <;> decide +kernel

/-- What one word of the text changes. -/
def Moved (text format alias_ : Slice Std.U8) (i : Std.Usize) (s : Said) : ControlFlow (Std.Usize × Std.U8) Bool → Prop
  | .cont (j,c) => ∃ s', c = code s' ∧ i.val < j.val ∧ j.val ≤ text.val.length ∧
      formatsSuit (named format alias_) s (raw (text.val.drop i.val)) = formatsSuit (named format alias_) s' (raw (text.val.drop j.val))
  | .done b => b = formatsSuit (named format alias_) s (raw (text.val.drop i.val))

theorem formats_step (text format alias_ : Slice Std.U8) (i : Std.Usize) (s : Said) (l : i.val < text.val.length) :
    ∃ r, script_suits_loop.body text format alias_ i (code s) = ok r ∧ Moved text format alias_ i s r := by
  obtain ⟨b,read,is_,head⟩ := byte text i l
  obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
  have jv : j.val = i.val + 1 := by simpa using jv
  have in_ : i < Slice.len text := by simpa using l
  have comment := comment_run text i l
  rw [is_,← jv] at comment
  rw [← jv] at head
  have whole := head
  simp only [script_suits_loop.body,in_,ite_true,read,space_run,comment,bind_ok,add,wrap,lift]
  cases blank_ : blank (u b) with
  | true =>
    simp only [ite_true]
    exact ⟨_,rfl,s,rfl,by omega,by omega,by rw [head,formatsSuit]; simp only [blank_,ite_true]⟩
  | false =>
  simp only [Bool.false_eq_true,ite_false]
  cases comment_ : (u b == 47 && (raw (text.val.drop j.val)).head? == some 42) with
  | true =>
    simp only [ite_true]
    have two : j.val < text.val.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (by omega)] at comment_
      simp [raw] at comment_
    obtain ⟨q,add2,wrap2,qv⟩ := after i 2#usize text (by simp; omega)
    have qv : q.val = j.val + 1 := by have : q.val = i.val + 2 := by simpa using qv
                                      omega
    obtain ⟨e,run,lo,hi,rest⟩ := comment_end_run text q (by omega)
    simp only [add2,wrap2,run,bind_ok]
    refine ⟨_,rfl,s,rfl,by omega,hi,?_⟩
    obtain ⟨_,_,_,head'⟩ := byte text j two
    rw [rest,head,formatsSuit]
    simp only [blank_,comment_,Bool.false_eq_true,ite_false,ite_true]
    rw [head',qv]; rfl
  | false =>
  simp only [Bool.false_eq_true,ite_false]
  have hash : b = 35#u8 ↔ u b = 35 := lit b 35#u8
  have quote : b = 34#u8 ↔ u b = 34 := lit b 34#u8
  have paren : b = 40#u8 ↔ u b = 40 := lit b 40#u8
  by_cases hash_ : b = 35#u8
  · obtain ⟨e,run,lo,hi,rest,_⟩ := line_end_run text j (by omega)
    simp only [hash_,ite_true,run,bind_ok]
    refine ⟨_,rfl,s,rfl,by omega,hi,?_⟩
    rw [rest,head,formatsSuit]
    have h := hash.mp hash_
    rw [h] at blank_ comment_
    simp only [blank_,comment_,h,beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  have hash' : (u b == 35) = false := beq_eq_false_iff_ne.mpr fun h => hash_ (hash.mpr h)
  simp only [hash_,ite_false]
  by_cases quote_ : b = 34#u8
  · obtain ⟨e,run,lo,hi,rest,word⟩ := quote_end_run text j (by omega)
    have quote' : (u b == 34) = true := beq_iff_eq.mpr (quote.mp quote_)
    simp only [quote_,ite_true,run,bind_ok]
    by_cases last : e = Slice.len text
    · simp only [last,ite_true]
      refine ⟨_,rfl,?_⟩
      have : e.val = text.val.length := by rw [last]; simp
      rw [List.drop_eq_nil_of_le (by omega)] at rest
      unfold Moved
      rw [head,formatsSuit]
      simp only [blank_,comment_,hash',quote',Bool.false_eq_true,ite_false,ite_true]
      split
      · rfl
      · rename_i e'; rw [e'] at rest; cases rest
    · simp only [last,ite_false]
      have more : e.val < text.val.length := by
        rcases Nat.lt_or_eq_of_le hi with h | h
        · exact h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) last
      obtain ⟨c,_,_,head'⟩ := byte text e more
      obtain ⟨n,addn,wrapn,nv⟩ := after e 1#usize text (by simp; omega)
      have nv : n.val = e.val + 1 := by simpa using nv
      rw [head',← nv] at rest
      obtain ⟨w,cut,is_w⟩ := cut_run text j e lo hi
      rw [← is_w] at word
      have shape : formatsSuit (named format alias_) s (raw (text.val.drop i.val)) =
          ((s != .open || named format alias_ (raw w.val)) && formatsSuit (named format alias_) .nothing (raw (text.val.drop n.val))) := by
        rw [head,formatsSuit]
        simp only [blank_,comment_,hash',quote',Bool.false_eq_true,ite_false,ite_true]
        split
        · rename_i e'; rw [e'] at rest; cases rest
        · rename_i e'; rw [e'] at rest; cases rest; rw [word]
      by_cases o : code s = 2#u8
      · have os := (code_open s).mp o
        simp only [o,ite_true,cut,fits_run,bind_ok]
        cases f : named format alias_ (raw w.val) with
        | true =>
          simp only [ite_true,addn,wrapn,bind_ok]
          exact ⟨_,rfl,.nothing,rfl,by omega,by omega,by rw [shape,f]; simp⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          exact ⟨_,rfl,by unfold Moved; rw [shape,f,os]; rfl⟩
      · have os : (s != .open) = true := by rw [bne_iff_ne]; exact fun h => o ((code_open s).mpr h)
        simp only [o,ite_false,addn,wrapn,bind_ok]
        exact ⟨_,rfl,.nothing,rfl,by omega,by omega,by rw [shape,os]; simp⟩
  have quote' : (u b == 34) = false := beq_eq_false_iff_ne.mpr fun h => quote_ (quote.mpr h)
  simp only [quote_,ite_false,starts_run,bind_ok]
  cases start_ : startsName (u b) with
  | true =>
    simp only [ite_true]
    obtain ⟨e,run,lo,hi,rest,word⟩ := name_end_run text i (by omega)
    have first_ : inName (u b) = true := by unfold LinkReference.ScriptSource.inName; rw [start_]; rfl
    have past : i.val < e.val := by
      rcases Nat.lt_or_eq_of_le lo with h | h
      · exact h
      · rw [← h,Nat.sub_self,head,List.takeWhile_cons,first_] at word
        cases word
    obtain ⟨w,cut,is_w⟩ := cut_run text i e lo hi
    rw [← is_w] at word
    simp only [run,cut,bind_ok]
    have shape : formatsSuit (named format alias_) s (raw (text.val.drop i.val)) =
        ((s != .open || named format alias_ (raw w.val)) && formatsSuit (named format alias_)
          (if raw w.val == "OUTPUT_FORMAT".toUTF8.data.toList then .command else .nothing) (raw (text.val.drop e.val))) := by
      rw [head,formatsSuit]
      simp only [blank_,comment_,hash',quote',start_,Bool.false_eq_true,ite_false,ite_true]
      rw [← head,← word,rest,head,List.dropWhile_cons,first_]
      rfl
    have goes : ∃ r, (do
        let b4 ← is_command w
        if b4 then ok (cont (e,1#u8)) else ok (cont (e,0#u8))) = ok r ∧
        ((s != .open || named format alias_ (raw w.val)) = true → Moved text format alias_ i s r) := by
      simp only [command_run,bind_ok]
      cases c : raw w.val == "OUTPUT_FORMAT".toUTF8.data.toList with
      | true =>
        simp only [ite_true]
        exact ⟨_,rfl,fun ok_ => ⟨.command,rfl,past,hi,by rw [shape,ok_,c]; simp⟩⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,fun ok_ => ⟨.nothing,rfl,past,hi,by rw [shape,ok_,c]; simp⟩⟩
    obtain ⟨r,step,right⟩ := goes
    by_cases o : code s = 2#u8
    · have os := (code_open s).mp o
      simp only [o,ite_true,fits_run,bind_ok]
      cases f : named format alias_ (raw w.val) with
      | true => simp only [ite_true]; exact ⟨r,step,right (by simp [f])⟩
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,by unfold Moved; rw [shape,f,os]; rfl⟩
    · simp only [o,ite_false]
      exact ⟨r,step,right (by rw [Bool.or_eq_true,bne_iff_ne]; exact .inl fun h => o ((code_open s).mpr h))⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have shape : formatsSuit (named format alias_) s (raw (text.val.drop i.val)) =
        formatsSuit (named format alias_) (if s == .command && u b == 40 then .open else .nothing) (raw (text.val.drop j.val)) := by
      rw [head,formatsSuit]
      simp only [blank_,comment_,hash',quote',start_,Bool.false_eq_true,ite_false]
    by_cases p : b = 40#u8
    · have p' : (u b == 40) = true := beq_iff_eq.mpr (paren.mp p)
      cases s with
      | command =>
        refine ⟨cont (j,2#u8),by simp [code,p],.open,rfl,by omega,by omega,by rw [shape,p']; rfl⟩
      | nothing => refine ⟨cont (j,0#u8),by simp [code],.nothing,rfl,by omega,by omega,by rw [shape,p']; rfl⟩
      | «open» => refine ⟨cont (j,0#u8),by simp [code],.nothing,rfl,by omega,by omega,by rw [shape,p']; rfl⟩
    · have p' : (u b == 40) = false := beq_eq_false_iff_ne.mpr fun h => p (paren.mpr h)
      refine ⟨cont (j,0#u8),by simp [p],.nothing,rfl,by omega,by omega,by rw [shape,p']; simp⟩

theorem formats_loop (text format alias_ : Slice Std.U8) (i : Std.Usize) (s : Said) (h : i.val ≤ text.val.length) :
    script_suits_loop text format alias_ i (code s) = ok (formatsSuit (named format alias_) s (raw (text.val.drop i.val))) := by
  induction k : text.val.length - i.val using Nat.strong_induction_on generalizing i s with
  | _ k ih =>
  unfold script_suits_loop
  rw [loop.eq_def]
  by_cases l : i.val < text.val.length
  · obtain ⟨r,run,moved⟩ := formats_step text format alias_ i s l
    simp only [run,Std.bind_ok]
    match r,moved with
    | .done b,moved => rw [show b = _ from moved]
    | .cont (j,_),⟨s',rfl,lt,le,same⟩ =>
      rw [same]
      exact ih (text.val.length - j.val) (by omega) j s' le rfl
  · have : ¬ i < Slice.len text := by simpa using l
    simp only [script_suits_loop.body,this,ite_false,Std.bind_ok]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp [raw,formatsSuit]

/-- **The formats of a script.** Bald and the reference agree on every text. -/
theorem formats_exact (text format alias_ : Slice Std.U8) :
    script_suits text format alias_ = ok (formatsSuit (named format alias_) .nothing (raw text.val)) :=
  formats_loop text format alias_ 0#usize .nothing (by simp)

#print axioms formats_exact
end LibraryFormats
