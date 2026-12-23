import NativePrefix

/-! Each process argument has a word that stands for it in the snapshot. The parser finds in that word the argument's
text or its one native token. -/
open Aeneas Aeneas.Std Result bald_native_argv
namespace NativeWords
set_option linter.unusedSimpArgs false
open NativeMarks NativePrefix NativeHex OwnedText

variable {σ : Type} [Foreign σ]

/-- The marker of a whole word that starts with `-` or `@`. -/
def whole : List Std.U8 := Slice.val OPTION_WORD

/-- The marker of text that only looks like one of these words. -/
def quote : List Std.U8 := Slice.val LITERAL

/-- `str::from_utf8` finds how much of a word is text. The two letters of `-o` are. -/
def Reads (σ : Type) [Foreign σ] : Prop := ∀ b : Slice Std.U8, [45#u8,111#u8] <+: b.val → ∃ n : Std.Usize, text_length b = ok n ∧
  2 ≤ n.val ∧ n.val ≤ b.val.length ∧ ∀ p : Str, Slice.val p = b.val.take n.val → p.utf8.IsValidUTF8

theorem starts_str (s p : Str) : core.str.Str.starts_with core.str.pattern.PatternStr s p = ok (decide (Slice.val p <+: Slice.val s)) := by
  simp only [core.str.Str.starts_with,core.str.pattern.width,core.str.pattern.PatternStr,List.find?_cons,List.find?_nil]
  congr 1
  by_cases h : Slice.val p <+: Slice.val s
  · simp [List.isPrefixOf_iff_prefix.mpr h,h]
  · simp [Bool.eq_false_iff.mpr (fun e => h (List.isPrefixOf_iff_prefix.mp e)),h]

theorem strip_str (s p : Str) : core.str.Str.strip_prefix core.str.pattern.PatternStr s p =
    ok (if Slice.val p <+: Slice.val s then some (Str.dropBytes s (Slice.val p).length) else none) := by
  simp only [core.str.Str.strip_prefix,core.str.pattern.width,core.str.pattern.PatternStr,List.find?_cons,List.find?_nil]
  congr 1
  by_cases h : Slice.val p <+: Slice.val s
  · simp [List.isPrefixOf_iff_prefix.mpr h,h]
  · simp [Bool.eq_false_iff.mpr (fun e => h (List.isPrefixOf_iff_prefix.mp e)),h]

private theorem apart {a b l : List Std.U8} (one : ¬ a <+: b) (two : ¬ b <+: a) (h : a <+: l) : ¬ b <+: l := fun k =>
  (List.prefix_or_prefix_of_prefix h k).elim one two

theorem markers : (¬ mark <+: whole ∧ ¬ whole <+: mark) ∧ (¬ mark <+: quote ∧ ¬ quote <+: mark) ∧ (¬ whole <+: quote ∧ ¬ quote <+: whole) ∧
    [45#u8,45#u8,98#u8] <+: mark ∧ [45#u8,45#u8,98#u8] <+: whole ∧ [45#u8,45#u8,98#u8] <+: quote := by decide +kernel

theorem token_exact (s : Str) : is_token s = ok (decide (mark <+: Slice.val s ∨ whole <+: Slice.val s)) := by
  unfold is_token is_option_word
  simp only [starts_str,bind_ok]
  by_cases h : mark <+: Slice.val s
  · have h' : Slice.val FILE <+: Slice.val s := h
    simp [h,h']
  · have h' : ¬ Slice.val FILE <+: Slice.val s := h
    simp [h,h',whole]

private theorem joined_some (s : Str) (n : Nat) (h : joined (Slice.val s) = some n) :
    if mark <+: (Slice.val s).drop n then ∃ p t, joined_token s = ok (some (p,t)) ∧ Slice.val p = (Slice.val s).take n ∧
      Slice.val t = (Slice.val s).drop n else joined_token s = ok none := by
  obtain ⟨o,run,is⟩ := prefix_exact s
  rw [h] at is
  obtain ⟨u,rfl,rfl⟩ := Option.map_eq_some_iff.mp is
  have inside := (known _ _ h).1
  have look := at_exact s u inside
  have start : joined_token s = (do
      let b ← file_at s u
      if b then do
        let (s1,s2) ← core.str.Str.split_at s u
        ok (some (s1,s2)) else ok none) := by
    unfold joined_token
    refine (Straight.pass (x := (s : Slice Std.U8)) rfl _).trans ?_
    exact (Straight.pass run _).trans rfl
  rw [start,look]
  split
  · next marked =>
    obtain ⟨p,t,cut,pv,tv⟩ := cut_at s u marked
    exact ⟨p,t,by simp only [marked,decide_true,ite_true,cut,bind_ok,uncurry],pv,tv⟩
  · next marked => simp only [marked,decide_false,bind_ok,Bool.false_eq_true,ite_false]

private theorem joined_none (s : Str) (h : joined (Slice.val s) = none) :
    joined_token s = if [45#u8,111#u8] <+: Slice.val s then embedded_file s else ok none := by
  obtain ⟨o,run,is⟩ := prefix_exact s
  rw [h] at is
  have : o = none := by simpa using is
  subst this
  have short : Slice.val (toStr "-o") = [45#u8,111#u8] := by decide +kernel
  unfold joined_token
  refine (Straight.pass (x := (s : Slice Std.U8)) rfl _).trans ?_
  refine (Straight.pass run _).trans ?_
  simp only [starts_str,short,bind_ok,decide_eq_true_eq]

private theorem joined_runs (s : Str) : ∃ r, joined_token s = ok r := by
  cases h : joined (Slice.val s) with
  | some n =>
    have := joined_some s n h
    split at this
    · obtain ⟨p,t,run,-⟩ := this; exact ⟨_,run⟩
    · exact ⟨_,this⟩
  | none =>
    rw [joined_none s h]
    split
    · obtain ⟨r,run,-⟩ := embedded s; exact ⟨r,run⟩
    · exact ⟨_,rfl⟩

private theorem register_exact (s : Str) (r) (join : joined_token s = ok r) : register s =
    ok (if quote <+: Slice.val s then (Str.dropBytes s quote.length,none) else
      if mark <+: Slice.val s ∨ whole <+: Slice.val s then (s,some s) else (s,r.map (·.2))) := by
  unfold register
  simp only [strip_str,token_exact,join,bind_ok]
  by_cases q : quote <+: Slice.val s
  · have q' : Slice.val LITERAL <+: Slice.val s := q
    simp only [q,q',ite_true,bind_ok]; rfl
  · have q' : ¬ Slice.val LITERAL <+: Slice.val s := q
    simp only [q,q',ite_false,bind_ok]
    by_cases k : mark <+: Slice.val s ∨ whole <+: Slice.val s
    · simp only [k,decide_true,ite_true]
    · simp only [k,decide_false,Bool.false_eq_true,ite_false]
      cases r <;> simp [uncurry]

/-- The printable start of a word, its bytes after that and the marker between them. -/
structure Cut (word pre suf m : List Std.U8) : Prop where
  split : word = pre ++ suf
  marker : m = mark ∨ m = whole ∧ pre = []
  shown : match joined word with
    | some n => pre.length = n
    | none => if [45#u8,111#u8] <+: word then 2 ≤ pre.length else pre = []

private theorem cut_start (word pre suf m : List Std.U8) (cut : Cut word pre suf m) (some_ : pre ≠ []) (x : List Std.U8) :
    ¬ [45#u8,45#u8,98#u8] <+: pre ++ x := by
  have shown := cut.shown
  cases h : joined word with
  | some n =>
    rw [h] at shown
    obtain ⟨-,w,-,spelled⟩ := known _ _ h
    have : word.take n = pre := by rw [cut.split,← show pre.length = n from shown,List.take_left]
    rw [this] at spelled
    exact (start _ _ spelled x).2
  | none =>
    simp only [h] at shown
    split at shown
    · next o =>
      have two : [45#u8,111#u8] <+: pre := List.prefix_of_prefix_length_le o (cut.split ▸ List.prefix_append ..) shown
      obtain ⟨r,rfl⟩ := two
      simp
    · exact absurd shown some_

/-- A token after `-o` never completes `-out:`. -/
private theorem unchanged (word pre suf x : List Std.U8) (split : word = pre ++ suf) (h : joined word = none)
    (two : [45#u8,111#u8] <+: pre) (long : 2 ≤ pre.length) (dash : x.head? = some 45#u8) : joined (pre ++ x) = none := by
  cases e : joined (pre ++ x) with
  | none => rfl
  | some n =>
    exfalso
    obtain ⟨inside,w,wide,spelled⟩ := known _ _ e
    obtain ⟨r,rfl⟩ := two
    have front : w = ([45,111] ++ lower r ++ lower x).take n := by
      rw [← spelled.letters]
      simp only [lower,List.map_take,List.map_append]
      rfl
    have only_ : w = [45,111,117,116,58] := by
      have all : ∀ w ∈ lower output :: spellings, w.take 2 = [45,111] → w = [45,111,117,116,58] := by decide +kernel
      have wide2 : ∀ w ∈ lower output :: spellings, 2 ≤ w.length := by decide +kernel
      have listed : w ∈ lower output :: spellings := by
        rcases spelled.listed with o | m
        · rw [← spelled.letters,o]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ m
      refine all w listed ?_
      have := wide2 w listed
      rw [front,List.take_take,show min 2 n = 2 by omega]
      rfl
    have five : n = 5 := by rw [← wide,only_]; rfl
    subst five
    by_cases reach : 5 ≤ ([45#u8,111#u8] ++ r).length
    · have p5 : (([45#u8,111#u8] ++ r) ++ x).take 5 = ([45#u8,111#u8] ++ r).take 5 := List.take_append_of_le_length reach
      rw [p5] at spelled
      have := kept _ (([45#u8,111#u8] ++ r).drop 5 ++ suf) w spelled
      rw [← List.append_assoc,List.take_append_drop,← split,h] at this
      cases this
    · obtain ⟨y,rfl⟩ : ∃ y, x = 45#u8 :: y := by
        cases x with
        | nil => simp at dash
        | cons c y => simp at dash; exact ⟨y,by rw [dash]⟩
      rw [only_] at front
      have low : core.str.lowerAscii 45#u8 = 45 := by decide +kernel
      match r, reach with
      | [], _ => simp [lower,low] at front
      | [a], _ => simp [lower,low] at front
      | [a,b], _ => simp [lower,low] at front
      | _ :: _ :: _ :: _, reach => simp at reach

/-- The word for native bytes keeps its spelling, and the token is what follows it. -/
theorem token_found (word pre suf m : List Std.U8) (cut : Cut word pre suf m) (s : Str) (is : Slice.val s = pre ++ m ++ digits suf) :
    ∃ tail : Str, register s = ok (s,some tail) ∧ Slice.val tail = m ++ digits suf := by
  obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩,⟨c1,c2⟩,d1,d2,d3⟩ := markers
  by_cases empty : pre = []
  · subst empty
    rw [List.nil_append] at is
    obtain ⟨r,join⟩ := joined_runs s
    refine ⟨s,?_,is⟩
    rw [register_exact s r join]
    rcases cut.marker with rfl | ⟨rfl,-⟩
    · have here : mark <+: Slice.val s := by rw [is]; exact List.prefix_append ..
      rw [ite_eq_right (apart b1 b2 here),ite_eq_left (.inl here)]
    · have here : whole <+: Slice.val s := by rw [is]; exact List.prefix_append ..
      rw [ite_eq_right (apart c1 c2 here),ite_eq_left (.inr here)]
  · obtain rfl : m = mark := cut.marker.resolve_right fun h => empty h.2
    have away : ¬ [45#u8,45#u8,98#u8] <+: Slice.val s := by rw [is,List.append_assoc]; exact cut_start _ _ _ _ cut empty _
    have none1 : ¬ quote <+: Slice.val s := fun h => away (d3.trans h)
    have none2 : ¬ (mark <+: Slice.val s ∨ whole <+: Slice.val s) := fun h => away (h.elim d1.trans d2.trans)
    have join : ∃ p t : Str, joined_token s = ok (some (p,t)) ∧ Slice.val t = mark ++ digits suf := by
      have shown := cut.shown
      cases h : joined word with
      | some n =>
        rw [h] at shown
        have size : pre.length = n := shown
        obtain ⟨-,w,wide,spelled⟩ := known _ _ h
        have : word.take n = pre := by rw [cut.split,← size,List.take_left]
        rw [this] at spelled
        have same := kept pre (mark ++ digits suf) w spelled
        rw [← List.append_assoc,← is,wide] at same
        have rest : (Slice.val s).drop n = mark ++ digits suf := by rw [is,← size,List.append_assoc,List.drop_left]
        have found := joined_some s n same
        rw [ite_eq_left (by rw [rest]; exact List.prefix_append ..)] at found
        obtain ⟨p,t,run,-,tv⟩ := found
        exact ⟨p,t,run,tv.trans rest⟩
      | none =>
        simp only [h] at shown
        split at shown
        · next o =>
          have two : [45#u8,111#u8] <+: pre := List.prefix_of_prefix_length_le o (cut.split ▸ List.prefix_append ..) shown
          have opt : [45#u8,111#u8] <+: Slice.val s := by rw [is,List.append_assoc]; exact two.trans (List.prefix_append ..)
          have same := unchanged word pre suf (mark ++ digits suf) cut.split h two shown (by rw [mark_bytes]; rfl)
          rw [← List.append_assoc,← is] at same
          obtain ⟨p,t,run,-,tv⟩ := embedded_exact s pre (digits suf) is (fun d h => (plain suf d h).2)
          exact ⟨p,t,by rw [joined_none s same,ite_eq_left opt,run],tv⟩
        · exact absurd shown empty
    obtain ⟨p,t,join,tv⟩ := join
    refine ⟨t,?_,tv⟩
    rw [register_exact s _ join,ite_eq_right none1,ite_eq_right none2]
    rfl

theorem encode_exact (p : Str) (b : Slice Std.U8) (valid : p.utf8.IsValidUTF8) (few : (Slice.val p).length + b.val.length * 2 ≤ Std.Usize.max) :
    ∃ t, encode p b = ok t ∧ bytes t = Slice.val p ++ digits b.val := by
  obtain ⟨m,mul,mulw,mv⟩ := Straight.timesSize (Slice.len b) 2#usize (by simpa using (by omega : b.val.length * 2 ≤ Std.Usize.max))
  have mv : m.val = b.val.length * 2 := by simpa using mv
  have pv : (Slice.len p).val = (Slice.val p).length := by simp
  obtain ⟨n,add,addw,-⟩ := Straight.plusSize (Slice.len p) m (by rw [mv,pv]; exact few)
  obtain ⟨t,push,tv⟩ := append "" p valid
  obtain ⟨u,run,uv⟩ := push_exact t b
  refine ⟨u,?_,by rw [uv,tv]; rfl⟩
  simp only [encode,core.str.Str.len,alloc.string.String.with_capacity,mul,mulw,add,addw,lift,bind_ok,push]
  exact run

private theorem valid_mark : (FILE : Str).utf8.IsValidUTF8 := by unfold FILE; exact literal_valid _ _
private theorem valid_whole : (OPTION_WORD : Str).utf8.IsValidUTF8 := by unfold OPTION_WORD; exact literal_valid _ _
private theorem valid_quote : (LITERAL : Str).utf8.IsValidUTF8 := by unfold LITERAL; exact literal_valid _ _

private theorem option_exact (reads : Reads σ) (b : Slice Std.U8) : ∃ o, option_prefix b = ok o ∧
    match o with
    | none => joined b.val = none ∧ ¬ [45#u8,111#u8] <+: b.val
    | some n => n.val ≤ b.val.length ∧ (∀ p : Str, Slice.val p = b.val.take n.val → p.utf8.IsValidUTF8) ∧
        (joined b.val = some n.val ∨ joined b.val = none ∧ [45#u8,111#u8] <+: b.val ∧ 2 ≤ n.val) := by
  obtain ⟨o,run,is⟩ := prefix_exact b
  cases o with
  | some n =>
    have is : joined b.val = some n.val := is.symm
    obtain ⟨inside,w,-,spelled⟩ := known _ _ is
    refine ⟨some n,by simp only [option_prefix,run,bind_ok],inside,fun p pv => ascii p ?_,.inl is⟩
    rw [pv]; exact small _ _ spelled
  | none =>
    have is : joined b.val = none := is.symm
    by_cases h : [45#u8,111#u8] <+: b.val
    · obtain ⟨n,cut,two,inside,valid⟩ := reads b h
      refine ⟨some n,?_,inside,valid,.inr ⟨is,h,two⟩⟩
      simp [option_prefix,run,starts,lift,h,cut]
    · refine ⟨none,?_,is,h⟩
      simp [option_prefix,run,starts,lift,h]

/-- The word that stands for native bytes. -/
theorem native_exact (reads : Reads σ) (b : Slice Std.U8) (few : 2 * b.val.length + 30 ≤ Std.Usize.max) :
    ∃ t pre suf m, native_token b = ok t ∧ Cut b.val pre suf m ∧ bytes t = pre ++ m ++ digits suf := by
  obtain ⟨o,opt,shape⟩ := option_exact reads b
  have w1 : (Slice.val FILE).length = 28 := mark_length
  have w2 : (Slice.val OPTION_WORD).length = 30 := by decide +kernel
  cases o with
  | none =>
    obtain ⟨none1,none2⟩ := shape
    obtain ⟨t,run,tv⟩ := encode_exact FILE b valid_mark (by omega)
    obtain ⟨u,run',uv⟩ := encode_exact OPTION_WORD b valid_whole (by omega)
    have shown : match joined b.val with
        | some n => ([] : List Std.U8).length = n
        | none => if [45#u8,111#u8] <+: b.val then 2 ≤ ([] : List Std.U8).length else ([] : List Std.U8) = [] := by
      rw [none1]; simp [none2]
    by_cases h : [45#u8] <+: b.val ∨ [64#u8] <+: b.val
    · refine ⟨u,[],b.val,whole,?_,⟨rfl,.inr ⟨rfl,rfl⟩,shown⟩,by rw [uv]; rfl⟩
      simp only [native_token,opt,starts,lift,bind_ok]
      by_cases a : [45#u8] <+: b.val
      · simp [a,run']
      · simp [a,h.resolve_left a,run']
    · refine ⟨t,[],b.val,mark,?_,⟨rfl,.inl rfl,shown⟩,by rw [tv]; rfl⟩
      rw [not_or] at h
      simp only [native_token,opt,starts,lift,bind_ok]
      simp [h.1,h.2,run]
  | some n =>
    obtain ⟨inside,valid,shape⟩ := shape
    obtain ⟨⟨p,q⟩,cut,pv,qv⟩ : ∃ r : Slice Std.U8 × Slice Std.U8, core.slice.Slice.split_at b n = ok r ∧ r.1.val = b.val.take n.val ∧
        r.2.val = b.val.drop n.val := by
      simp [core.slice.Slice.split_at,inside,Slice.drop]
    have good : Str.utf8 p |>.IsValidUTF8 := valid p pv
    have l1 : (Slice.len FILE).val = 28 := by simpa using w1
    have l2 : (Slice.len q).val = b.val.length - n.val := by simp [qv]
    obtain ⟨a,add,addw,av⟩ := Straight.plusSize n (Slice.len FILE) (by omega)
    obtain ⟨m,mul,mulw,mv⟩ := Straight.timesSize 2#usize (Slice.len q) (by rw [l2]; simp; omega)
    have mv : m.val = 2 * (b.val.length - n.val) := by rw [mv,l2]; rfl
    obtain ⟨z,sum,sumw,-⟩ := Straight.plusSize a m (by omega)
    obtain ⟨t1,push1,v1⟩ := append "" p good
    obtain ⟨t2,push2,v2⟩ := append t1 FILE valid_mark
    obtain ⟨t3,push3,v3⟩ := push_exact t2 q
    have decode : core.str.converts.from_utf8 p = ok (.Ok p) := by
      unfold core.str.converts.from_utf8
      rw [ite_eq_left (ByteArray.validateUTF8_eq_true_iff.mpr good)]
    refine ⟨t3,b.val.take n.val,b.val.drop n.val,mark,?_,⟨(List.take_append_drop _ _).symm,.inl rfl,?_⟩,?_⟩
    · simp only [native_token,opt,cut,uncurry,core.str.Str.len,add,addw,mul,mulw,sum,sumw,lift,bind_ok,
        alloc.string.String.with_capacity,decode,core.result.Result.unwrap]
      exact (Straight.pass rfl _).trans ((Straight.pass push1 _).trans ((Straight.pass push2 _).trans push3))
    · have size : (b.val.take n.val).length = n.val := by rw [List.length_take]; omega
      rcases shape with e | ⟨e,o,two⟩
      · rw [e]; exact size
      · simp only [e,o,ite_true,size]; exact two
    · rw [v3,v2,v1,pv,qv]
      rfl

/-- An argument in UTF-8 comes back as itself, even when it looks like one of these words. -/
theorem text_returns (arg : List Std.U8) (expand : Bool) (few : arg.length + 29 ≤ Std.Usize.max) (t : String)
    (text : std.ffi.os_str.OsString.into_string arg = ok (.Ok t)) :
    ∃ w, token arg expand = ok w ∧ (bytes w = arg ∨ bytes w = quote ++ arg) ∧
      ∀ s : Str, Slice.val s = bytes w → ∃ o, register s = ok (o,none) ∧ Slice.val o = arg := by
  have tv : bytes t = arg := by
    unfold std.ffi.os_str.OsString.into_string at text
    simp only [String.fromUTF8?] at text
    split at text
    · next u found =>
      split at found
      · next valid =>
        simp only [ok.injEq,core.result.Result.Ok.injEq] at text
        subst text
        exact of_list _ _ (by rw [← Option.some.inj found]; rfl)
      · cases found
    · simp at text
  have w3 : quote.length = 29 := by decide +kernel
  obtain ⟨s,borrow_,sv,valid⟩ := borrow t (by rw [tv]; omega)
  rw [tv] at sv
  obtain ⟨r,join⟩ := joined_runs s
  have escape : needs_escape s = ok (decide (mark <+: arg ∨ whole <+: arg ∨ quote <+: arg ∨ r.isSome = true)) := by
    unfold needs_escape
    simp only [starts_str,bind_ok,join,sv,show Slice.val FILE = mark from rfl,show Slice.val OPTION_WORD = whole from rfl,
      show Slice.val LITERAL = quote from rfl]
    by_cases a : mark <+: arg <;> by_cases b : whole <+: arg <;> by_cases c : quote <+: arg <;>
      simp [a,b,c,core.option.Option.is_some]
  by_cases h : mark <+: arg ∨ whole <+: arg ∨ quote <+: arg ∨ r.isSome = true
  · obtain ⟨n,add,addw,-⟩ := Straight.plusSize (Slice.len LITERAL) (Slice.len s) (by
      have a : (Slice.len LITERAL).val = 29 :=
        (show (Slice.len LITERAL).val = (Slice.val LITERAL).length by simp).trans w3
      have b : (Slice.len s).val = arg.length := (show (Slice.len s).val = (Slice.val s).length by simp).trans (by rw [sv])
      omega)
    obtain ⟨t1,push1,v1⟩ := append "" LITERAL valid_quote
    obtain ⟨t2,push2,v2⟩ := append t1 s valid
    have out : bytes t2 = quote ++ arg := by rw [v2,v1,sv]; rfl
    refine ⟨t2,?_,.inr out,fun z zv => ?_⟩
    · simp only [token,text,bind_ok,borrow_,escape,h,decide_true,ite_true,literal,core.str.Str.len,add,addw,lift,
        alloc.string.String.with_capacity,push1,push2]
    · rw [out] at zv
      obtain ⟨r,join⟩ := joined_runs z
      refine ⟨_,by rw [register_exact z r join,ite_eq_left (by rw [zv]; exact List.prefix_append ..)],?_⟩
      simp [Str.dropBytes,zv]
  · refine ⟨t,?_,.inl tv,fun z zv => ?_⟩
    · simp only [token,text,bind_ok,borrow_,escape,h,decide_false,Bool.false_eq_true,ite_false]
    · have same : z = s := by apply Slice.ext; exact zv.trans (tv.trans sv.symm)
      subst same
      simp only [not_or] at h
      refine ⟨z,?_,sv⟩
      rw [register_exact z r join,sv,ite_eq_right h.2.2.1,ite_eq_right (not_or.mpr ⟨h.1,h.2.1⟩)]
      have : r = none := by simpa using h.2.2.2
      rw [this]; rfl

end NativeWords

open NativeWords
#print axioms text_returns
#print axioms native_exact
#print axioms token_found
