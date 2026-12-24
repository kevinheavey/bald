import ResponseFiles

/-! The fast path for a word that has a quote: finishing it from there gives what the full decoder gives. -/
open Aeneas Aeneas.Std Result ControlFlow bald_response_bytes bald_response_bytes.quoting
namespace CliResponse.Extracted
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A byte that the caller's scan passes over before the first quote. -/
def Scanned (windows gnu : Bool) (b : Std.U8) : Prop :=
  if windows then b ≠ 34#u8 ∧ windowsSpace b.val = false else byteKind gnu b.val = .plain

/-- What a quoted part holds before the next quote or backslash. -/
def Inside (quote b : Std.U8) : Prop := b ≠ quote ∧ b ≠ 92#u8

theorem posix_scanned (gnu : Bool) (xs t : Octets) (plain : ∀ b ∈ xs, Scanned false gnu b) :
    posixText gnu .Unquoted (xs ++ t) = (xs ++ (posixText gnu .Unquoted t).1,xs.length + (posixText gnu .Unquoted t).2) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have kind : byteKind gnu b.val = .plain := by simpa [Scanned] using plain b (by simp)
    rw [List.cons_append,posixText.eq_def]
    simp [parseStep,kind,ih (fun b h => plain b (by simp [h]))]
    omega

private theorem windows_scanned (n : Nat) (xs t : Octets) (plain : ∀ b ∈ xs, Scanned true false b)
    (last : xs.getLast? ≠ some 92#u8) (first : xs = [] → n = 0) :
    windowsText false n (xs ++ 34#u8 :: t) = (List.replicate n 92#u8 ++ xs ++ (windowsText false 0 (34#u8 :: t)).1,
      n + xs.length + (windowsText false 0 (34#u8 :: t)).2) := by
  induction xs generalizing n with
  | nil => simp [first rfl]
  | cons b xs ih =>
    have kind : b ≠ 34#u8 ∧ windowsSpace b.val = false := by simpa [Scanned] using plain b (by simp)
    have others := fun b h => plain b (List.mem_cons_of_mem _ h)
    rw [List.cons_append,windowsText.eq_def]
    by_cases slash : b = 92#u8
    · subst slash
      have more : xs ≠ [] := by rintro rfl; simp at last
      have last : xs.getLast? ≠ some 92#u8 := by
        obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_ne_nil more
        rwa [List.getLast?_cons_cons] at last
      simp only [ite_true]
      rw [ih (n + 1) others last (fun h => absurd h more)]
      simp [List.replicate_succ']
      omega
    · have last : xs.getLast? ≠ some 92#u8 := by
        cases xs with
        | nil => simp
        | cons c cs => rwa [List.getLast?_cons_cons] at last
      simp [slash,kind,ih 0 others last (fun _ => rfl)]
      omega

private theorem posix_inside (gnu : Bool) (quote : Std.U8) (is : quote = 34#u8 ∨ quote = 39#u8) (xs t : Octets) (free : ∀ b ∈ xs, Inside quote b) :
    posixText gnu (if quote = 34#u8 then .Double else .Single) (xs ++ t) =
      (xs ++ (posixText gnu (if quote = 34#u8 then .Double else .Single) t).1,
        xs.length + (posixText gnu (if quote = 34#u8 then .Double else .Single) t).2) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨a,c⟩ := free b (by simp)
    have ih := ih (fun b h => free b (by simp [h]))
    rw [List.cons_append,posixText.eq_def]
    have step (next : Option Std.U8) : parseStep gnu (if quote = 34#u8 then .Double else .Single) b next =
        (⟨1#usize,some b⟩,if quote = 34#u8 then .Double else .Single) := by
      rcases is with rfl | rfl <;> cases kind : byteKind gnu b.val <;> simp [parseStep,kind,a,c]
    simp only [step]
    simp [ih]
    omega

private theorem windows_inside (xs t : Octets) (free : ∀ b ∈ xs, Inside 34#u8 b) :
    windowsText true 0 (xs ++ t) = (xs ++ (windowsText true 0 t).1,xs.length + (windowsText true 0 t).2) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨a,c⟩ := free b (by simp)
    rw [List.cons_append,windowsText.eq_def]
    simp [a,c,ih (fun b h => free b (by simp [h]))]
    omega

theorem length_val (s : Slice Std.U8) : (Slice.len s).val = s.val.length := rfl

theorem below (s : Slice Std.U8) (i : Std.Usize) (b : Std.U8) (rest : Octets) (tail : s.val.drop i.val = b :: rest) :
    i.val + rest.length + 1 = s.val.length ∧ i < Slice.len s := by
  have := congrArg List.length tail
  rw [List.length_drop,List.length_cons] at this
  rw [UScalar.lt_equiv,length_val]
  omega

theorem beyond (s : Slice Std.U8) (i : Std.Usize) (tail : s.val.drop i.val = []) : ¬ i < Slice.len s := by
  have := congrArg List.length tail
  rw [List.length_drop,List.length_nil] at this
  rw [UScalar.lt_equiv,length_val]
  omega

private theorem quoted_end_exact (bytes : Slice Std.U8) (quote : Std.U8) (i : Std.Usize) (inside : i.val ≤ bytes.val.length) :
    ∃ (j : Std.Usize) (seg : Octets), quoted_end_loop bytes i quote = ok j ∧ bytes.val.drop i.val = seg ++ bytes.val.drop j.val ∧
      j.val = i.val + seg.length ∧ j.val ≤ bytes.val.length ∧ (∀ b ∈ seg, Inside quote b) := by
  have limit := bytes.property
  induction n : bytes.val.length - i.val using Nat.strongRecOn generalizing i with
  | _ n ih =>
    cases tail : bytes.val.drop i.val with
    | nil =>
      refine ⟨i,[],leave ?_,by simp [tail],rfl,inside,by simp⟩
      simp only [quoted_end_loop.body,beyond bytes i tail,ite_false]
    | cons b rest =>
      obtain ⟨long,go⟩ := below bytes i b rest tail
      have read := at_index bytes i b rest tail
      by_cases a : b = quote
      · refine ⟨i,[],leave ?_,by simp [tail],rfl,inside,by simp⟩
        simp [quoted_end_loop.body,go,read,a]
      by_cases c : b = 92#u8
      · refine ⟨i,[],leave ?_,by simp [tail],rfl,inside,by simp⟩
        simp [quoted_end_loop.body,go,read,c]
      obtain ⟨k,add,addw,kv⟩ := Straight.plusSize i 1#usize (by simpa using (by omega : i.val + 1 ≤ Std.Usize.max))
      have kv : k.val = i.val + 1 := by simpa using kv
      have next : bytes.val.drop k.val = rest := by rw [kv,← List.drop_drop,tail]; rfl
      obtain ⟨j,seg,run,split,jv,jl,free⟩ := ih (bytes.val.length - k.val) (by omega) k (by omega) rfl
      refine ⟨j,b :: seg,(turn ?_).trans run,by rw [List.cons_append,← split,next],by simp; omega,jl,by simpa using ⟨⟨a,c⟩,free⟩⟩
      have a : b.val ≠ quote.val := fun h => a (UScalar.eq_of_val_eq h)
      have c : b.val ≠ 92 := fun h => c (UScalar.eq_of_val_eq h)
      simp [quoted_end_loop.body,go,read,a,c,add,addw,lift]

private theorem opens_exact (bytes : Slice Std.U8) (i : Std.Usize) (windows : Bool) (q : Std.U8) (rest : Octets)
    (tail : bytes.val.drop i.val = q :: rest) :
    ∃ b, opens_quote bytes i windows = ok b ∧ (b = true →
      if windows then q = 34#u8 ∧ (bytes.val.take i.val).getLast? ≠ some 92#u8 else q = 34#u8 ∨ q = 39#u8) := by
  obtain ⟨long,-⟩ := below bytes i q rest tail
  have read := at_index bytes i q rest tail
  unfold opens_quote
  cases windows with
  | false =>
    simp only [read,bind_ok,Bool.false_eq_true,ite_false]
    split
    · exact ⟨_,rfl,fun _ => .inl ‹_›⟩
    · exact ⟨_,rfl,fun e => .inr (by simpa using e)⟩
  | true =>
    simp only [read,bind_ok,ite_true]
    split
    · split
      · rename_i q zero
        subst zero
        exact ⟨_,rfl,fun _ => ⟨q,by simp⟩⟩
      · rename_i q zero
        have pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h => zero (UScalar.eq_of_val_eq h)
        obtain ⟨k,sub,subw,kv⟩ := Straight.minusSize i 1#usize (by simpa using pos)
        have kv : k.val = i.val - 1 := by simpa using kv
        obtain ⟨c,after,before⟩ : ∃ c after, bytes.val.drop k.val = c :: after :=
          List.exists_cons_of_length_pos (by rw [List.length_drop]; omega)
        have found := congrArg List.head? before
        rw [List.head?_drop,List.head?_cons,kv] at found
        refine ⟨c != 92#u8,by simp only [sub,subw,lift,bind_ok,at_index bytes k c after before],fun e => ⟨q,?_⟩⟩
        rw [List.getLast?_take,ite_eq_right (by omega),found]
        simpa using e
    · exact ⟨_,rfl,by simp⟩

private theorem ends_exact (bytes : Slice Std.U8) (i : Std.Usize) (quote : Std.U8) (small : bytes.val.length < Std.Usize.max) :
    ∃ b, ends_word bytes i quote = ok b ∧ (b = true → ∃ rest, bytes.val.drop i.val = quote :: rest ∧
      ∀ c ∈ rest.head?, white false c.val = true) := by
  unfold ends_word
  cases tail : bytes.val.drop i.val with
  | nil => exact ⟨false,by simp only [beyond bytes i tail,ite_false],by simp⟩
  | cons b rest =>
    obtain ⟨long,go⟩ := below bytes i b rest tail
    obtain ⟨k,add,addw,kv⟩ := Straight.plusSize i 1#usize (by simpa using (by omega : i.val + 1 ≤ Std.Usize.max))
    have kv : k.val = i.val + 1 := by simpa using kv
    have next : bytes.val.drop k.val = rest := by rw [kv,← List.drop_drop,tail]; rfl
    simp only [go,ite_true,at_index bytes i b rest tail,bind_ok]
    by_cases q : b = quote
    swap
    · exact ⟨false,by simp only [q,ite_false],by simp⟩
    simp only [q,ite_true,add,addw,lift,bind_ok]
    cases rest with
    | nil =>
      have ends : k = Slice.len bytes := UScalar.eq_of_val_eq (by rw [kv,length_val,← long]; rfl)
      exact ⟨true,by simp only [ends,ite_true],fun _ => ⟨[],by simp,by simp⟩⟩
    | cons c rest =>
      have ends : k ≠ Slice.len bytes := by
        intro h
        have := congrArg UScalar.val h
        rw [length_val,kv,← long,List.length_cons] at this
        omega
      exact ⟨white false c.val,by simp only [ends,ite_false,at_index bytes k c rest next,bind_ok,whitespace],
        fun w => ⟨c :: rest,by simp,by simpa using w⟩⟩

/-- The text that a word names in the input or in the decoded buffer. -/
def wordOf (input : Slice Std.U8) (decoded : alloc.vec.Vec Std.U8) : Word → Octets
  | .Input r => (input.val.take r.end.val).drop r.start.val
  | .Decoded r => (decoded.val.take r.end.val).drop r.start.val

private theorem suffix_of (s : Slice Std.U8) (i : Std.Usize) (h : i.val ≤ s.val.length) :
    ∃ t : Slice Std.U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s ⟨i⟩ = ok t ∧
      t.val = s.val.drop i.val := by
  obtain ⟨t,run,tv,-⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨i⟩ s h)
  exact ⟨t,run,tv⟩

private theorem finished (input : Slice Std.U8) (start stop : Std.Usize) (out v : alloc.vec.Vec Std.U8) (text : Octets) (vv : v.val = out.val ++ text) :
    ∃ w, (do
      let b ← alloc.vec.Vec.is_empty v
      if b then ok (Word.Input ⟨start,start⟩,stop,v) else ok (Word.Decoded ⟨alloc.vec.Vec.len out,alloc.vec.Vec.len v⟩,stop,v)) = ok (w,stop,v) ∧
      ∀ u, v.val <+: u.val → wordOf input u w = text := by
  have empty : alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by
    cases h : v.val <;> simp [alloc.vec.Vec.is_empty,h]
  by_cases e : v.val = []
  · refine ⟨.Input ⟨start,start⟩,by simp only [empty,e,decide_true,bind_ok,ite_true],?_⟩
    rw [e] at vv
    have : text = [] := (List.append_eq_nil_iff.mp vv.symm).2
    intro u _
    rw [this,wordOf]
    exact List.drop_eq_nil_of_le (by rw [List.length_take]; exact Nat.min_le_left _ _)
  · refine ⟨.Decoded ⟨alloc.vec.Vec.len out,alloc.vec.Vec.len v⟩,by simp only [empty,e,decide_false,bind_ok,Bool.false_eq_true,ite_false],?_⟩
    have a : (alloc.vec.Vec.len v).val = v.val.length := by simp
    have b : (alloc.vec.Vec.len out).val = out.val.length := by simp
    rintro u ⟨more,e⟩
    rw [wordOf,a,b,← e,List.take_left,vv,List.drop_left]

private theorem closing (windows gnu : Bool) (quote : Std.U8) (is : if windows then quote = 34#u8 else quote = 34#u8 ∨ quote = 39#u8) (rest : Octets)
    (ends : ∀ c ∈ rest.head?, white false c.val = true) :
    (if windows then windowsText true 0 (quote :: rest) else posixText gnu (if quote = 34#u8 then .Double else .Single) (quote :: rest)) = ([],1) := by
  cases windows with
  | true =>
    have is : quote = 34#u8 := by simpa using is
    subst is
    have stop : windowsText false 0 rest = ([],0) := by
      cases rest with
      | nil => simp [windowsText]
      | cons c rest =>
        have w := ends c (by simp)
        simp only [white,decide_eq_true_eq] at w
        have a : c ≠ 92#u8 := by rintro rfl; simp at w
        have b : c ≠ 34#u8 := by rintro rfl; simp at w
        have s : windowsSpace c.val = true := by simp only [windowsSpace,decide_eq_true_eq]; simp at w; omega
        rw [windowsText.eq_def]; simp [a,b,s]
    have apart : rest.head? ≠ some 34#u8 := by
      intro h
      have w := ends 34#u8 (by simp [h])
      simp [white] at w
    simp only [ite_true]
    rw [windowsText.eq_def]
    simp [show (34#u8 : Std.U8) ≠ 92#u8 by decide,apart,stop]
  | false =>
    have stop : posixText gnu .Unquoted rest = ([],0) := by
      cases rest with
      | nil => simp [posixText]
      | cons c rest =>
        have w := ends c (by simp)
        have kind : byteKind gnu c.val = .space := by
          simp only [white,decide_eq_true_eq,Bool.false_eq_true,false_and,or_false] at w
          unfold byteKind
          rw [ite_eq_left (by omega)]
        rw [posixText.eq_def]; simp [parseStep,kind]
    simp only [Bool.false_eq_true,ite_false] at is ⊢
    rw [posixText.eq_def]
    rcases is with rfl | rfl <;> cases gnu <;> simp [parseStep,byteKind,stop]

/-- The text of a word is what was scanned, the quoted part and the text after it. -/
private theorem in_parts (windows gnu : Bool) (q : Std.U8) (is : if windows then q = 34#u8 else q = 34#u8 ∨ q = 39#u8) (xs seg t : Octets)
    (scan : ∀ b ∈ xs, Scanned windows gnu b) (last : windows = true → xs.getLast? ≠ some 92#u8) (free : ∀ b ∈ seg, Inside q b) :
    wordText windows gnu (xs ++ q :: (seg ++ t)) =
      (let more := if windows then windowsText true 0 t else posixText gnu (if q = 34#u8 then .Double else .Single) t
       (xs ++ seg ++ more.1,xs.length + 1 + seg.length + more.2)) := by
  cases windows with
  | true =>
    have is : q = 34#u8 := by simpa using is
    subst is
    have scan : ∀ b ∈ xs, Scanned true false b := by simpa [Scanned] using scan
    simp only [wordText,ite_true]
    rw [windows_scanned 0 xs (seg ++ t) scan (last rfl) (fun _ => rfl),windowsText.eq_def]
    simp [show (34#u8 : Std.U8) ≠ 92#u8 by decide,windows_inside seg t free]
    omega
  | false =>
    simp only [Bool.false_eq_true,ite_false] at is
    simp only [wordText,Bool.false_eq_true,ite_false]
    rw [posix_scanned gnu xs _ scan,posixText.eq_def]
    have step : parseStep gnu .Unquoted q ((seg ++ t).head?) = (⟨1#usize,none⟩,if q = 34#u8 then .Double else .Single) := by
      rcases is with rfl | rfl <;> cases gnu <;> simp [parseStep,byteKind]
    simp only [step]
    simp [posix_inside gnu q is seg t free]
    omega

/-- Finishing a word from its first quote or backslash gives the text and the end that the full decoder gives,
and keeps the words decoded before. Decoding later words does not change this one. -/
theorem quoted_word_exact (gnu windows : Bool) (input : Slice Std.U8) (start cursor : Std.Usize) (out : alloc.vec.Vec Std.U8)
    (order : start.val ≤ cursor.val) (inside : cursor.val < input.val.length)
    (scan : ∀ b ∈ (input.val.drop start.val).take (cursor.val - start.val), Scanned windows gnu b)
    (small : input.val.length < Std.Usize.max) (room : out.val.length + input.val.length ≤ Std.Usize.max) :
    ∃ w stop v, response_word gnu input start cursor windows out = ok (w,stop,v) ∧
      (v = out ∨ v.val = out.val ++ (wordText windows gnu (input.val.drop start.val)).1) ∧
      (∀ u, v.val <+: u.val → wordOf input u w = (wordText windows gnu (input.val.drop start.val)).1) ∧
      stop.val = start.val + (wordText windows gnu (input.val.drop start.val)).2 := by
  obtain ⟨bytes,cut,bv⟩ := suffix_of input start (by omega)
  obtain ⟨p,sub,subw,pv⟩ := Straight.minusSize cursor start order
  have bl := congrArg List.length bv
  rw [List.length_drop] at bl
  rw [← bv] at scan ⊢
  rw [← pv] at scan
  obtain ⟨q,rest,tail⟩ : ∃ q rest, bytes.val.drop p.val = q :: rest := List.exists_cons_of_length_pos (by rw [List.length_drop]; omega)
  obtain ⟨long,-⟩ := below bytes p q rest tail
  have read := at_index bytes p q rest tail
  obtain ⟨opened,opens,shape⟩ := opens_exact bytes p windows q rest tail
  cases opened with
  | false =>
    obtain ⟨stop,v,run,vv,sv⟩ := read_word_exact windows gnu bytes out (by omega) (by omega)
    have bound := wordText_within windows gnu bytes.val
    obtain ⟨k,add,addw,kv⟩ := Straight.plusSize start stop (by omega)
    obtain ⟨w,ends,wv⟩ := finished input start k out v _ vv
    refine ⟨w,k,v,?_,.inr vv,wv,by rw [kv,sv]⟩
    rw [← ends]
    unfold read_word at run
    cases windows <;> simp only [Bool.false_eq_true,ite_false,ite_true] at run <;>
      simp only [response_word,cut,sub,subw,lift,bind_ok,quoted_prefix,opens,Bool.false_eq_true,ite_false,ite_true,run,uncurry,add,addw]
  | true =>
    have shape := shape rfl
    have qs : if windows then q = 34#u8 else q = 34#u8 ∨ q = 39#u8 := by cases windows <;> simp_all
    have last : windows = true → (bytes.val.take p.val).getLast? ≠ some 92#u8 := by rintro rfl; simp at shape; exact shape.2
    obtain ⟨i,add,addw,iv⟩ := Straight.plusSize p 1#usize (by simpa using (by omega : p.val + 1 ≤ Std.Usize.max))
    have iv : i.val = p.val + 1 := by simpa using iv
    have next : bytes.val.drop i.val = rest := by rw [iv,← List.drop_drop,tail]; rfl
    obtain ⟨j,seg,run,parted,jv,jl,free⟩ := quoted_end_exact bytes q i (by omega)
    rw [next] at parted
    have whole : bytes.val = bytes.val.take p.val ++ q :: (seg ++ bytes.val.drop j.val) := by
      rw [← parted,← tail,List.take_append_drop]
    have text := in_parts windows gnu q qs (bytes.val.take p.val) seg (bytes.val.drop j.val) scan last free
    rw [← whole] at text
    have pl : (bytes.val.take p.val).length = p.val := by rw [List.length_take]; omega
    rw [pl] at text
    have within := wordText_within windows gnu bytes.val
    obtain ⟨e,sum,sumw,ev⟩ := Straight.plusSize start j (by omega)
    obtain ⟨alone,ends,closes⟩ := ends_exact bytes j q (by omega)
    by_cases borrowed : p = 0#usize ∧ alone = true
    · obtain ⟨rfl,rfl⟩ := borrowed
      obtain ⟨after,split,blank⟩ := closes rfl
      have closed := closing windows gnu q qs after blank
      rw [split,closed] at text
      obtain ⟨c,past,pastw,cv⟩ := Straight.plusSize e 1#usize (by simpa [ev] using (by omega : start.val + j.val + 1 ≤ Std.Usize.max))
      obtain ⟨d,skip,skipw,dv⟩ := Straight.plusSize start 1#usize (by simpa using (by omega : start.val + 1 ≤ Std.Usize.max))
      have cv : c.val = e.val + 1 := by simpa using cv
      have dv : d.val = start.val + 1 := by simpa using dv
      have zero : (0#usize : Std.Usize).val = 0 := rfl
      refine ⟨.Input ⟨d,e⟩,c,out,?_,.inl rfl,fun _ _ => ?_,by rw [text,cv,ev]; simp only [zero] at iv ⊢; omega⟩
      · simp only [response_word,cut,sub,subw,lift,bind_ok,quoted_prefix,opens,ite_true,read,add,addw,quoted_end,run,ends,uncurry,
          sum,sumw,past,pastw,skip,skipw]
      · rw [text,wordOf,ev,dv]
        have from_start : input.val.take (start.val + j.val) = input.val.take start.val ++ bytes.val.take j.val := by rw [bv,List.take_add]
        have low : (input.val.take start.val).length = start.val := by rw [List.length_take]; omega
        have here : bytes.val.take j.val = q :: seg := by
          have : j.val = (q :: seg).length := by simp only [zero] at iv; simp; omega
          rw [this]
          conv => lhs; rw [whole]
          simp [zero]
        simp only [from_start,here]
        rw [← List.drop_drop]
        conv => lhs; rw [← low]
        simp [zero]
    have quoted : quoted_prefix bytes p windows = ok (some (j,false)) := by
      simp only [quoted_prefix,opens,bind_ok,ite_true,read,add,addw,lift,quoted_end,run]
      by_cases z : p = 0#usize
      · have : alone = false := by simpa [z] using borrowed
        simp only [z,ite_true,ends,bind_ok,this]
      · simp only [z,ite_false]
    obtain ⟨a,copied,av⟩ : ∃ a : alloc.vec.Vec Std.U8, (if p != 0#usize then (do
          let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes ⟨p⟩
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) else ok out) = ok a ∧ a.val = out.val ++ bytes.val.take p.val := by
      by_cases z : p = 0#usize
      · subst z; exact ⟨out,by simp,by simp⟩
      · obtain ⟨s,took,sv,-⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨p⟩ bytes (by change p.val ≤ bytes.val.length; omega))
        have sv : s.val = bytes.val.take p.val := by rw [sv]; simp [List.slice]
        obtain ⟨a,paste,av⟩ := pasted out s (by rw [sv,pl]; omega)
        exact ⟨a,by simp only [bne_iff_ne,ne_eq,z,not_false_eq_true,ite_true,core.slice.index.Slice.index,took,bind_ok,paste],by rw [av,sv]⟩
    have al := congrArg List.length av
    rw [List.length_append,pl] at al
    obtain ⟨s,took,sv,-⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i,j⟩ bytes (by change i.val ≤ j.val; omega) jl)
    have sv : s.val = seg := by
      rw [sv,List.slice]
      simp only [next,parted,jv,Nat.add_sub_cancel_left,List.take_left]
    obtain ⟨b,paste,bv'⟩ := pasted a s (by rw [sv]; omega)
    rw [sv] at bv'
    have bl' := congrArg List.length bv'
    rw [List.length_append,al] at bl'
    obtain ⟨t,last_part,tv⟩ := suffix_of bytes j jl
    have tl := congrArg List.length tv
    rw [List.length_drop] at tl
    have zero : (0#usize : Std.Usize).val = 0 := rfl
    obtain ⟨stop,v,go,vv,sv'⟩ : ∃ stop v, (if windows then windows_tail_loop t b true 0#usize
          else posix_tail_loop gnu 0#usize t b (if q = 34#u8 then .Double else .Single)) = ok (stop,v) ∧
        v.val = out.val ++ (wordText windows gnu bytes.val).1 ∧ stop.val + j.val = (wordText windows gnu bytes.val).2 := by
      cases windows with
      | true =>
        obtain ⟨stop,v,go,vv,sv⟩ := windows_loop t 0#usize b true (by omega) (by rw [zero]; omega) (by rw [zero]; omega)
        rw [zero,List.drop_zero,tv] at vv sv
        exact ⟨stop,v,go,by rw [vv,bv',av,text]; simp,by rw [sv,text]; simp; omega⟩
      | false =>
        obtain ⟨stop,v,go,vv,sv⟩ := posix_loop gnu t 0#usize b (if q = 34#u8 then .Double else .Single) (by rw [zero]; omega) (by rw [zero]; omega)
        rw [zero,List.drop_zero,tv] at vv sv
        exact ⟨stop,v,go,by rw [vv,bv',av,text]; simp,by rw [sv,text]; simp; omega⟩
    obtain ⟨k,past,pastw,kv⟩ := Straight.plusSize e stop (by omega)
    obtain ⟨w,ends,wv⟩ := finished input start k out v _ vv
    refine ⟨w,k,v,?_,.inr vv,wv,by rw [kv,ev]; omega⟩
    rw [← ends]
    have grown (n : Std.Usize) : (if n = 0#usize then alloc.vec.Vec.reserve alloc.alloc.Global out (core.cmp.impls.OrdUsize.min (Slice.len bytes) 256#usize)
        else ok out) = ok out := by split <;> rfl
    have mode : (if q = 34#u8 then ok Quote.Double else ok Quote.Single) = ok (if q = 34#u8 then Quote.Double else Quote.Single) := by split <;> rfl
    simp only [response_word,cut,sub,subw,lift,bind_ok,quoted,uncurry,alloc.vec.Vec.capacity,grown,Bool.false_eq_true,ite_false]
    simp only [copied,bind_ok,add,addw,took,paste,last_part,core.slice.index.Slice.index] at *
    cases windows <;> simp only [Bool.false_eq_true,ite_false,ite_true] at go <;>
      simp only [copied,read,mode,go,sum,sumw,past,pastw,add,addw,took,paste,last_part,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true]

end CliResponse.Extracted

open CliResponse.Extracted
#print axioms quoted_word_exact
