import ResponseQuoted

/-! `posix_words`, the loop that splits a whole POSIX response file. -/
open Aeneas Aeneas.Std Result ControlFlow bald_response_bytes bald_response_bytes.quoting
namespace CliResponse.Extracted
set_option linter.unusedSimpArgs false

deriving instance DecidableEq for ByteKind

/-- The words of a file. Separators before a word are skipped one by one. -/
def posixTexts (gnu : Bool) : Octets → List Octets
  | [] => []
  | b :: rest =>
    if byteKind gnu b.val = .space then posixTexts gnu rest
    else
      let word := posixText gnu .Unquoted (b :: rest)
      word.1 :: posixTexts gnu (rest.drop (word.2 - 1))
termination_by bytes => bytes.length
decreasing_by all_goals simp

private theorem same_kind (a b : ByteKind) : PosixByte.Insts.CoreCmpPartialEqPosixByte.eq (kind a) (kind b) = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [kind,PosixByte.Insts.CoreCmpPartialEqPosixByte.eq,Discriminant.read_discriminant,PosixByte.read_discriminant]

private theorem kind_end_exact (gnu : Bool) (bytes : Slice Std.U8) (k : ByteKind) (i : Std.Usize) (inside : i.val ≤ bytes.val.length) :
    ∃ (j : Std.Usize) (seg : Octets), kind_end_loop gnu bytes i (kind k) = ok j ∧ bytes.val.drop i.val = seg ++ bytes.val.drop j.val ∧
      j.val = i.val + seg.length ∧ j.val ≤ bytes.val.length ∧ (∀ b ∈ seg, byteKind gnu b.val = k) ∧
      ∀ b rest, bytes.val.drop j.val = b :: rest → byteKind gnu b.val ≠ k := by
  have limit := bytes.property
  induction n : bytes.val.length - i.val using Nat.strongRecOn generalizing i with
  | _ n ih =>
    cases tail : bytes.val.drop i.val with
    | nil =>
      refine ⟨i,[],leave ?_,by simp [tail],rfl,inside,by simp,by simp [tail]⟩
      simp only [kind_end_loop.body,beyond bytes i tail,ite_false]
    | cons b rest =>
      obtain ⟨long,go⟩ := below bytes i b rest tail
      have read := at_index bytes i b rest tail
      by_cases a : byteKind gnu b.val = k
      · obtain ⟨m,add,addw,mv⟩ := Straight.plusSize i 1#usize (by simpa using (by omega : i.val + 1 ≤ Std.Usize.max))
        have mv : m.val = i.val + 1 := by simpa using mv
        have next : bytes.val.drop m.val = rest := by rw [mv,← List.drop_drop,tail]; rfl
        obtain ⟨j,seg,run,split,jv,jl,all,stop⟩ := ih (bytes.val.length - m.val) (by omega) m (by omega) rfl
        refine ⟨j,b :: seg,(turn ?_).trans run,by rw [List.cons_append,← split,next],by simp; omega,jl,by simpa using ⟨a,all⟩,stop⟩
        simp only [kind_end_loop.body,go,ite_true,read,bind_ok,table,same_kind,a,decide_true,add,addw,lift]
      · refine ⟨i,[],leave ?_,by simp [tail],rfl,inside,by simp,?_⟩
        · simp only [kind_end_loop.body,go,ite_true,read,bind_ok,table,same_kind,a,decide_false,Bool.false_eq_true,ite_false]
        · intro c more e
          rw [tail] at e
          cases e
          exact a

theorem posixText_short (gnu : Bool) (q : Quote) (bytes : Octets) : (posixText gnu q bytes).1.length ≤ (posixText gnu q bytes).2 := by
  induction n : bytes.length using Nat.strongRecOn generalizing q bytes with
  | _ n ih =>
    rw [posixText.eq_def]
    cases bytes with
    | nil => simp
    | cons b rest =>
      simp only [List.length_cons] at n ⊢
      split
      · simp
      · have more := ih _ (by rw [List.length_drop]; omega) (parseStep gnu q b rest.head?).2 (rest.drop ((parseStep gnu q b rest.head?).1.consumed.val - 1)) rfl
        have one : (parseStep gnu q b rest.head?).1.literal.toList.length ≤ 1 := by cases (parseStep gnu q b rest.head?).1.literal <;> simp
        simp only [List.length_append]
        omega

theorem word_moves (gnu : Bool) (b : Std.U8) (rest : Octets) (h : byteKind gnu b.val ≠ .space) :
    0 < (posixText gnu .Unquoted (b :: rest)).2 := by
  have moves : (parseStep gnu .Unquoted b rest.head?).1.consumed.val ≠ 0 := by
    unfold parseStep escape
    rcases k : byteKind gnu b.val with _ | _ | _
    · simp
    · exact absurd k h
    · cases gnu <;> cases rest.head? <;> by_cases s : b = 92#u8 <;> simp [s]
  rw [posixText.eq_def]
  simp only [moves,ite_false]
  omega

/-- The first word, and the words after it. -/
theorem texts_word (gnu : Bool) (b : Std.U8) (rest : Octets) (h : byteKind gnu b.val ≠ .space) :
    posixTexts gnu (b :: rest) = (posixText gnu .Unquoted (b :: rest)).1 ::
      posixTexts gnu ((b :: rest).drop (posixText gnu .Unquoted (b :: rest)).2) := by
  have moves := word_moves gnu b rest h
  rw [posixTexts.eq_def]
  simp only [h,ite_false]
  obtain ⟨n,e⟩ : ∃ n, (posixText gnu .Unquoted (b :: rest)).2 = n + 1 := ⟨_,(Nat.succ_pred_eq_of_pos moves).symm⟩
  rw [e]
  rfl

theorem texts_spaces (gnu : Bool) (xs t : Octets) (h : ∀ b ∈ xs, byteKind gnu b.val = .space) : posixTexts gnu (xs ++ t) = posixTexts gnu t := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.cons_append,posixTexts.eq_def]
    simp only [h b (by simp),ite_true]
    exact ih fun b m => h b (by simp [m])

/-- A plain word ends at a separator or at the end of the file. -/
private theorem plain_text (gnu : Bool) (xs t : Octets) (plain : ∀ b ∈ xs, byteKind gnu b.val = .plain)
    (ends : ∀ b rest, t = b :: rest → byteKind gnu b.val = .space) : posixText gnu .Unquoted (xs ++ t) = (xs,xs.length) := by
  have none_ : posixText gnu .Unquoted t = ([],0) := by
    rw [posixText.eq_def]
    cases t with
    | nil => rfl
    | cons b rest => simp [parseStep,ends b rest rfl]
  rw [posix_scanned gnu xs t (fun b m => by simpa [Scanned] using plain b m),none_]
  simp

private theorem pushed {α} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w,run,wv⟩ := Straight.result (alloc.vec.Vec.push_spec v x h)
  exact ⟨w,run,wv⟩

private theorem splits (gnu : Bool) (bytes : Slice Std.U8) (at_ : Std.Usize) (out : alloc.vec.Vec Std.U8) (words : alloc.vec.Vec Word)
    (inside : at_.val ≤ bytes.val.length) (short : out.val.length ≤ at_.val) (few : words.val.length ≤ at_.val)
    (room : 2 * bytes.val.length ≤ Std.Usize.max) :
    ∃ vs v new, posix_words_loop gnu bytes out words at_ = ok (vs,v) ∧ out.val <+: v.val ∧ vs.val = words.val ++ new ∧
      new.map (wordOf bytes v) = posixTexts gnu (bytes.val.drop at_.val) := by
  induction n : bytes.val.length - at_.val using Nat.strongRecOn generalizing at_ out words with
  | _ n ih =>
    cases tail : bytes.val.drop at_.val with
    | nil =>
      refine ⟨words,out,[],leave ?_,List.prefix_rfl,by simp,by simp [posixTexts]⟩
      simp only [posix_words_loop.body,beyond bytes at_ tail,ite_false]
    | cons b rest =>
      obtain ⟨long,go⟩ := below bytes at_ b rest tail
      obtain ⟨j,seg,run,split,jv,jl,plain,stop⟩ := kind_end_exact gnu bytes .plain at_ inside
      change kind_end_loop gnu bytes at_ .Plain = ok j at run
      by_cases quoted : ∃ c more, bytes.val.drop j.val = c :: more ∧ byteKind gnu c.val ≠ .space
      · obtain ⟨c,more,there,syn⟩ := quoted
        obtain ⟨jlong,jgo⟩ := below bytes j c more there
        have read := at_index bytes j c more there
        have first : byteKind gnu b.val ≠ .space := by
          cases seg with
          | nil => rw [List.nil_append,there,tail] at split; cases split; exact syn
          | cons x xs => rw [tail] at split; cases split; rw [plain b (by simp)]; simp
        obtain ⟨w,s,v,word,shape,text,sv⟩ := quoted_word_exact gnu false bytes at_ j out (by omega) (by omega)
          (by rw [split,jv,Nat.add_sub_cancel_left,List.take_left]; exact fun b m => by simpa [Scanned] using plain b m) (by omega) (by omega)
        have wt (xs : Octets) : wordText false gnu xs = posixText gnu .Unquoted xs := by simp [wordText]
        rw [wt] at shape text sv
        have within := posixText_within gnu .Unquoted (bytes.val.drop at_.val)
        have shorter := posixText_short gnu .Unquoted (bytes.val.drop at_.val)
        have moves := word_moves gnu b rest first
        rw [← tail] at moves
        rw [List.length_drop] at within
        have grown : out.val <+: v.val := by rcases shape with rfl | e; exacts [List.prefix_rfl,⟨_,e.symm⟩]
        have size : v.val.length ≤ s.val := by
          rcases shape with rfl | e
          · omega
          · rw [e,List.length_append]; omega
        obtain ⟨ws,push,wsv⟩ := pushed words w (by omega)
        obtain ⟨vs,u,new,rest_,pre,vsv,texts⟩ := ih (bytes.val.length - s.val) (by omega) s v ws (by omega) size (by rw [wsv]; simp; omega) rfl
        refine ⟨vs,u,w :: new,(turn ?_).trans rest_,grown.trans pre,by rw [vsv,wsv]; simp,?_⟩
        · have ne : j ≠ Slice.len bytes := fun h => by have := length_val bytes; rw [← h] at this; omega
          simp only [posix_words_loop.body,go,ite_true,kind_end,run,bind_ok,ne,ite_false,read,table,uncurry]
          rw [show PosixByte.Space = kind .space from rfl,same_kind]
          simp only [bind_ok,syn,decide_false,Bool.false_eq_true,ite_false,word,uncurry,push]
        · rw [List.map_cons,text u pre,texts,← tail,sv,← List.drop_drop]
          conv => rhs; rw [tail,texts_word gnu b rest first,← tail]
      · have ends : ∀ c more, bytes.val.drop j.val = c :: more → byteKind gnu c.val = .space :=
          fun c more e => Classical.byContradiction fun h => quoted ⟨c,more,e,h⟩
        have test : (if j = Slice.len bytes then ok true else do
            let i2 ← Slice.index_usize bytes j
            let pb ← posix_byte_kind gnu i2
            PosixByte.Insts.CoreCmpPartialEqPosixByte.eq pb PosixByte.Space) = ok true := by
          split
          · rfl
          · rename_i ne
            cases there : bytes.val.drop j.val with
            | nil =>
              have := List.drop_eq_nil_iff.mp there
              exact absurd (UScalar.eq_of_val_eq (by rw [length_val]; omega)) ne
            | cons c more =>
              rw [at_index bytes j c more there]
              simp only [bind_ok,table]
              rw [show PosixByte.Space = kind .space from rfl,same_kind,ends c more there]
              rfl
        by_cases empty : at_ < j
        · have low : at_.val < j.val := empty
          obtain ⟨ws,push,wsv⟩ := pushed words (.Input ⟨at_,j⟩) (by omega)
          obtain ⟨vs,u,new,rest_,pre,vsv,texts⟩ := ih (bytes.val.length - j.val) (by omega) j out ws jl (by omega) (by rw [wsv]; simp; omega) rfl
          refine ⟨vs,u,.Input ⟨at_,j⟩ :: new,(turn ?_).trans rest_,pre,by rw [vsv,wsv]; simp,?_⟩
          · simp only [posix_words_loop.body,go,ite_true,kind_end,run,bind_ok,test,empty,push]
          · have first : byteKind gnu b.val ≠ .space := by
              cases seg with
              | nil => simp at jv; omega
              | cons x xs => rw [tail] at split; cases split; rw [plain b (by simp)]; simp
            have word := plain_text gnu seg _ plain ends
            rw [← split,tail] at word
            rw [List.map_cons,texts,texts_word gnu b rest first,word,← tail,split,List.drop_left,wordOf]
            congr 1
            have : (bytes.val.take j.val).drop at_.val = (bytes.val.drop at_.val).take (j.val - at_.val) := by rw [List.drop_take]
            rw [this,split,jv,Nat.add_sub_cancel_left,List.take_left]
        · have here : j = at_ := UScalar.eq_of_val_eq (by have : ¬ at_.val < j.val := empty; omega)
          subst here
          obtain ⟨m,sp,run2,split2,mv,ml,spaces,_⟩ := kind_end_exact gnu bytes .space j inside
          change kind_end_loop gnu bytes j .Space = ok m at run2
          have some_ : 0 < sp.length := by
            cases sp with
            | nil =>
              rename_i stops
              rw [List.nil_append] at split2
              exact absurd (ends b rest tail) (stops b rest (split2 ▸ tail))
            | cons => simp
          obtain ⟨vs,u,new,rest_,pre,vsv,texts⟩ := ih (bytes.val.length - m.val) (by omega) m out words ml (by omega) (by omega) rfl
          refine ⟨vs,u,new,(turn ?_).trans rest_,pre,vsv,?_⟩
          · simp only [posix_words_loop.body,go,ite_true,kind_end,run,bind_ok,test,empty,ite_false,run2]
          · rw [texts,← tail,split2,texts_spaces gnu sp _ spaces]

/-- The shipped loop finds the words that `posixTexts` gives. -/
theorem posix_words_exact (gnu : Bool) (bytes : Slice Std.U8) (room : 2 * bytes.val.length ≤ Std.Usize.max) :
    ∃ words v, posix_words gnu bytes (alloc.vec.Vec.new Std.U8) = ok (words,v) ∧
      words.val.map (wordOf bytes v) = posixTexts gnu bytes.val := by
  obtain ⟨vs,v,new,run,_,e,texts⟩ := splits gnu bytes 0#usize (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Word) (by simp) (by simp) (by simp) room
  refine ⟨vs,v,run,?_⟩
  rw [e]
  simpa using texts

end CliResponse.Extracted

open CliResponse.Extracted
#print axioms posix_words_exact
