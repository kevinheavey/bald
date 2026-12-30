import ResponseWords

/-! Response files: what the shipped writer makes, reading it back, the fast path for quoted words, and the
byte order mark. -/
open Aeneas Aeneas.Std Result ControlFlow bald_response_bytes bald_response_bytes.quoting
namespace CliResponse.Extracted
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem windows_run_exact (out : alloc.vec.Vec Std.U8) (n : Std.Usize) (b : Std.U8)
    (room : out.val.length + n.val + 1 ≤ Std.Usize.max) :
    ∃ v, windows_run out n b = ok v ∧ v.val = out.val ++ List.replicate n.val 92#u8 ++ [b] := by
  have l : (alloc.vec.Vec.len out).val = out.val.length := by simp
  obtain ⟨m,add,addw,mv⟩ := Straight.plusSize (alloc.vec.Vec.len out) n (by rw [l]; omega)
  obtain ⟨u,grow,uv⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 out m 92#u8 rfl)
  have uv : u.val = out.val ++ List.replicate n.val 92#u8 := by
    rw [uv,mv,l]
    simp [List.resize]
  obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec u b (by rw [uv]; simp; omega))
  exact ⟨v,by simp only [windows_run,add,addw,lift,bind_ok,grow,push],by rw [vv,uv]⟩

private theorem pending_fits (n : Nat) (word : Octets) : n ≤ (windowsBody n word).length := by
  induction word generalizing n with
  | nil => simp [windowsBody]; omega
  | cons b word ih =>
    rw [windowsBody]
    split
    · have := ih (n + 1); omega
    · simp only [List.length_append,List.length_replicate]
      split <;> omega

private theorem windows_writes (word : Octets) (it : core.slice.iter.Iter Std.U8)
    (yields : (core.iter.traits.iterator.IteratorSliceIter Std.U8).Yields it word) (out : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (room : out.val.length + (windowsBody n.val word).length ≤ Std.Usize.max) :
    ∃ (v : alloc.vec.Vec Std.U8) (m : Std.Usize), write_argument_loop0 it out ⟨n⟩ = ok (v,⟨m⟩) ∧
      v.val ++ List.replicate (2 * m.val) 92#u8 = out.val ++ windowsBody n.val word := by
  induction yields generalizing out n with
  | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    exact ⟨out,n,leave (by simp only [write_argument_loop0.body,stop,bind_ok,uncurry]),by rw [windowsBody]⟩
  | @cons i j b word next _ ih =>
    have next : core.slice.iter.IteratorSliceIter.next _ = _ := next
    rw [windowsBody] at room ⊢
    by_cases slash : b = 92#u8
    · rw [ite_eq_left slash] at room ⊢
      have fits := pending_fits (n.val + 1) word
      obtain ⟨m,add,addw,mv⟩ := Straight.plusSize n 1#usize (by simpa using (by omega : n.val + 1 ≤ Std.Usize.max))
      have mv : m.val = n.val + 1 := by simpa using mv
      obtain ⟨v,k,run,is⟩ := ih out m (by rw [mv]; exact room)
      refine ⟨v,k,(turn ?_).trans run,by rw [is,mv]⟩
      simp only [write_argument_loop0.body,next,bind_ok,uncurry,WindowsWriter.byte,slash,ite_true,add,addw,lift]
    · rw [ite_eq_right slash] at room ⊢
      simp only [List.length_append,List.length_replicate,List.length_cons] at room
      have take : core.mem.take core.default.DefaultUsize n = ok (n,0#usize) := by simp [core.mem.take]; rfl
      obtain ⟨c,made,cv⟩ : ∃ c : Std.Usize, WindowsWriter.byte ⟨n⟩ b = ok (some (c,b),⟨0#usize⟩) ∧
          c.val = if b = 34#u8 then 2 * n.val + 1 else n.val := by
        by_cases quote : b = 34#u8
        · rw [ite_eq_left quote] at room ⊢
          obtain ⟨d,mul,mulw,dv⟩ := Straight.timesSize n 2#usize (by simpa using (by omega : n.val * 2 ≤ Std.Usize.max))
          have dv : d.val = n.val * 2 := by simpa using dv
          obtain ⟨e,add,addw,ev⟩ := Straight.plusSize d 1#usize (by simpa [dv] using (by omega : n.val * 2 + 1 ≤ Std.Usize.max))
          have ev : e.val = d.val + 1 := by simpa using ev
          exact ⟨e,by simp only [WindowsWriter.byte,slash,ite_false,take,bind_ok,uncurry,quote,ite_true,mul,mulw,add,addw,lift]; simp [show (34#u8 : Std.U8) ≠ 92#u8 by decide],by omega⟩
        · exact ⟨n,by simp only [WindowsWriter.byte,slash,ite_false,take,bind_ok,uncurry,quote],by rw [ite_eq_right quote]⟩
      obtain ⟨u,wrote,uv⟩ := windows_run_exact out c b (by rw [cv]; omega)
      have size := congrArg List.length uv
      simp only [List.length_append,List.length_replicate,List.length_singleton] at size
      obtain ⟨v,k,run,is⟩ := ih u 0#usize (by rw [size,cv,show (0#usize : Std.Usize).val = 0 from rfl]; omega)
      refine ⟨v,k,(turn ?_).trans run,?_⟩
      · simp only [write_argument_loop0.body,next,bind_ok,uncurry,made,wrote]
      · rw [is,uv,cv]
        simp

private theorem posix_writes (word : Octets) (it : core.slice.iter.Iter Std.U8)
    (yields : (core.iter.traits.iterator.IteratorSliceIter Std.U8).Yields it word) (out : alloc.vec.Vec Std.U8)
    (room : out.val.length + (posixBody word).length ≤ Std.Usize.max) :
    ∃ v : alloc.vec.Vec Std.U8, write_argument_loop1 it out = ok v ∧ v.val = out.val ++ posixBody word := by
  induction yields generalizing out with
  | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    exact ⟨out,leave (by simp only [write_argument_loop1.body,stop,bind_ok,uncurry]),by simp [posixBody]⟩
  | @cons i j b word next _ ih =>
    have next : core.slice.iter.IteratorSliceIter.next _ = _ := next
    have cons : posixBody (b :: word) = (if b = 92#u8 ∨ b = 34#u8 then [92#u8,b] else [b]) ++ posixBody word := List.flatMap_cons ..
    rw [cons,List.length_append] at room
    obtain ⟨u,one,uv⟩ : ∃ u : alloc.vec.Vec Std.U8, posix_byte out b = ok u ∧
        u.val = out.val ++ (if b = 92#u8 ∨ b = 34#u8 then [92#u8,b] else [b]) := by
      by_cases special : b = 92#u8 ∨ b = 34#u8
      · rw [ite_eq_left special] at room ⊢
        simp only [List.length_cons,List.length_nil] at room
        obtain ⟨t,first,tv⟩ := Straight.result (alloc.vec.Vec.push_spec out 92#u8 (by omega))
        obtain ⟨u,second,uv⟩ := Straight.result (alloc.vec.Vec.push_spec t b (by rw [tv]; simp; omega))
        refine ⟨u,?_,by rw [uv,tv]; simp⟩
        unfold posix_byte
        split
        · simp only [bind_ok,ite_true,first,second]
        · simp only [bind_ok,ite_true,first,second]
        · rename_i no yes
          exact special.elim (fun h => absurd h no) (fun h => absurd h yes)
      · rw [ite_eq_right special] at room ⊢
        simp only [List.length_singleton] at room
        obtain ⟨u,run,uv⟩ := Straight.result (alloc.vec.Vec.push_spec out b (by omega))
        refine ⟨u,?_,uv⟩
        unfold posix_byte
        split
        · exact absurd (.inl rfl) special
        · exact absurd (.inr rfl) special
        · simp [run]
    obtain ⟨v,run,vv⟩ := ih u (by rw [uv,List.length_append]; omega)
    refine ⟨v,(turn ?_).trans run,by rw [vv,uv,cons,List.append_assoc]⟩
    simp only [write_argument_loop1.body,next,bind_ok,uncurry,one]

/-- The writer appends one frame, for any argument and output that fit in memory. -/
theorem write_exact (out : alloc.vec.Vec Std.U8) (word : Slice Std.U8) (windows : Bool)
    (room : out.val.length + (frame windows word.val).length ≤ Std.Usize.max) :
    ∃ v : alloc.vec.Vec Std.U8, write_argument out word windows = ok v ∧ v.val = out.val ++ frame windows word.val := by
  simp only [frame,List.length_append,List.length_cons,List.length_nil] at room
  obtain ⟨a,start,av⟩ := Straight.result (alloc.vec.Vec.push_spec out 34#u8 (by omega))
  have al : a.val.length = out.val.length + 1 := by rw [av]; simp
  have all := core.iter.traits.iterator.Iterator.Yields.ofSlice word 0
  rw [List.drop_zero] at all
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter word = ok ⟨word,0⟩ := rfl
  cases windows with
  | true =>
    simp only [body,ite_true] at room
    have zero : (0#usize : Std.Usize).val = 0 := rfl
    have fresh : WindowsWriter.Insts.CoreDefaultDefault.default = ok ⟨0#usize⟩ := rfl
    obtain ⟨b,m,run,bv⟩ := windows_writes word.val _ all a 0#usize (by rw [al,zero]; omega)
    have size := congrArg List.length bv
    simp only [List.length_append,List.length_replicate,al] at size
    rw [zero] at size bv
    obtain ⟨d,mul,mulw,dv⟩ := Straight.timesSize m 2#usize (by simpa using (by omega : m.val * 2 ≤ Std.Usize.max))
    have dv : d.val = 2 * m.val := by simpa [Nat.mul_comm] using dv
    obtain ⟨c,close,cv⟩ := windows_run_exact b d 34#u8 (by omega)
    have cl := congrArg List.length cv
    simp only [List.length_append,List.length_replicate,List.length_singleton] at cl
    obtain ⟨v,ends,vv⟩ := Straight.result (alloc.vec.Vec.push_spec c 10#u8 (by omega))
    refine ⟨v,?_,?_⟩
    · simp only [write_argument,start,bind_ok,ite_true,fresh,iter,run,uncurry,WindowsWriter.close,mul,mulw,lift,close,ends]
    · rw [vv,cv,dv,bv,av]; simp [frame,body]
  | false =>
    simp only [body,Bool.false_eq_true,ite_false] at room
    obtain ⟨b,run,bv⟩ := posix_writes word.val _ all a (by omega)
    have bl := congrArg List.length bv
    simp only [List.length_append,al] at bl
    obtain ⟨c,close,cv⟩ := Straight.result (alloc.vec.Vec.push_spec b 34#u8 (by omega))
    have cl := congrArg List.length cv
    simp only [List.length_append,List.length_singleton] at cl
    obtain ⟨v,ends,vv⟩ := Straight.result (alloc.vec.Vec.push_spec c 10#u8 (by omega))
    refine ⟨v,?_,?_⟩
    · simp only [write_argument,start,bind_ok,Bool.false_eq_true,ite_false,iter,run,close,ends]
    · rw [vv,cv,bv,av]; simp [frame,body]

/-- A word by the grammar of either reader, from outside quotes. -/
def wordText (windows gnu : Bool) (bytes : Octets) : Octets × Nat :=
  if windows then windowsText false 0 bytes else posixText gnu .Unquoted bytes

theorem frame_text (windows gnu : Bool) (word rest : Octets) :
    wordText windows gnu (frame windows word ++ rest) = (word,(frame windows word).length - 1) := by
  cases windows with
  | true =>
    have h := windowsText_quoted word rest 0
    simp only [List.replicate_zero,List.nil_append] at h
    simp only [wordText,frame,body,ite_true,List.cons_append,List.append_assoc,List.nil_append]
    rw [windowsText.eq_def]
    simp [show (34#u8 : Std.U8) ≠ 92#u8 by decide,h]
    omega
  | false =>
    have h := posixText_quoted gnu word rest
    simp only [wordText,frame,body,Bool.false_eq_true,ite_false,List.cons_append,List.append_assoc,List.nil_append]
    rw [posixText.eq_def]
    simp [parseStep,byteKind,h]
    omega

/-- Read a word with the decoder of the chosen dialect. -/
def read_word (windows gnu : Bool) (bytes : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :=
  if windows then quoting.windows_word bytes out else quoting.posix_word gnu bytes out

theorem read_word_exact (windows gnu : Bool) (bytes : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (small : bytes.val.length < Std.Usize.max) (room : out.val.length + bytes.val.length ≤ Std.Usize.max) :
    ∃ stop v, read_word windows gnu bytes out = ok (stop,v) ∧ v.val = out.val ++ (wordText windows gnu bytes.val).1 ∧
      stop.val = (wordText windows gnu bytes.val).2 := by
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  cases windows with
  | true =>
    obtain ⟨stop,v,run,vv,sv⟩ := windows_loop bytes 0#usize out false small (by rw [zero]; omega) (by rw [zero]; omega)
    exact ⟨stop,v,run,by simpa [zero,wordText] using vv,by simpa [zero,wordText] using sv⟩
  | false =>
    obtain ⟨stop,v,run,vv,sv⟩ := posix_loop gnu bytes 0#usize out .Unquoted (by rw [zero]; omega) (by rw [zero]; omega)
    exact ⟨stop,v,run,by simpa [zero,wordText] using vv,by simpa [zero,wordText] using sv⟩

theorem posixText_within (gnu : Bool) (q : Quote) (bytes : Octets) : (posixText gnu q bytes).2 ≤ bytes.length := by
  induction n : bytes.length using Nat.strongRecOn generalizing q bytes with
  | _ n ih =>
    rw [posixText.eq_def]
    cases bytes with
    | nil => simp
    | cons b rest =>
      have wide := parseStep_width gnu q b rest.head?
      have short : rest.head?.toList.length ≤ rest.length := by cases rest <;> simp
      simp only [List.length_cons] at n ⊢
      split
      · simp
      · have more := ih _ (by rw [List.length_drop]; omega) (parseStep gnu q b rest.head?).2 (rest.drop ((parseStep gnu q b rest.head?).1.consumed.val - 1)) rfl
        rw [List.length_drop] at more
        simp only []
        omega

theorem windowsText_within (quoted : Bool) (n : Nat) (bytes : Octets) : (windowsText quoted n bytes).2 ≤ n + bytes.length := by
  induction m : bytes.length using Nat.strongRecOn generalizing quoted n bytes with
  | _ m ih =>
    rw [windowsText.eq_def]
    cases bytes with
    | nil => simp
    | cons b rest =>
      simp only [List.length_cons] at m ⊢
      have next (q : Bool) (k : Nat) := ih rest.length (by omega) q k rest rfl
      have skip := ih rest.tail.length (by rw [List.length_tail]; omega) true 0 rest.tail rfl
      rw [List.length_tail] at skip
      have a := next quoted (n + 1)
      have b := next quoted 0
      have c := next (!quoted) 0
      split
      · omega
      split
      · split
        · simp only []; omega
        split
        · rename_i pair
          have : rest ≠ [] := by rintro rfl; simp at pair
          have := List.length_pos_of_ne_nil this
          simp only []; omega
        · simp only []; omega
      split
      · simp only []; omega
      · simp only []; omega

theorem wordText_within (windows gnu : Bool) (bytes : Octets) : (wordText windows gnu bytes).2 ≤ bytes.length := by
  cases windows with
  | true => simpa [wordText] using windowsText_within false 0 bytes
  | false => simpa [wordText] using posixText_within gnu .Unquoted bytes

/-- Every argument reads back from what the writer made of it, whatever words follow, and the reader stops at
the line feed that ends its frame. -/
theorem written_word_reads_back (windows gnu : Bool) (word : Slice Std.U8) (rest : Octets) (bytes : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (written : alloc.vec.Vec Std.U8) (wrote : write_argument (alloc.vec.Vec.new Std.U8) word windows = ok written)
    (fits : (frame windows word.val).length ≤ Std.Usize.max)
    (input : bytes.val = written.val ++ rest) (small : bytes.val.length < Std.Usize.max)
    (room : out.val.length + bytes.val.length ≤ Std.Usize.max) :
    ∃ stop v, read_word windows gnu bytes out = ok (stop,v) ∧ v.val = out.val ++ word.val ∧ bytes.val.drop stop.val = 10#u8 :: rest := by
  obtain ⟨w,run,wv⟩ := write_exact (alloc.vec.Vec.new Std.U8) word windows (by simpa using fits)
  have same : w = written := by rw [run] at wrote; simpa using wrote
  subst same
  have made : bytes.val = frame windows word.val ++ rest := by rw [input,wv]; simp
  obtain ⟨stop,v,go,vv,sv⟩ := read_word_exact windows gnu bytes out small room
  rw [made,frame_text] at vv sv
  refine ⟨stop,v,go,vv,?_⟩
  rw [made,sv]
  have shape : frame windows word.val = (34#u8 :: body windows word.val ++ [34#u8]) ++ [10#u8] := by simp [frame]
  rw [shape,List.length_append,List.length_singleton,Nat.add_sub_cancel,List.append_assoc,List.drop_left]
  rfl

/-- `a "b` as Bald writes it, before another line. -/
theorem written_example : ∃ (word bytes : Slice Std.U8) (written : alloc.vec.Vec Std.U8), word.val = [97#u8,32#u8,34#u8,98#u8] ∧
    write_argument (alloc.vec.Vec.new Std.U8) word false = ok written ∧ bytes.val = written.val ++ [120#u8] ∧
    ∃ stop v, read_word false true bytes (alloc.vec.Vec.new Std.U8) = ok (stop,v) ∧ v.val = word.val ∧ bytes.val.drop stop.val = [10#u8,120#u8] := by
  let word : Slice Std.U8 := .from [97#u8,32#u8,34#u8,98#u8] (by simp; scalar_tac)
  have is : word.val = [97#u8,32#u8,34#u8,98#u8] := by simp [word]
  have big : 100 ≤ Std.Usize.max := by scalar_tac
  have none_ : (alloc.vec.Vec.new Std.U8).val.length = 0 := rfl
  have few : (frame false word.val).length ≤ 20 := by rw [is]; decide +kernel
  obtain ⟨written,wrote,text⟩ := write_exact (alloc.vec.Vec.new Std.U8) word false (by rw [none_]; omega)
  have text : written.val = frame false word.val := by simpa using text
  let bytes : Slice Std.U8 := .from (written.val ++ [120#u8]) (by rw [text,List.length_append,List.length_singleton]; omega)
  have all : bytes.val = written.val ++ [120#u8] := by simp [bytes]
  have long : bytes.val.length ≤ 21 := by rw [all,text,List.length_append,List.length_singleton]; omega
  refine ⟨word,bytes,written,is,wrote,all,?_⟩
  simpa using written_word_reads_back false true word [120#u8] bytes (alloc.vec.Vec.new Std.U8) written wrote (by omega) all (by omega) (by rw [none_]; omega)

end CliResponse.Extracted

open CliResponse.Extracted
#print axioms write_exact
#print axioms written_word_reads_back
#print axioms written_example
