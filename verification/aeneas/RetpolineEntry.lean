import StubBytes
import X86Retpoline

/-! A retpoline PLT entry holds fixed opcodes, and each displacement, added
to the address after its field, gives the intended target. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline
namespace RetpolineEntry

set_option linter.unusedSimpArgs false

def word (x : Std.U32) : List Std.U8 := (core.num.U32.to_le_bytes x).val

theorem word_length (x : Std.U32) : (word x).length = 4 := by simp [word]

theorem word_value (x : Std.U32) : Stub.unsigned (word x) = x.val := by
  rw [← Stub.little,word,core.num.U32.to_le_bytes,Array.from_val,List.map_map]
  have same : (x.bv.toLEBytes.map (Std.U8.bv ∘ UScalar.mk)) = x.bv.toLEBytes := List.map_id _
  rw [same,BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

/-- The low half of a 64-bit difference. -/
def rel (target next : Std.U64) : List Std.U8 :=
  word (UScalar.cast .U32 (core.num.U64.wrapping_sub target next))

/-- A field that fits holds the exact distance. -/
theorem rel_value (target next : Std.U64)
    (low : -2147483648 ≤ (target.val : Int) - next.val) (high : (target.val : Int) - next.val < 2147483648) :
    Stub.signed (rel target next) = (target.val : Int) - next.val := by
  have a : target.val < 2 ^ 64 := target.hBounds
  have b : next.val < 2 ^ 64 := next.hBounds
  have value : (UScalar.cast .U32 (core.num.U64.wrapping_sub target next)).val =
      ((target.val + (2 ^ 64 - next.val)) % 2 ^ 64) % 2 ^ 32 := by
    rw [UScalar.cast_val_eq]
    have := core.num.U64.wrapping_sub_val_eq target next
    rw [this]
    simp [UScalar.size_def]
  rw [Stub.signed,rel,word_value,value]
  split_ifs <;> omega

/-- Writing `bs` at `k` keeps the bytes on both sides. -/
theorem splice (l bs : List Std.U8) (k : Nat) (room : k + bs.length ≤ l.length) :
    l.setSlice! k bs = l.take k ++ bs ++ l.drop (k + bs.length) := by
  have fits : min bs.length (l.length - k) = bs.length := Nat.min_eq_left (by omega)
  simp only [List.setSlice!,fits,List.take_length]

theorem field (out : Slice Std.U8) (k : Std.Usize) (x : Std.U64) (room : k.val + 4 ≤ out.val.length) :
    ∃ r, put32 out k x = ok r ∧
      r.val = out.val.take k.val ++ word (UScalar.cast .U32 x) ++ out.val.drop (k.val + 4) := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨n,add,wadd,is⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  have is' : n.val = k.val + 4 := is
  have cond : k ≤ n ∧ n ≤ out.length := ⟨by change k.val ≤ n.val; omega,by change n.val ≤ out.val.length; omega⟩
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨k,n⟩ out cond.1 cond.2)
  let w := Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 x))
  have body : w.val = word (UScalar.cast .U32 x) := by simp [w,word,Array.to_slice]
  have wide : w.val.length = 4 := by rw [body,word_length]
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a w (by
    change a.val.length = w.val.length
    have : a.val.length = n.val - k.val := len
    omega))
  subst same
  refine ⟨back w,?_,?_⟩
  · simp only [put32,lift,bind_ok,add,wadd,Slice.index_mut_SliceIndexRangeUsizeSliceInst,cut,uncurry]
    exact Straight.pass copy _
  · have put' : (back w).val = out.val.setSlice! k.val w.val := by rw [put,Slice.setSlice!_val]
    rw [put',splice _ _ _ (by omega),wide,body]

/-- The opcode bytes before the first displacement. -/
def load : Slice Std.U8 := Array.to_slice (Array.make 3#usize [76#u8,139#u8,29#u8])

theorem start (out : Slice Std.U8) (size : Std.Usize) (three : 3 ≤ size.val) (room : size.val ≤ out.val.length) :
    ∃ s back s1 s2 back1, core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out {«end» := size} = ok (s,back) ∧
      core.slice.Slice.fill core.clone.CloneU8 s 204#u8 = ok s1 ∧
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) (back s1) {«end» := 3#usize} = ok (s2,back1) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 load = ok load ∧
      (back1 load).val = [76#u8,139#u8,29#u8] ++ List.replicate (size.val - 3) 204#u8 ++ out.val.drop size.val := by
  obtain ⟨⟨s,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨size⟩ out room)
  obtain ⟨s1,fill,_,all⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 204#u8 (by simp))
  have all' : s1.val = List.replicate size.val 204#u8 := by rw [all,len]
  have first : (back s1).val = List.replicate size.val 204#u8 ++ out.val.drop size.val := by
    rw [put,splice _ _ _ (by rw [all']; simpa using room),all']
    simp
  obtain ⟨⟨s2,back1⟩,cut1,_,len1,put1⟩ := Straight.result
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨3#usize⟩ (back s1)
      (by change 3 ≤ (back s1).val.length; rw [first]; simp; omega))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 load
    (by rw [len1]; rfl))
  subst same
  refine ⟨s,back,s1,s2,back1,cut,fill,cut1,copy,?_⟩
  rw [put1,first,splice _ _ _ (by simp [load]; omega)]
  have three' : load.val = [76#u8,139#u8,29#u8] := rfl
  have more : 3 - size.val = 0 := by omega
  simp [three',List.drop_append,more]

/-- A displacement at `next` can reach `target`. -/
def Fits (target : Std.U64) (next : Nat) : Prop :=
  -2147483648 ≤ (target.val : Int) - next ∧ (target.val : Int) - next < 2147483648

theorem four (x : Std.U32) : ∃ a b c d, word x = [a,b,c,d] := by
  match h : word x, word_length x with
  | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩

/-- Under `BIND_NOW` the entry loads its slot and jumps to the start of
the PLT, and traps follow. -/
theorem bound (out : Slice Std.U8) (plt entry slot index : Std.U64) (room : 16 ≤ out.val.length)
    (space : entry.val + 32 ≤ Std.U64.max)
    (near : Fits slot (entry.val + 7)) (first : Fits plt (entry.val + 12)) :
    write_x86_64_entry out (Array.make 3#usize [plt,entry,slot]) index true ⦃ r =>
      ∃ a b, r.val = [76#u8,139#u8,29#u8] ++ a ++ [233#u8] ++ b ++ List.replicate 4 204#u8 ++ out.val.drop 16 ∧
        a.length = 4 ∧ b.length = 4 ∧
        entry.val + 7 + Stub.signed a = slot.val ∧ entry.val + 12 + Stub.signed b = plt.val ⦄ := by
  obtain ⟨s,back,s1,s2,back1,cut,fill,cut1,copy,bytes⟩ := start out 16#usize (by simp) room
  obtain ⟨n7,add7,wadd7,is7⟩ := Straight.plus64 entry 7#u64 (by change entry.val + 7 ≤ _; omega)
  obtain ⟨n12,add12,wadd12,is12⟩ := Straight.plus64 entry 12#u64 (by change entry.val + 12 ≤ _; omega)
  have is7' : n7.val = entry.val + 7 := is7
  have is12' : n12.val = entry.val + 12 := is12
  obtain ⟨r1,run1,out1⟩ := field (back1 load) 3#usize (core.num.U64.wrapping_sub slot n7)
    (by rw [bytes]; simp)
  obtain ⟨a0,a1,a2,a3,word1⟩ := four (UScalar.cast .U32 (core.num.U64.wrapping_sub slot n7))
  have out1' : r1.val = [76#u8,139#u8,29#u8,a0,a1,a2,a3] ++ List.replicate 9 204#u8 ++ out.val.drop 16 := by
    rw [out1,bytes,word1]; rfl
  obtain ⟨r2,run2,out2⟩ := Straight.result (Slice.update_spec r1 7#usize 233#u8
    (by change 7 < r1.val.length; rw [out1']; simp))
  have out2' : r2.val = [76#u8,139#u8,29#u8,a0,a1,a2,a3,233#u8] ++ List.replicate 8 204#u8 ++ out.val.drop 16 := by
    rw [out2,Slice.set_val_eq,out1']; rfl
  obtain ⟨r3,run3,out3⟩ := field r2 8#usize (core.num.U64.wrapping_sub plt n12) (by rw [out2']; simp)
  obtain ⟨b0,b1,b2,b3,word2⟩ := four (UScalar.cast .U32 (core.num.U64.wrapping_sub plt n12))
  have total : write_x86_64_entry out (Array.make 3#usize [plt,entry,slot]) index true = ok r3 := by
    unfold write_x86_64_entry
    simp only [show Array.index_usize (Array.make 3#usize [plt,entry,slot]) 0#usize = ok plt from rfl,
      show Array.index_usize (Array.make 3#usize [plt,entry,slot]) 1#usize = ok entry from rfl,
      show Array.index_usize (Array.make 3#usize [plt,entry,slot]) 2#usize = ok slot from rfl,
      lift,bind_ok,ite_true,cut,fill,cut1,uncurry,show Array.to_slice (Array.make 3#usize [76#u8,139#u8,29#u8]) = load from rfl,
      copy,add7,wadd7,add12,wadd12,run1,run2]
    exact run3
  rw [total,WP.spec_ok]
  have near' := rel_value slot n7 (by have := near.1; omega) (by have := near.2; omega)
  have first' := rel_value plt n12 (by have := first.1; omega) (by have := first.2; omega)
  refine ⟨rel slot n7,rel plt n12,?_,word_length _,word_length _,by omega,by omega⟩
  rw [out3,out2',rel,rel,word1,word2]
  rfl

theorem mark (l : List Std.U8) (k : Nat) (b : Std.U8) (h : k < l.length) :
    (l.set k b).take (k + 1) = l.take k ++ [b] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h),List.take_set_of_le (Nat.le_refl _)]
  simp

/-- One turn of the loop writes an opcode and its displacement. -/
theorem turn (out : Slice Std.U8) (entry : Std.U64) (k : Std.Usize) (op : Std.U8) (target : Std.U64)
    (rest : List (Std.Usize × Std.U8 × Std.U64)) (room : k.val + 5 ≤ out.val.length)
    (space : entry.val + k.val + 5 ≤ Std.U64.max) :
    ∃ (r : Slice Std.U8) (next : Std.U64), next.val = entry.val + k.val + 5 ∧
      r.val = out.val.take k.val ++ op :: rel target next ++ out.val.drop (k.val + 5) ∧
      write_x86_64_entry_loop ⟨(k,op,target) :: rest⟩ out entry = write_x86_64_entry_loop ⟨rest⟩ r entry := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨n,add,wadd,is⟩ := Straight.plusSize k 1#usize (by change k.val + 1 ≤ _; omega)
  have is' : n.val = k.val + 1 := is
  have wide : (UScalar.cast .U64 k).val = k.val := by simp
  obtain ⟨p,addp,waddp,isp⟩ := Straight.plus64 entry (UScalar.cast .U64 k) (by omega)
  obtain ⟨q,addq,waddq,isq⟩ := Straight.plus64 p 5#u64 (by change p.val + 5 ≤ _; omega)
  have isq' : q.val = p.val + 5 := isq
  obtain ⟨s,run1,out1⟩ := Straight.result (Slice.update_spec out k op (by change k.val < out.val.length; omega))
  have out1' : s.val = out.val.set k.val op := by rw [out1,Slice.set_val_eq]
  obtain ⟨r,run2,out2⟩ := field s n (core.num.U64.wrapping_sub target q) (by rw [out1']; simp; omega)
  refine ⟨r,q,by omega,?_,?_⟩
  · rw [out2,out1',is',mark _ _ _ (by omega),List.drop_set_of_lt (by omega),rel]
    simp
  · have once : write_x86_64_entry_loop.body entry ⟨(k,op,target) :: rest⟩ out = ok (.cont (⟨rest⟩,r)) := by
      simp only [write_x86_64_entry_loop.body,core.array.iter.IntoIter.next,lift,bind_ok,uncurry,run1,add,wadd,
        addp,waddp,addq,waddq,run2]
    unfold write_x86_64_entry_loop
    rw [loop.eq_def]
    exact Straight.pass once _

theorem stop (out : Slice Std.U8) (entry : Std.U64) : write_x86_64_entry_loop ⟨[]⟩ out entry = ok out := by
  unfold write_x86_64_entry_loop
  rw [loop.eq_def]
  simp only [write_x86_64_entry_loop.body,core.array.iter.IntoIter.next,bind_ok,uncurry]

/-- The calls, jumps and push that follow the slot load. -/
theorem path (r1 : Slice Std.U8) (a rest : List Std.U8) (plt entry index p32 p18 : Std.U64)
    (out1' : r1.val = a ++ List.replicate 25 204#u8 ++ rest) (seven : a.length = 7)
    (space : entry.val + 32 ≤ Std.U64.max) (is32' : p32.val = plt.val + 32) (is18' : p18.val = plt.val + 18)
    (call : -2147483648 ≤ (plt.val + 32 : Int) - (entry.val + 12) ∧ (plt.val + 32 : Int) - (entry.val + 12) < 2147483648)
    (jump : -2147483648 ≤ (plt.val + 18 : Int) - (entry.val + 17) ∧ (plt.val + 18 : Int) - (entry.val + 17) < 2147483648)
    (last : Fits plt (entry.val + 27)) :
    ∃ r6 b c d e, (write_x86_64_entry_loop
        ⟨[(7#usize,232#u8,p32),(12#usize,233#u8,p18),(22#usize,233#u8,plt)]⟩ r1 entry >>= fun o =>
          o.update 17#usize 104#u8 >>= fun o => put32 o 18#usize index) = ok r6 ∧
      r6.val = a ++ [232#u8] ++ b ++ [233#u8] ++ c ++ [104#u8] ++ d ++
          [233#u8] ++ e ++ List.replicate 5 204#u8 ++ rest ∧
        b.length = 4 ∧ c.length = 4 ∧ d.length = 4 ∧ e.length = 4 ∧
        entry.val + 12 + Stub.signed b = plt.val + 32 ∧
        entry.val + 17 + Stub.signed c = plt.val + 18 ∧ Stub.unsigned d = index.val % 2 ^ 32 ∧
        entry.val + 27 + Stub.signed e = plt.val := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,rfl⟩ : ∃ a0 a1 a2 a3 a4 a5 a6, a = [a0,a1,a2,a3,a4,a5,a6] := by
    match a, seven with
    | [a0,a1,a2,a3,a4,a5,a6], _ => exact ⟨a0,a1,a2,a3,a4,a5,a6,rfl⟩
  obtain ⟨r2,n12,is12,out2,run2⟩ := turn r1 entry 7#usize 232#u8 p32 [(12#usize,233#u8,p18),(22#usize,233#u8,plt)]
    (by rw [out1']; simp) (by change entry.val + 7 + 5 ≤ _; omega)
  have is12' : n12.val = entry.val + 12 := is12
  obtain ⟨b0,b1,b2,b3,word2⟩ := four (UScalar.cast .U32 (core.num.U64.wrapping_sub p32 n12))
  have out2' : r2.val = [a0,a1,a2,a3,a4,a5,a6,232#u8,b0,b1,b2,b3] ++ List.replicate 20 204#u8 ++
      rest := by
    rw [out2,out1',rel,word2]; rfl
  obtain ⟨r3,n17,is17,out3,run3⟩ := turn r2 entry 12#usize 233#u8 p18 [(22#usize,233#u8,plt)]
    (by rw [out2']; simp) (by change entry.val + 12 + 5 ≤ _; omega)
  have is17' : n17.val = entry.val + 17 := is17
  obtain ⟨c0,c1,c2,c3,word3⟩ := four (UScalar.cast .U32 (core.num.U64.wrapping_sub p18 n17))
  have out3' : r3.val = [a0,a1,a2,a3,a4,a5,a6,232#u8,b0,b1,b2,b3,233#u8,c0,c1,c2,c3] ++
      List.replicate 15 204#u8 ++ rest := by
    rw [out3,out2',rel,word3]; rfl
  obtain ⟨r4,n27,is27,out4,run4⟩ := turn r3 entry 22#usize 233#u8 plt []
    (by rw [out3']; simp) (by change entry.val + 22 + 5 ≤ _; omega)
  have is27' : n27.val = entry.val + 27 := is27
  obtain ⟨e0,e1,e2,e3,word5⟩ := four (UScalar.cast .U32 (core.num.U64.wrapping_sub plt n27))
  have out4' : r4.val = [a0,a1,a2,a3,a4,a5,a6,232#u8,b0,b1,b2,b3,233#u8,c0,c1,c2,c3] ++
      List.replicate 5 204#u8 ++ [233#u8,e0,e1,e2,e3] ++ List.replicate 5 204#u8 ++ rest := by
    rw [out4,out3',rel,word5]; rfl
  obtain ⟨r5,run5,out5⟩ := Straight.result (Slice.update_spec r4 17#usize 104#u8
    (by change 17 < r4.val.length; rw [out4']; simp))
  obtain ⟨r6,run6,out6⟩ := field r5 18#usize index (by rw [out5,Slice.set_val_eq,out4']; simp)
  obtain ⟨d0,d1,d2,d3,word4⟩ := four (UScalar.cast .U32 index)
  have loops : write_x86_64_entry_loop
      ⟨[(7#usize,232#u8,p32),(12#usize,233#u8,p18),(22#usize,233#u8,plt)]⟩ r1 entry = ok r4 := by
    rw [run2,run3,run4,stop]
  have call' := rel_value p32 n12 (by omega) (by omega)
  have jump' := rel_value p18 n17 (by omega) (by omega)
  have last' := rel_value plt n27 (by have := last.1; omega) (by have := last.2; omega)
  refine ⟨r6,rel p32 n12,rel p18 n17,word (UScalar.cast .U32 index),rel plt n27,
    (Straight.pass loops _).trans ((Straight.pass run5 _).trans run6),?_,word_length _,
    word_length _,word_length _,word_length _,by omega,by omega,?_,by omega⟩
  · rw [out6,out5,Slice.set_val_eq,out4',rel,rel,rel,word2,word3,word4,word5]
    rfl
  · rw [word_value,UScalar.cast_val_eq]; rfl

/-- Without it, the call at 7 enters the shared thunk, which returns to
the loaded target, and the jump at 12 is the loop that speculation reaches.
The lazy path at 17 pushes the index and jumps to the start of the PLT. -/
theorem lazy (out : Slice Std.U8) (plt entry slot index : Std.U64) (room : 32 ≤ out.val.length)
    (space : entry.val + 32 ≤ Std.U64.max) (above : plt.val + 32 ≤ Std.U64.max)
    (near : Fits slot (entry.val + 7))
    (call : -2147483648 ≤ (plt.val + 32 : Int) - (entry.val + 12) ∧ (plt.val + 32 : Int) - (entry.val + 12) < 2147483648)
    (jump : -2147483648 ≤ (plt.val + 18 : Int) - (entry.val + 17) ∧ (plt.val + 18 : Int) - (entry.val + 17) < 2147483648)
    (last : Fits plt (entry.val + 27)) :
    write_x86_64_entry out (Array.make 3#usize [plt,entry,slot]) index false ⦃ r =>
      ∃ a b c d e, r.val = [76#u8,139#u8,29#u8] ++ a ++ [232#u8] ++ b ++ [233#u8] ++ c ++ [104#u8] ++ d ++
          [233#u8] ++ e ++ List.replicate 5 204#u8 ++ out.val.drop 32 ∧
        a.length = 4 ∧ b.length = 4 ∧ c.length = 4 ∧ d.length = 4 ∧ e.length = 4 ∧
        entry.val + 7 + Stub.signed a = slot.val ∧ entry.val + 12 + Stub.signed b = plt.val + 32 ∧
        entry.val + 17 + Stub.signed c = plt.val + 18 ∧ Stub.unsigned d = index.val % 2 ^ 32 ∧
        entry.val + 27 + Stub.signed e = plt.val ⦄ := by
  obtain ⟨s,back,s1,s2,back1,cut,fill,cut1,copy,bytes⟩ := start out 32#usize (by simp) room
  obtain ⟨n7,add7,wadd7,is7⟩ := Straight.plus64 entry 7#u64 (by change entry.val + 7 ≤ _; omega)
  obtain ⟨p32,add32,wadd32,is32⟩ := Straight.plus64 plt 32#u64 above
  obtain ⟨p18,add18,wadd18,is18⟩ := Straight.plus64 plt 18#u64 (by change plt.val + 18 ≤ _; omega)
  have is7' : n7.val = entry.val + 7 := is7
  have is32' : p32.val = plt.val + 32 := is32
  have is18' : p18.val = plt.val + 18 := is18
  obtain ⟨r1,run1,out1⟩ := field (back1 load) 3#usize (core.num.U64.wrapping_sub slot n7)
    (by rw [bytes]; simp)
  obtain ⟨a0,a1,a2,a3,word1⟩ := four (UScalar.cast .U32 (core.num.U64.wrapping_sub slot n7))
  have out1' : r1.val = [76#u8,139#u8,29#u8,a0,a1,a2,a3] ++ List.replicate 25 204#u8 ++ out.val.drop 32 := by
    rw [out1,bytes,word1]; rfl
  obtain ⟨r6,b,c,d,e,follow,shape,lb,lc,ld,le,db,dc,dd,de⟩ :=
    path r1 _ (out.val.drop 32) plt entry index p32 p18 out1' rfl space is32' is18' call jump last
  have items : core.array.iter.IntoIter.into_iter
      (Array.make 3#usize [(7#usize,232#u8,p32),(12#usize,233#u8,p18),(22#usize,233#u8,plt)]) =
      ok ⟨[(7#usize,232#u8,p32),(12#usize,233#u8,p18),(22#usize,233#u8,plt)]⟩ := by
    simp [core.array.iter.IntoIter.into_iter,Array.make]
  have total : write_x86_64_entry out (Array.make 3#usize [plt,entry,slot]) index false = ok r6 := by
    unfold write_x86_64_entry
    simp only [show Array.index_usize (Array.make 3#usize [plt,entry,slot]) 0#usize = ok plt from rfl,
      show Array.index_usize (Array.make 3#usize [plt,entry,slot]) 1#usize = ok entry from rfl,
      show Array.index_usize (Array.make 3#usize [plt,entry,slot]) 2#usize = ok slot from rfl,
      lift,bind_ok,Bool.false_eq_true,ite_false,cut,fill,cut1,uncurry,
      show Array.to_slice (Array.make 3#usize [76#u8,139#u8,29#u8]) = load from rfl,
      copy,add7,wadd7,add32,wadd32,add18,wadd18,run1]
    exact (Straight.pass items _).trans follow
  rw [total,WP.spec_ok]
  have near' := rel_value slot n7 (by have := near.1; omega) (by have := near.2; omega)
  refine ⟨rel slot n7,b,c,d,e,?_,word_length _,lb,lc,ld,le,by omega,db,dc,dd,de⟩
  rw [shape,rel,word1]
  rfl

/-- An unbound slot starts out at the entry's lazy path; under `BIND_NOW`
the loader fills it. -/
theorem unbound (entry : Std.U64) (space : entry.val + 32 ≤ Std.U64.max) :
    x86_64_lazy_slot entry true = ok 0#u64 ∧
    ∃ z, x86_64_lazy_slot entry false = ok z ∧ z.val = entry.val + 17 := by
  obtain ⟨z,add,wadd,is⟩ := Straight.plus64 entry 17#u64 (by change entry.val + 17 ≤ _; omega)
  refine ⟨rfl,z,?_,is⟩
  simp only [x86_64_lazy_slot,Bool.false_eq_true,ite_false,add,wadd]

#print axioms bound
#print axioms lazy
#print axioms unbound
end RetpolineEntry
