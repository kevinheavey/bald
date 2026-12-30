import MachoOpcodeRebase
import MachoLinkImageOpcode

/-! The reference's reading of the opcodes that Bald writes for the pointers to slide. -/
open Aeneas Aeneas.Std Result bald_macho_dyld bald_macho_dyld.bald_macho_opcodes SharedTypes.bald_macho_opcodes LinkBytes MachoOpcodeWrite MachoOpcodeRebase
open CoreLink (At single putUnsigned putSigned)
open MachoLink (View)
open MachoLink.Image (Cursor rebaseFrom byte uleb seek finished)
namespace MachoOpcodeReads
set_option linter.unusedSimpArgs false

theorem go {ε α β} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem fine {ε α} (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem get_reads {b s : ByteArray} {p : Nat} (h : At b p s) (i : Nat) (less : i < s.size) :
    p + i < b.size ∧ b.get! (p+i) = s[i] := by
  have get := h.get i less
  have ⟨fit,is⟩ := getElem?_eq_some_iff.mp get
  exact ⟨fit,by rw [← is]; simp [ByteArray.get!,fit]; rfl⟩

theorem byte_reads {b : ByteArray} {p stop : Nat} {n : Nat} (h : At b p (single (.ofNat n))) (small : n < 256) (room : p < stop) :
    byte b stop p = .ok n := by
  have ⟨fit,is⟩ := get_reads h 0 (by simp)
  simp only [Nat.add_zero] at fit is
  have : (single (.ofNat n))[0]'(by simp) = .ofNat n := by simp [single,List.getElem_toByteArray]
  rw [byte,ite_eq_left ⟨room,fit⟩,is,this]
  simp [Nat.mod_eq_of_lt small]

theorem uleb_reads {b : ByteArray} {p stop n : Nat} (h : At b p (putUnsigned n)) (small : n < 2 ^ 64)
    (room : p + (putUnsigned n).size ≤ stop) : uleb b stop p = .ok (n,p+(putUnsigned n).size) := by
  have := CoreLink.reads_unsigned 64 n small b p h
  simp [uleb,CoreLink.Get.within,this,CoreLink.require,room]

/-- Reading `s` finds `l` and moves the cursor to `c'`. -/
def Finds (v : View) (s : ByteArray) (c : Cursor) (l : List Nat) (c' : Cursor) : Prop :=
  ∀ b p stop, At b p s → p + s.size ≤ stop → ∃ k ≤ s.size, ∀ fuel,
    rebaseFrom b v stop (fuel+k) p c = (rebaseFrom b v stop fuel (p+s.size) c').map (l ++ ·)

theorem Finds.trans {v s t c d e l m} (h : Finds v s c l d) (k : Finds v t d m e) : Finds v (s ++ t) c (l ++ m) e := by
  intro b p stop at_ room
  rw [ByteArray.size_append] at room ⊢
  obtain ⟨i,i1,i2⟩ := h b p stop at_.left (by omega)
  obtain ⟨j,j1,j2⟩ := k b _ stop at_.right (by omega)
  refine ⟨j+i,by omega,fun fuel => ?_⟩
  rw [← Nat.add_assoc,i2,j2,Nat.add_assoc]
  cases rebaseFrom b v stop fuel (p+(s.size+t.size)) e <;> simp [Except.map]

/-- The segment holds a pointer at this offset. -/
def Fits (v : View) (segment offset : Nat) : Prop := ∃ s, v.segments[segment]? = some s ∧ offset + 8 ≤ s.region.size

def address (v : View) (segment offset : Nat) : Nat :=
  ((v.segments[segment]?).map (·.region.address)).getD 0 + offset

theorem place_finds {v : View} {segment offset : Nat} {s} (c : Cursor) (few : segment ≤ 15) (small : offset < 2 ^ 64)
    (is : v.segments[segment]? = some s) : Finds v (place 2 segment offset) c [] ⟨some s,offset⟩ := by
  intro b p stop at_ room
  rw [place,ByteArray.size_append,op_size] at room
  rw [place] at at_
  have num := at_.right
  rw [op_size] at num
  have operand := uleb_reads (stop := stop) num small (by omega)
  refine ⟨1,by simp [place],fun fuel => ?_⟩
  have pos : ¬ p ≥ stop := by omega
  have high : (16*2+segment)/16 = 2 := by omega
  have low : (16*2+segment)%16 = segment := by omega
  rw [rebaseFrom]
  simp only [pos,ite_false,byte_reads at_.left (by omega) (by omega : p < stop),go]
  rw [high]
  simp only [low,operand,go,fine,seek,is,place,ByteArray.size_append,op_size,← Nat.add_assoc]
  cases rebaseFrom b v stop fuel (p+1+(putUnsigned offset).size) ⟨some s,offset⟩ <;> rfl

/-- The addresses of `n` pointers one after another. -/
def slots (a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => a :: slots (a+8) n

theorem slots_last (a : Nat) : ∀ n, slots a (n+1) = slots a n ++ [a+8*n]
  | 0 => rfl
  | n+1 => by
    rw [slots,slots_last (a+8) n,slots,List.cons_append]
    congr 3; omega

private theorem slots_read (s) : ∀ (n offset : Nat) (out : List Nat), offset + 8*n ≤ s.region.size → offset + 8*n ≤ 2 ^ 64 →
    ∃ c, Cursor.run.go 0 n ⟨some s,offset⟩ out = .ok (out.reverse ++ slots (s.region.address+offset) n,c)
  | 0, offset, out, _, _ => ⟨⟨some s,offset⟩,by simp [Cursor.run.go,slots]⟩
  | n+1, offset, out, fit, small => by
    have here : (Cursor.mk (some s) offset).address = .ok (s.region.address+offset) := by
      simp only [Cursor.address,CoreLink.require,show offset+8 ≤ s.region.size by omega,ite_true]; rfl
    rw [Cursor.run.go,here,go]
    cases n with
    | zero => exact ⟨_,by simp [Cursor.run.go,slots]; rfl⟩
    | succ n =>
      have next : (Cursor.mk (some s) offset).move (8+0) = ⟨some s,offset+8⟩ := by
        simp only [Cursor.move,Cursor.mk.injEq,true_and]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨c,h⟩ := slots_read s (n+1) (offset+8) ((s.region.address+offset) :: out) (by omega) (by omega)
      exact ⟨c,by rw [next,h]; simp [slots,Nat.add_assoc]⟩

theorem run_finds {v : View} {offset n : Nat} {s} (fit : offset + 8*n ≤ s.region.size) (small : offset + 8*n ≤ 2 ^ 64) :
    ∃ c, Finds v (run n) ⟨some s,offset⟩ (slots (s.region.address+offset) n) c := by
  obtain ⟨c,h⟩ := slots_read s n offset [] fit small
  have h : (Cursor.mk (some s) offset).run n 0 = .ok (slots (s.region.address+offset) n,c) := by
    simp only [Cursor.run,CoreLink.require,show n*8 ≤ s.region.size by omega,ite_true]
    simpa using h
  refine ⟨c,fun b p stop at_ room => ?_⟩
  unfold run at at_ room ⊢
  split at at_
  · rename_i few
    rw [ite_eq_left few] at room ⊢
    rw [op_size] at room ⊢
    refine ⟨1,Nat.le_refl _,fun fuel => ?_⟩
    have pos : ¬ p ≥ stop := by omega
    have high : (16*5+n)/16 = 5 := by omega
    have low : (16*5+n)%16 = n := by omega
    rw [rebaseFrom]
    simp only [pos,ite_false,byte_reads at_ (by omega) (by omega : p < stop),go]
    rw [high]
    simp only [low,h,go]
    cases rebaseFrom b v stop fuel (p+1) c <;> rfl
  · rename_i many
    rw [ite_eq_right many] at room ⊢
    rw [ByteArray.size_append,op_size] at room ⊢
    have num := at_.right
    rw [op_size] at num
    have operand := uleb_reads (stop := stop) num (by omega) (by omega)
    refine ⟨1,by omega,fun fuel => ?_⟩
    have pos : ¬ p ≥ stop := by omega
    rw [rebaseFrom]
    simp only [pos,ite_false,byte_reads at_.left (by omega) (by omega : p < stop),go,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,
      operand,h,← Nat.add_assoc]
    cases rebaseFrom b v stop fuel (p+1+(putUnsigned n).size) c <;> rfl

theorem runs_find {v : View} : ∀ (l : List Rebase) {segment start pending : Nat} {s}, v.segments[segment]? = some s →
    start + 8*pending ≤ s.region.size → start + 8*pending ≤ 2 ^ 64 → (∀ r ∈ l, r.seg.val ≤ 15) →
    (∀ r ∈ l, Fits v r.seg.val r.seg_off.val ∧ r.seg_off.val + 8 ≤ 2 ^ 64) →
    ∃ c, Finds v (runs 8 l segment (start+8*pending) pending) ⟨some s,start⟩
      (slots (s.region.address+start) pending ++ l.map fun r => address v r.seg.val r.seg_off.val) c
  | [], _, _, _, _, _, fit, small, _, _ => by
    obtain ⟨c,h⟩ := run_finds (v := v) fit small
    exact ⟨c,by simpa [runs] using h⟩
  | r :: l, segment, start, pending, s, is, fit, small, few, ok => by
    have ⟨⟨s',is',fit'⟩,small'⟩ := ok r (List.mem_cons_self ..)
    have low := few r (List.mem_cons_self ..)
    have few := fun r m => few r (List.mem_cons_of_mem _ m)
    have ok := fun r m => ok r (List.mem_cons_of_mem _ m)
    have here : address v r.seg.val r.seg_off.val = s'.region.address + r.seg_off.val := by simp [address,is']
    rw [runs]
    split
    · next same =>
      obtain ⟨same,next⟩ := same
      rw [same,is] at is'
      obtain rfl : s = s' := by simpa using is'
      obtain ⟨c,h⟩ := runs_find l (pending := pending+1) (start := start) is (by omega) (by omega) few ok
      refine ⟨c,?_⟩
      rw [slots_last] at h
      rw [show start+8*pending+8 = start+8*(pending+1) by omega]
      rw [List.map_cons,here,next]
      simpa [Nat.add_assoc] using h
    · obtain ⟨c,h⟩ := run_finds (v := v) fit small
      obtain ⟨d,k⟩ := runs_find l (pending := 1) (start := r.seg_off.val) is' (by omega) (by omega) few ok
      refine ⟨d,?_⟩
      have := h.trans ((place_finds c low (by omega) is').trans k)
      rw [List.map_cons,here]
      simpa [slots] using this

theorem padding {b : ByteArray} {p n : Nat} (h : At b p (zeros n)) : finished b p (p+n) = .ok () := by
  rw [finished,CoreLink.require,ite_eq_left]
  rw [List.all_eq_true]
  intro i m
  have ⟨a,z⟩ := List.mem_range'_1.mp m
  have ⟨_,is⟩ := get_reads h (i-p) (by rw [zeros_size]; omega)
  rw [show p+(i-p) = i by omega] at is
  rw [is]
  simp [zeros,bytes,List.getElem_toByteArray,raw]

/-- Nothing but padding follows the end. -/
theorem end_finds {b : ByteArray} {v : View} {p n fuel : Nat} (c : Cursor) (h : At b p (op 0 0 ++ zeros n)) :
    rebaseFrom b v (p+1+n) (fuel+1) p c = .ok [] := by
  have rest := h.right
  rw [op_size] at rest
  rw [rebaseFrom]
  simp only [show ¬ p ≥ p+1+n by omega,ite_false,byte_reads h.left (by omega) (by omega : p < p+1+n),go,Nat.mul_zero,Nat.add_zero,
    Nat.zero_div,padding rest]
  rfl

/-- The addresses that the reference reads from the whole stream. -/
theorem stream_reads {b : ByteArray} {v : View} {p n : Nat} {first : Rebase} {rest : List Rebase}
    (h : At b p (stream 8 first rest ++ zeros n)) (few : ∀ r ∈ first :: rest, r.seg.val ≤ 15)
    (ok : ∀ r ∈ first :: rest, Fits v r.seg.val r.seg_off.val ∧ r.seg_off.val + 8 ≤ 2 ^ 64) :
    rebaseFrom b v (p+((stream 8 first rest).size+n)) ((stream 8 first rest).size+n+1) p {} =
      .ok ((first :: rest).map fun r => address v r.seg.val r.seg_off.val) := by
  have ⟨⟨s,is,fit⟩,small⟩ := ok first (List.mem_cons_self ..)
  have low := few first (List.mem_cons_self ..)
  have start : Finds v (op 1 1) {} [] {} := by
    intro b p stop at_ room
    rw [op_size] at room ⊢
    refine ⟨1,Nat.le_refl _,fun fuel => ?_⟩
    rw [rebaseFrom]
    simp only [show ¬ p ≥ stop by omega,ite_false,byte_reads at_ (by omega) (by omega : p < stop),go,Nat.reduceMul,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,CoreLink.require,ite_true]
    cases rebaseFrom b v stop fuel (p+1) {} <;> rfl
  obtain ⟨c,k⟩ := runs_find rest (pending := 1) (start := first.seg_off.val) is (by omega) (by omega)
    (fun r m => few r (List.mem_cons_of_mem _ m)) (fun r m => ok r (List.mem_cons_of_mem _ m))
  have all := start.trans ((place_finds {} low (by omega) is).trans k)
  generalize e : op 1 1 ++ (place 2 first.seg.val first.seg_off.val ++ runs 8 rest first.seg.val (first.seg_off.val+8*1) 1) = body at all
  have split : stream 8 first rest = body ++ op 0 0 := by rw [← e]; simp [stream,ByteArray.append_assoc]
  rw [split,ByteArray.append_assoc] at h
  rw [split,ByteArray.size_append,op_size]
  obtain ⟨i,i1,i2⟩ := all b p (p+(body.size+1+n)) h.left (by omega)
  rw [show body.size+1+n+1 = (body.size+n-i)+1+1+i by omega,i2]
  have last := end_finds (v := v) (fuel := body.size+n-i+1) c h.right
  rw [show p+body.size+1+n = p+(body.size+1+n) by omega] at last
  rw [last]
  simp [Except.map,slots,address,is]

private theorem all_read {α} {f : Nat → CoreLink.Result α} {g : α → Nat} : ∀ (l : List Nat),
    (∀ a ∈ l, ∃ x, f a = .ok x ∧ g x = a) → ∃ xs, l.mapM f = .ok xs ∧ xs.map g = l
  | [], _ => ⟨[],rfl,rfl⟩
  | a :: l, h => by
    obtain ⟨x,h1,h2⟩ := h a (List.mem_cons_self ..)
    obtain ⟨xs,h3,h4⟩ := all_read l fun a m => h a (List.mem_cons_of_mem _ m)
    exact ⟨x :: xs,by rw [List.mapM_cons,h1,go,h3]; rfl,by simp [h2,h4]⟩

/-- The reference finds exactly the pointers that `put_rebases` was given. -/
theorem rebases_read {b : ByteArray} {v : View} {t : MachoLink.Table} {n : Nat} {first : Rebase} {rest : List Rebase}
    (h : At b t.offset (stream 8 first rest ++ zeros n)) (size : t.size = (stream 8 first rest).size + n)
    (few : ∀ r ∈ first :: rest, r.seg.val ≤ 15)
    (ok : ∀ r ∈ first :: rest, Fits v r.seg.val r.seg_off.val ∧ r.seg_off.val + 8 ≤ 2 ^ 64)
    (stored : ∀ r ∈ first :: rest, ∃ q, v.position (address v r.seg.val r.seg_off.val) 8 = some q ∧ q + 8 ≤ b.size) :
    ∃ ps, MachoLink.Image.rebases b v t = .ok ps ∧
      ps.toList.map (·.address) = (first :: rest).map fun r => address v r.seg.val r.seg_off.val := by
  have room := h.bound
  rw [ByteArray.size_append,zeros_size] at room
  have found := stream_reads h few ok
  unfold MachoLink.Image.rebases
  simp only [CoreLink.require,show t.offset+t.size ≤ b.size by omega,ite_true,go]
  rw [size,found,go]
  obtain ⟨ps,h1,h2⟩ := all_read (g := MachoLink.Pointer.address) (f := fun address => show CoreLink.Result MachoLink.Pointer from do
    let some p := v.position address 8 | throw s!"no stored pointer to rebase at {address}"
    let word ← CoreLink.field b p 8
    return { address, word := .rebase (word%2^56), high := word/2^56 })
    ((first :: rest).map fun r => address v r.seg.val r.seg_off.val) (by
      intro a m
      obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
      obtain ⟨q,q1,q2⟩ := stored r k
      exact ⟨_,by simp only [q1,CoreLink.field,q2,ite_true,go]; rfl,rfl⟩)
  exact ⟨ps.toArray,(congrArg (fun r => r >>= fun ps : List MachoLink.Pointer => (.ok ps.toArray : CoreLink.Result _)) h1).trans rfl,by simpa using h2⟩

#print axioms stream_reads
#print axioms rebases_read

end MachoOpcodeReads
