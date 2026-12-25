import LeFields
import PltWritten
import ShortProgram
import X86Retpoline

/-! The stubs of `.iplt` on x86-64: `jmp *slot(%rip)`, behind `endbr64` in an output with IBT. The word at `slot` receives what the resolver returns.
By `jumps`, such a stub is what the claim about whole links calls code that jumps to the address in this word (`Layout.Jumps`), wherever the loader
puts the output. -/
open Aeneas Aeneas.Std Result bald_x86_retpoline
open Short
namespace IpltJump

def front (endbr : Bool) : List Std.U8 := if endbr then [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8] else []

/-- The end of the instruction that jumps. -/
def next (endbr : Bool) (at_ : Nat) : Nat := at_+(front endbr).length+6

theorem jump_exact (endbr : Bool) (at_ slot : Std.U64) (room : at_.val+10 < 2^64) :
    ∃ (b : Array Std.U8 16#usize) (d : Std.U32), x86_64_iplt_jump endbr at_ slot = ok b ∧
      d.val = (slot.val+2^64-next endbr at_.val) % 2^32 ∧
      b.val = front endbr ++ [0xff#u8,0x25#u8] ++ (core.num.U32.to_le_bytes d).val ++ List.replicate (10-(front endbr).length) 0x90#u8 := by
  have four (d : Std.U32) : ∃ p q r s, (core.num.U32.to_le_bytes d).val = [p,q,r,s] ∧ Array.index_usize (core.num.U32.to_le_bytes d) 0#usize = ok p ∧
      Array.index_usize (core.num.U32.to_le_bytes d) 1#usize = ok q ∧ Array.index_usize (core.num.U32.to_le_bytes d) 2#usize = ok r ∧
      Array.index_usize (core.num.U32.to_le_bytes d) 3#usize = ok s := by
    have len : (core.num.U32.to_le_bytes d).val.length = 4 := by simp
    match e : (core.num.U32.to_le_bytes d).val, len with
    | [p,q,r,s], _ => exact ⟨p,q,r,s,rfl,by simp [Array.index_usize,e],by simp [Array.index_usize,e],by simp [Array.index_usize,e],by simp [Array.index_usize,e]⟩
  have both : ∀ n : Std.U64, n.val ≤ 10 → ∃ d : Std.U32, ∃ z : Std.U64, at_+n = ok z ∧ Std.U64.wrapping_add at_ n = z ∧
      UScalar.cast .U32 (core.num.U64.wrapping_sub slot z) = d ∧ d.val = (slot.val+2^64-(at_.val+n.val)) % 2^32 := by
    intro n le
    obtain ⟨z,add,wrap,is⟩ := Straight.plus64 at_ n (by scalar_tac)
    refine ⟨_,z,add,wrap,rfl,?_⟩
    rw [UScalar.cast_val_eq,core.num.U64.wrapping_sub_val_eq,is]
    simp only [UScalarTy.numBits,UScalar.size]
    omega
  cases endbr with
  | false =>
    obtain ⟨d,z,add,wrap,cast,is⟩ := both 6#u64 (by decide)
    obtain ⟨p,q,r,s,all,i0,i1,i2,i3⟩ := four d
    refine ⟨Array.make 16#usize [255#u8,37#u8,p,q,r,s,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8],d,?_,by simpa [next,front] using is,?_⟩
    · have run := And.intro add wrap
      unfold x86_64_iplt_jump
      simp only [Bool.false_eq_true,ite_false,bind_ok,lift,run,cast,i0,i1,i2,i3]
    · rw [all]; rfl
  | true =>
    obtain ⟨d,z,add,wrap,cast,is⟩ := both 10#u64 (by decide)
    obtain ⟨p,q,r,s,all,i0,i1,i2,i3⟩ := four d
    refine ⟨Array.make 16#usize [243#u8,15#u8,30#u8,250#u8,255#u8,37#u8,p,q,r,s,144#u8,144#u8,144#u8,144#u8,144#u8,144#u8],d,?_,by simpa [next,front] using is,?_⟩
    · have run := And.intro add wrap
      unfold x86_64_iplt_jump
      simp only [ite_true,bind_ok,lift,run,cast,i0,i1,i2,i3]
    · rw [all]; rfl

/-- Bytes in memory have the value of the bytes. -/
theorem number_bytes {m : Memory} : ∀ (l : List Std.U8) (a : Nat), (∀ i (h : i < l.length), m (a+i) = some (.byte l[i].val)) →
    m.number a l.length = some (Stub.unsigned l)
  | [], _, _ => rfl
  | b :: l, a, h => by
    have ih := number_bytes (m := m) l (a+1) fun i lt => by
      rw [show a+1+i = a+(i+1) by omega]
      exact h (i+1) (by simpa using lt)
    have zero := h 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at zero
    unfold Memory.number at ih ⊢
    rw [List.length_cons,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
    have rest : ∀ {f : Nat → Option Nat → Option Nat}, (∀ i v, f i v = match m (a+1+i), v with | some (.byte c), some v => some (c+256*v) | _, _ => none) →
        List.foldr f (some 0) (List.range l.length) = some (Stub.unsigned l) := by
      intro f same
      refine Eq.trans ?_ ih
      exact List.foldr_ext _ _ _ fun i _ v => same i v
    rw [rest fun i v => by rw [show a+i.succ = a+1+i by omega]; rfl,Nat.add_zero,zero]; rfl

/-- **The stub at `at_` jumps to the address in the word at `slot`**, if it is near enough. `bias` is how far the loader moves the output. -/
theorem jumps {l : Layout} {x : Inputs} {m : Memory} {bias : Nat} {endbr : Bool} {at_ slot : Std.U64} {b : Array Std.U8 16#usize}
    (run : x86_64_iplt_jump endbr at_ slot = ok b) (room : at_.val+10 < 2^64)
    (near : next endbr at_.val ≤ slot.val+2^31 ∧ slot.val < next endbr at_.val+2^31) (top : bias+slot.val < 2^64)
    (there : ∀ i (h : i < b.val.length), m (bias+at_.val+i) = some (.byte b.val[i].val))
    {f : Word} (word : m.word (bias+slot.val) = some f) (quiet : l.Quiet x (bias+slot.val)) : l.Jumps x m (bias+at_.val) f := by
  obtain ⟨b',d,run',dist,all⟩ := jump_exact endbr at_ slot room
  obtain rfl : b = b' := by simpa using run.symm.trans run'
  have four : (core.num.U32.to_le_bytes d).val.length = 4 := by simp
  -- A part of the stub in memory.
  have part : ∀ xs ys zs : List Std.U8, b.val = xs ++ (ys ++ zs) → m.number (bias+at_.val+xs.length) ys.length = some (Stub.unsigned ys) := by
    intro xs ys zs is
    refine number_bytes _ _ fun i lt => ?_
    have := there (xs.length+i) (by rw [is]; simp; omega)
    rw [show bias+at_.val+xs.length+i = bias+at_.val+(xs.length+i) by omega,this]
    simp only [is]
    rw [List.getElem_append_right (by omega),List.getElem_append_left (by simpa using lt)]
    simp
  have code := part (front endbr) [0xff#u8,0x25#u8] _ (by rw [all]; simp only [List.append_assoc]; rfl)
  have field := part (front endbr ++ [0xff#u8,0x25#u8]) (core.num.U32.to_le_bytes d).val _ (by rw [all,List.append_assoc (front endbr ++ _)])
  rw [four,LeFields.value32] at field
  have small : (front endbr).length ≤ 4 := by cases endbr <;> decide
  have target : (bias+at_.val+(front endbr).length+6+d.val+if d.val < 2^31 then 0 else 2^64-2^32) % 2^64 = bias+slot.val := by
    unfold next at near dist
    split <;> omega
  refine ⟨(front endbr).map (·.val),by cases endbr <;> simp [front],?_⟩
  simp only [List.length_map]
  refine ⟨fun i lt => ?_,code,d.val,?_,?_⟩
  · have := there i (by rw [all]; simp; omega)
    rw [this]
    simp only [all,List.append_assoc]
    rw [List.getElem_append_left lt]
    simp [lt]
  · rw [show bias+at_.val+(front endbr).length+2 = bias+at_.val+(front endbr ++ [0xff#u8,0x25#u8]).length by simp; omega]
    exact field
  · simp only [target]
    exact ⟨word,quiet⟩

/-- **The claim about whole links takes the stub at `at_` for an entry of the PLT** that jumps through the word at `slot`, if this is near enough. The program may see its
address, since the stub starts with `endbr64` in an output with IBT. The loader fills the word at the start of the program (`filled`). -/
theorem entered {c : SystemLink.Meaning.Case} {endbr seen : Bool} {at_ slot : Std.U64} {b : Array Std.U8 16#usize} (run : x86_64_iplt_jump endbr at_ slot = ok b)
    (room : at_.val+10 < 2^64) (near : SystemLink.Stages.Reach (next endbr at_.val) slot.val) (there : SystemLink.Stages.Code c at_.val (b.val.map (·.val)))
    (guarded : seen = true → SystemLink.features c.plan &&& 1 = 0 ∨ endbr = true)
    (filled : ((c.view.sites[slot.val]?).any fun e => c.view.machine.request e.code == some .jump) = false) : c.entry at_.val seen = some slot.val := by
  obtain ⟨b',d,run',dist,all⟩ := jump_exact endbr at_ slot room
  obtain rfl : b = b' := by simpa using run.symm.trans run'
  have bytes : (core.num.U32.to_le_bytes d).val.map (·.val) = SystemLink.Stages.four d.val := by
    have len : (core.num.U32.to_le_bytes d).val.length = 4 := by simp
    have is := LeFields.value32 d
    match e : (core.num.U32.to_le_bytes d).val, len with
    | [p,q,r,s], _ =>
      rw [e] at is
      simp only [Stub.unsigned] at is
      simp only [List.map_cons,List.map_nil,SystemLink.Stages.four,List.cons.injEq,and_true]
      refine ⟨?_,?_,?_,?_⟩ <;> scalar_tac
  have fronts : (front endbr).map (·.val) = if endbr then SystemLink.Meaning.Case.endbr else [] := by cases endbr <;> rfl
  have size : ((front endbr).map (·.val)).length = (front endbr).length := List.length_map ..
  refine SystemLink.Stages.entry_exact (front := (front endbr).map (·.val)) (rest := (List.replicate (10-(front endbr).length) 0x90#u8).map (·.val)) ?_ ?_ ?_ ?_ ?_
  · rw [fronts]; cases endbr <;> simp
  · rw [all] at there
    simp only [List.map_append,bytes,dist] at there
    unfold SystemLink.Stages.through SystemLink.Stages.distance
    rw [size]
    exact there
  · rw [size]; exact near
  · rw [fronts]
    intro s
    exact (guarded s).imp_right fun h => by rw [h]; rfl
  · intro h
    rw [filled] at h
    cases h

#print axioms jump_exact
#print axioms jumps
#print axioms entered
end IpltJump
