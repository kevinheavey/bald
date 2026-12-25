import LeFields
import DynPltX86Mir
import LoopRounds
import PltWritten
import X86Retpoline

/-! The writer of the PLT on x86-64 (`bald_x86_retpoline::plt`): `.plt`, `.plt.sec`, the words of `.got.plt` and their relocations. -/
open Aeneas Aeneas.Std Result ControlFlow bald_x86_retpoline
open SystemLink.Stages (four distance through late head)
open SystemLink.Meaning.Case (endbr)
namespace PltWriter

/-- A number in eight bytes. -/
def eight (n : Nat) : List Nat := (List.range 8).map fun i => n/256^i%256

theorem digits : ∀ (l : List Std.U8), l.map (·.val) = (List.range l.length).map fun i => Stub.unsigned l/256^i%256
  | [] => rfl
  | b :: l => by
    have small : b.val < 256 := by have := b.hBounds; simpa using this
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_cons,List.map_map,digits l]
    simp only [Stub.unsigned,List.cons.injEq]
    refine ⟨by simp [Nat.mod_eq_of_lt small],List.map_congr_left fun i _ => ?_⟩
    simp only [Function.comp]
    rw [Nat.pow_succ,Nat.mul_comm (256^i) 256,← Nat.div_div_eq_div_mul,show (b.val+256*Stub.unsigned l)/256 = Stub.unsigned l by omega]

theorem bytes32 (d : Std.U32) : (core.num.U32.to_le_bytes d).val.map (·.val) = four d.val := by
  rw [digits,LeFields.value32]
  simp [four,List.range_succ]

theorem bytes64 (d : Std.U64) : (core.num.U64.to_le_bytes d).val.map (·.val) = eight d.val := by
  rw [digits,LeFields.value64]
  simp [eight]

/-- Four bytes one by one. -/
theorem parts (a : Std.Array Std.U8 4#usize) : ∃ p q r s, a.val = [p,q,r,s] ∧ Array.index_usize a 0#usize = ok p ∧ Array.index_usize a 1#usize = ok q ∧
    Array.index_usize a 2#usize = ok r ∧ Array.index_usize a 3#usize = ok s := by
  have len : a.val.length = 4 := by simp
  match e : a.val, len with
  | [p,q,r,s], _ => exact ⟨p,q,r,s,rfl,by simp [Array.index_usize,e],by simp [Array.index_usize,e],by simp [Array.index_usize,e],by simp [Array.index_usize,e]⟩

theorem pure_ {α : Type} (x : α) : lift x = ok x := rfl

theorem distance_exact (target next : Std.U64) : ∃ a, plt.distance target next = ok a ∧ a.val.map (·.val) = distance next.val target.val := by
  refine ⟨_,by simp only [plt.distance,pure_,bind_ok]; rfl,?_⟩
  rw [bytes32]
  unfold distance
  congr 1
  rw [UScalar.cast_val_eq,core.num.U64.wrapping_sub_val_eq]
  have := next.hBounds
  simp only [UScalarTy.numBits,UScalar.size] at this ⊢
  omega

theorem sum (a b : Std.U64) (room : a.val+b.val < 2^64) : (core.num.U64.wrapping_add a b).val = a.val+b.val := by
  rw [core.num.U64.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by simpa [Std.U64.size,Std.U64.numBits] using room)

theorem header_exact (base got : Std.U64) (room : base.val+12 < 2^64) (room' : got.val+16 < 2^64) :
    ∃ b, plt.header base got = ok b ∧ b.val.map (·.val) = head base.val got.val [0x90,0x90,0x90,0x90] := by
  obtain ⟨a,run,is⟩ := distance_exact (core.num.U64.wrapping_add got 8#u64) (core.num.U64.wrapping_add base 6#u64)
  obtain ⟨a',run',is'⟩ := distance_exact (core.num.U64.wrapping_add got 16#u64) (core.num.U64.wrapping_add base 12#u64)
  obtain ⟨p,q,r,s,all,i0,i1,i2,i3⟩ := parts a
  obtain ⟨p',q',r',s',all',j0,j1,j2,j3⟩ := parts a'
  refine ⟨_,by simp only [plt.header,pure_,bind_ok,run,run',i0,i1,i2,i3,j0,j1,j2,j3]; rfl,?_⟩
  rw [sum _ _ (by simp; omega),sum _ _ (by simp; omega),all] at is
  rw [sum _ _ (by simp; omega),sum _ _ (by simp; omega),all'] at is'
  unfold head
  change _ = [0xff,0x35] ++ distance (base.val+(6#u64).val) (got.val+(8#u64).val) ++ [0xff,0x25] ++ distance (base.val+(12#u64).val) (got.val+(16#u64).val) ++ [0x90,0x90,0x90,0x90]
  rw [← is,← is']; rfl

theorem entry_exact (base at_ slot : Std.U64) (i : Std.U32) (room : at_.val+16 < 2^64) :
    ∃ b, plt.entry base at_ slot i = ok b ∧ b.val.map (·.val) = through [] at_.val slot.val ([0x68] ++ four i.val ++ [0xe9] ++ distance (at_.val+16) base.val) := by
  obtain ⟨a,run,is⟩ := distance_exact slot (core.num.U64.wrapping_add at_ 6#u64)
  obtain ⟨a',run',is'⟩ := distance_exact base (core.num.U64.wrapping_add at_ 16#u64)
  obtain ⟨p,q,r,s,all,i0,i1,i2,i3⟩ := parts a
  obtain ⟨p',q',r',s',all',j0,j1,j2,j3⟩ := parts a'
  obtain ⟨u,v,w,x,num,k0,k1,k2,k3⟩ := parts (core.num.U32.to_le_bytes i)
  refine ⟨_,by simp only [plt.entry,pure_,bind_ok,run,run',i0,i1,i2,i3,j0,j1,j2,j3,k0,k1,k2,k3]; rfl,?_⟩
  rw [sum _ _ (by simp; omega),all] at is
  rw [sum _ _ (by simp; omega),all'] at is'
  have number := bytes32 i
  rw [num] at number
  unfold through
  change _ = [] ++ [0xff,0x25] ++ distance (at_.val+(6#u64).val) slot.val ++ ([0x68] ++ four i.val ++ [0xe9] ++ distance (at_.val+(16#u64).val) base.val)
  rw [← is,← is',← number]; rfl

theorem bound_exact (at_ slot : Std.U64) (room : at_.val+10 < 2^64) :
    ∃ b, plt.bound at_ slot = ok b ∧ b.val.map (·.val) = through endbr at_.val slot.val [0x66,0x0f,0x1f,0x44,0,0] := by
  obtain ⟨a,run,is⟩ := distance_exact slot (core.num.U64.wrapping_add at_ 10#u64)
  obtain ⟨p,q,r,s,all,i0,i1,i2,i3⟩ := parts a
  refine ⟨_,by simp only [plt.bound,pure_,bind_ok,run,i0,i1,i2,i3]; rfl,?_⟩
  rw [sum _ _ (by simp; omega),all] at is
  unfold through
  change _ = endbr ++ [0xff,0x25] ++ distance (at_.val+(10#u64).val) slot.val ++ [0x66,0x0f,0x1f,0x44,0,0]
  rw [← is]; rfl

theorem lazy_exact (base at_ : Std.U64) (i : Std.U32) (room : at_.val+14 < 2^64) :
    ∃ b, plt.lazy base at_ i = ok b ∧ b.val.map (·.val) = late endbr at_.val i.val base.val [0x66,0x90] := by
  obtain ⟨a,run,is⟩ := distance_exact base (core.num.U64.wrapping_add at_ 14#u64)
  obtain ⟨p,q,r,s,all,i0,i1,i2,i3⟩ := parts a
  obtain ⟨u,v,w,x,num,k0,k1,k2,k3⟩ := parts (core.num.U32.to_le_bytes i)
  refine ⟨_,by simp only [plt.lazy,pure_,bind_ok,run,i0,i1,i2,i3,k0,k1,k2,k3]; rfl,?_⟩
  rw [sum _ _ (by simp; omega),all] at is
  have number := bytes32 i
  rw [num] at number
  unfold late
  change _ = endbr ++ [0x68] ++ four i.val ++ [0xe9] ++ distance (at_.val+(14#u64).val) base.val ++ [0x66,0x90]
  rw [← is,← number]; rfl

/-! ## The file -/

/-- Bytes at a place of the file. -/
abbrev Piece := Nat × List Nat

/-- `l` with the bytes `b` from `p` on. -/
def store (l : List Nat) (x : Piece) : List Nat := l.take x.1 ++ x.2 ++ l.drop (x.1+x.2.length)

/-- `put`, `put_words` and `put_halves` store their bytes, if there is room for them. `view` gives the bytes of the image. -/
structure Stores {I : Type} (inst : plt.Image I) (view : I → List Nat) : Prop where
  words : ∀ (out : I) (p : Std.Usize) (a b c : Std.U64), p.val+24 ≤ (view out).length →
    ∃ out', inst.put_words out p (Array.make 3#usize [a,b,c]) = ok out' ∧ view out' = store (view out) (p.val,eight a.val ++ eight b.val ++ eight c.val)
  halves : ∀ (out : I) (p : Std.Usize) (a b c : Std.U32), p.val+12 ≤ (view out).length →
    ∃ out', inst.put_halves out p (Array.make 3#usize [a,b,c]) = ok out' ∧ view out' = store (view out) (p.val,four a.val ++ four b.val ++ four c.val)
  put : ∀ {N : Std.Usize} (out : I) (p : Std.Usize) (b : Std.Array Std.U8 N), p.val+N.val ≤ (view out).length →
    ∃ out', inst.put out p b = ok out' ∧ view out' = store (view out) (p.val,b.val.map (·.val))

/-- A slice is such an image. -/
theorem stores_slice : ∃ inst : plt.Image (Slice Std.U8), Stores inst fun s => s.val.map (·.val) := by
  let next (s : Slice Std.U8) (p : Nat) (b : List Std.U8) : List Std.U8 := s.val.take p ++ b ++ s.val.drop (p+b.length)
  let write (s : Slice Std.U8) (p : Nat) (b : List Std.U8) : Result (Slice Std.U8) :=
    if h : (next s p b).length ≤ Std.Usize.max then ok (Slice.from (next s p b) h) else fail .panic
  have writes (s : Slice Std.U8) (p : Nat) (b : List Std.U8) (room : p+b.length ≤ s.val.length) :
      ∃ s', write s p b = ok s' ∧ s'.val.map (·.val) = store (s.val.map (·.val)) (p,b.map (·.val)) := by
    have size : (next s p b).length = s.val.length := by simp [next]; omega
    have h : (next s p b).length ≤ Std.Usize.max := by rw [size]; exact s.property
    exact ⟨_,dite_eq_left h,by simp [store,next,List.map_take,List.map_drop]⟩
  let bytes (w : Std.U64) : List Std.U8 := (core.num.U64.to_le_bytes w).val
  let small (w : Std.U32) : List Std.U8 := (core.num.U32.to_le_bytes w).val
  refine ⟨⟨fun {N} s p b => write s p.val b.val,fun s p w => write s p.val (w.val.flatMap bytes),fun s p w => write s p.val (w.val.flatMap small)⟩,
    ⟨fun s p a b c room => ?_,fun s p a b c room => ?_,fun {N} s p b room => ?_⟩⟩
  · have len (w : Std.U64) : (bytes w).length = 8 := by simp [bytes]
    have all : (Array.make 3#usize [a,b,c]).val.flatMap bytes = bytes a ++ (bytes b ++ bytes c) := by simp [Array.make]
    obtain ⟨s',run,is⟩ := writes s p.val ((Array.make 3#usize [a,b,c]).val.flatMap bytes) (by rw [all]; simpa [len] using room)
    refine ⟨s',run,is.trans ?_⟩
    rw [all,List.map_append,List.map_append,bytes64,bytes64,bytes64,List.append_assoc]
  · have len (w : Std.U32) : (small w).length = 4 := by simp [small]
    have all : (Array.make 3#usize [a,b,c]).val.flatMap small = small a ++ (small b ++ small c) := by simp [Array.make]
    obtain ⟨s',run,is⟩ := writes s p.val ((Array.make 3#usize [a,b,c]).val.flatMap small) (by rw [all]; simpa [len] using room)
    refine ⟨s',run,is.trans ?_⟩
    rw [all,List.map_append,List.map_append,bytes32,bytes32,bytes32,List.append_assoc]
  · have len : b.val.length = N.val := by simp
    exact writes s p.val b.val (by rw [len]; simpa using room)

theorem store_length {l : List Nat} {x : Piece} (room : x.1+x.2.length ≤ l.length) : (store l x).length = l.length := by
  simp [store]; omega

theorem Stores.piece {I : Type} {inst : plt.Image I} {view : I → List Nat} (h : Stores inst view) {N : Std.Usize} {out : I} {p : Std.Usize} {b : Std.Array Std.U8 N} {l : List Nat}
    {q : Nat} {c : List Nat} (sees : view out = l) (at_ : p.val = q) (is : b.val.map (·.val) = c) (room : q+c.length ≤ l.length) :
    ∃ out', inst.put out p b = ok out' ∧ view out' = store l (q,c) ∧ (store l (q,c)).length = l.length := by
  subst sees at_ is
  have len : b.val.length = N.val := by simp
  obtain ⟨out',run,is⟩ := h.put out p b (by simpa [len] using room)
  exact ⟨out',run,is,store_length room⟩

/-- The size of a relocation. That of x32 is `narrow`. -/
def rowSize : Bool → Nat
  | false => 24
  | true => 12

/-- A relocation of the kind `R_X86_64_JUMP_SLOT`, in the form of ELF64 or of ELF32. -/
def rowBytes (narrow : Bool) (slot symbol addend : Nat) : List Nat := match narrow with
  | false => eight slot ++ eight (symbol*2^32+7) ++ eight addend
  | true => four slot ++ four (symbol*2^8+7) ++ four addend

/-- What the PLT consists of, for entry `i`. `symbol` is the number of its dynamic symbol. -/
def pieces (narrow : Bool) (P : plt.Plt) (symbol i : Nat) : List Piece :=
  let slot := P.got.address.val+(3+i)*8
  let at_ := P.code.address.val+16+i*16
  let place := P.code.offset.val+16+i*16
  let row := P.relocations.offset.val+i*rowSize narrow
  let code := match P.bound with
    | none => [(place,through [] at_ slot ([0x68] ++ four i ++ [0xe9] ++ distance (at_+16) P.code.address.val))]
    | some s => [(s.offset.val+i*16,through endbr (s.address.val+i*16) slot [0x66,0x0f,0x1f,0x44,0,0]),(place,late endbr at_ i P.code.address.val [0x66,0x90])]
  let first := match P.bound with
    | none => at_+6
    | some _ => at_
  let jump := match P.bound with
    | none => at_
    | some s => s.address.val+i*16+4
  code ++ [(P.got.offset.val+(3+i)*8,eight first),(row,rowBytes narrow slot symbol (if P.mark then jump else 0))]

/-- The start of the table and of the PLT. -/
def starts (P : plt.Plt) : List Piece :=
  [(P.got.offset.val,eight P.dynamic.val),(P.code.offset.val,head P.code.address.val P.got.address.val [0x90,0x90,0x90,0x90])]

/-- The addresses fit in 64 bits, and the file has room for the sections, with `n` entries. -/
structure Fits (narrow : Bool) (P : plt.Plt) (n size : Nat) : Prop where
  few : n ≤ 2^32
  whole : size ≤ Std.Usize.max
  code : P.code.address.val+16+n*16 < 2^64 ∧ P.code.offset.val+16+n*16 ≤ size
  bound : ∀ s, P.bound = some s → s.address.val+n*16 < 2^64 ∧ s.offset.val+n*16 ≤ size
  got : P.got.address.val+24+n*8 < 2^64 ∧ P.got.offset.val+24+n*8 ≤ size
  relocations : P.relocations.offset.val+n*rowSize narrow ≤ size

theorem eight_length (n : Nat) : (eight n).length = 8 := by simp [eight]
theorem four_length (n : Nat) : (four n).length = 4 := rfl
theorem row_length (narrow : Bool) (a b c : Nat) : (rowBytes narrow a b c).length = rowSize narrow := by
  cases narrow <;> simp [rowBytes,rowSize,eight,four]
theorem row_sizes (narrow : Bool) : 0 < rowSize narrow ∧ rowSize narrow ≤ 24 := by cases narrow <;> decide
/-- The relocations of two entries don't overlap. -/
theorem row_step {a b : Nat} (lt : a < b) (w : Nat) : a*w+w ≤ b*w := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w lt
theorem distance_length (a b : Nat) : (distance a b).length = 4 := rfl
theorem through_length (f r : List Nat) (a b : Nat) : (through f a b r).length = f.length+6+r.length := by
  simp only [through,List.length_append,distance_length,List.length_cons,List.length_nil]
theorem late_length (f r : List Nat) (a i b : Nat) : (late f a i b r).length = f.length+10+r.length := by
  simp only [late,List.length_append,distance_length,four_length,List.length_cons,List.length_nil]
theorem head_length (a b : Nat) (r : List Nat) : (head a b r).length = 12+r.length := by
  simp only [head,List.length_append,distance_length,List.length_cons,List.length_nil]
theorem endbr_length : endbr.length = 4 := rfl
attribute [local simp] eight_length four_length row_length distance_length through_length late_length head_length endbr_length

variable {narrow : Bool} {I S : Type} {inst : plt.Image I} {view : I → List Nat} {call : core.ops.function.Fn S Std.Usize Std.U32} {symbols : S} {symbol : Nat → Nat}

theorem information (v : Std.U32) : ∃ z : Std.U64, (core.convert.num.FromU64U32.from v : Std.U64) <<< 32#i32 = ok z ∧
    Std.U64.wrapping_shl (core.convert.num.FromU64U32.from v) (IScalar.hcast .U32 32#i32) = z ∧ (z ||| core.convert.num.FromU64U32.from 7#u32).val = v.val*2^32+7 := by
  refine ⟨_,Straight.shl _ 32#i32 (by decide),Straight.shlU64 _ 32#i32 (by decide),?_⟩
  have small := v.hBounds
  simp only [UScalarTy.numBits] at small
  rw [UScalar.val_or]
  have seven : (core.convert.num.FromU64U32.from 7#u32 : Std.U64).val = 7 := core.convert.num.FromU64U32.from_val_eq _
  rw [seven]
  change (((core.convert.num.FromU64U32.from v : Std.U64).bv <<< 32).toNat ||| 7) = _
  rw [BitVec.toNat_shiftLeft]
  have is : (core.convert.num.FromU64U32.from v : Std.U64).bv.toNat = v.val := by
    exact core.convert.num.FromU64U32.from_val_eq v
  rw [is,Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),← Nat.shiftLeft_add_eq_or_of_lt (by decide),Nat.shiftLeft_eq]

theorem four_cut (n : Nat) : four (n%2^32) = four n := by
  simp only [four,List.cons.injEq,and_true]; omega

theorem four_cast (n : Std.U64) : four (UScalar.cast .U32 n : Std.U32).val = four n.val := by
  rw [UScalar.cast_val_eq]; exact four_cut _

theorem information32 (v : Std.U32) : ∃ z : Std.U32, v <<< 8#i32 = ok z ∧ Std.U32.wrapping_shl v (IScalar.hcast .U32 8#i32) = z ∧
    four (z ||| 7#u32).val = four (v.val*2^8+7) := by
  refine ⟨_,Straight.shl _ 8#i32 (by decide),Straight.shlU32 _ 8#i32 (by decide),?_⟩
  rw [UScalar.val_or]
  change four ((v.bv <<< 8).toNat ||| 7) = _
  rw [BitVec.toNat_shiftLeft]
  change four (v.val <<< 8 % 2^32 ||| 7) = _
  rw [Nat.shiftLeft_eq,show v.val*2^8%2^32 = v.val%2^24*2^8 by omega,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (by decide),Nat.shiftLeft_eq,← four_cut,
    ← four_cut (v.val*2^8+7)]
  exact congrArg four (by omega)

/-- One round of the loop writes one entry. -/
theorem round (stores : Stores inst view) (P : plt.Plt) {n : Nat} {out : I} (fits : Fits narrow P n (view out).length)
    (named : ∀ i : Std.Usize, i.val < n → ∃ v, call.call symbols i = ok v ∧ v.val = symbol i.val) (i i' stop : Std.Usize) (lt : i.val < n)
    (step : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i,stop⟩ = ok (some i,⟨i',stop⟩)) :
    ∃ out', plt.entries_loop.body P.bound.isSome narrow inst call P.mark symbols P.code P.got P.relocations ⟨i,stop⟩ out (P.bound.getD P.code) =
      ok (.cont (⟨i',stop⟩,out',P.bound.getD P.code)) ∧ view out' = (pieces narrow P (symbol i.val) i.val).foldl store (view out) := by
  obtain ⟨few,whole,⟨ca,co⟩,b_,⟨ga,go⟩,ro⟩ := fits
  have top : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
  obtain ⟨m,m_is⟩ : ∃ m : Std.U64, m = UScalar.cast .U64 i := ⟨_,rfl⟩
  have mv : m.val = i.val := by rw [m_is]; simp
  obtain ⟨w,w_is⟩ : ∃ w : Std.U32, w = UScalar.cast .U32 i := ⟨_,rfl⟩
  have wv : w.val = i.val := by rw [w_is,UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  -- The numbers of 64 bits.
  obtain ⟨a1,p1,p1',v1⟩ := Straight.plus64 3#u64 m (by simp; omega)
  obtain ⟨a2,p2,p2',v2⟩ := Straight.times64 a1 8#u64 (by simp at v1 ⊢; omega)
  obtain ⟨slot,p3,p3',v3⟩ := Straight.plus64 P.got.address a2 (by simp at v1 v2 ⊢; omega)
  obtain ⟨a4,p4,p4',v4⟩ := Straight.plus64 P.code.address 16#u64 (by simp; omega)
  obtain ⟨a5,p5,p5',v5⟩ := Straight.times64 m 16#u64 (by simp; omega)
  obtain ⟨at_,p6,p6',v6⟩ := Straight.plus64 a4 a5 (by simp at v4 v5 ⊢; omega)
  -- Those of the file.
  obtain ⟨b1,q1,q1',u1⟩ := Straight.plusSize P.code.offset 16#usize (by simp; omega)
  obtain ⟨b2,q2,q2',u2⟩ := Straight.timesSize i 16#usize (by simp; omega)
  obtain ⟨place,q3,q3',u3⟩ := Straight.plusSize b1 b2 (by simp at u1 u2 ⊢; omega)
  obtain ⟨b4,q4,q4',u4⟩ := Straight.plusSize 3#usize i (by simp; omega)
  obtain ⟨b5,q5,q5',u5⟩ := Straight.timesSize b4 8#usize (by simp at u4 ⊢; omega)
  obtain ⟨b6,q6,q6',u6⟩ := Straight.plusSize P.got.offset b5 (by simp at u4 u5 ⊢; omega)
  simp only [show (3#u64 : Std.U64).val = 3 from rfl,show (8#u64 : Std.U64).val = 8 from rfl,show (16#u64 : Std.U64).val = 16 from rfl,mv] at v1 v2 v3 v4 v5 v6
  simp only [show (3#usize : Std.Usize).val = 3 by simp,show (8#usize : Std.Usize).val = 8 by simp,show (16#usize : Std.Usize).val = 16 by simp] at u1 u2 u3 u4 u5 u6
  obtain ⟨number,ask,number_is⟩ := named i lt
  have slot_is : slot.val = P.got.address.val+(3+i.val)*8 := by omega
  have at_is : at_.val = P.code.address.val+16+i.val*16 := by omega
  have place_is : place.val = P.code.offset.val+16+i.val*16 := by omega
  have word_is : b6.val = P.got.offset.val+(3+i.val)*8 := by omega
  -- The words are written in the same way with and without IBT.
  have rest (first jump : Std.U64) (o1 : I) (l : List Nat) (sees : view o1 = l) (len : l.length = (view out).length) :
      ∃ o2 o3, inst.put o1 b6 (core.num.U64.to_le_bytes first) = ok o2 ∧
        view o3 = [(b6.val,eight first.val),(P.relocations.offset.val+i.val*rowSize narrow,rowBytes narrow slot.val (symbol i.val) (if P.mark then jump.val else 0))].foldl store l ∧
        (narrow = false → ∃ b row info, (i * 24#usize = ok b ∧ Std.Usize.wrapping_mul i 24#usize = b) ∧
          (P.relocations.offset + b = ok row ∧ Std.Usize.wrapping_add P.relocations.offset b = row) ∧
          ((core.convert.num.FromU64U32.from number : Std.U64) <<< 32#i32 = ok info ∧ Std.U64.wrapping_shl (core.convert.num.FromU64U32.from number) (IScalar.hcast .U32 32#i32) = info) ∧
          inst.put_words o2 row (Array.make 3#usize [slot,info ||| core.convert.num.FromU64U32.from 7#u32,if P.mark = true then jump else 0#u64]) = ok o3) ∧
        (narrow = true → ∃ b row info, (i * 12#usize = ok b ∧ Std.Usize.wrapping_mul i 12#usize = b) ∧
          (P.relocations.offset + b = ok row ∧ Std.Usize.wrapping_add P.relocations.offset b = row) ∧
          (number <<< 8#i32 = ok info ∧ Std.U32.wrapping_shl number (IScalar.hcast .U32 8#i32) = info) ∧
          inst.put_halves o2 row (Array.make 3#usize [UScalar.cast .U32 slot,info ||| 7#u32,UScalar.cast .U32 (if P.mark = true then jump else 0#u64)]) = ok o3) := by
    obtain ⟨o2,r2,s2,n2⟩ := stores.piece (p := b6) sees rfl (bytes64 first) (by rw [eight_length]; omega)
    have chosen : (if P.mark = true then jump else 0#u64 : Std.U64).val = if P.mark then jump.val else 0 := by cases P.mark <;> rfl
    cases narrow with
    | false =>
      simp only [rowSize] at ro
      obtain ⟨b,q7,q7',u7⟩ := Straight.timesSize i 24#usize (by simp; omega)
      obtain ⟨row,q8,q8',u8⟩ := Straight.plusSize P.relocations.offset b (by simp at u7 ⊢; omega)
      rw [show (24#usize : Std.Usize).val = 24 by simp] at u7
      obtain ⟨info,shift,shift',is⟩ := information number
      obtain ⟨o3,r3,s3⟩ := stores.words o2 row slot (info ||| core.convert.num.FromU64U32.from 7#u32) (if P.mark = true then jump else 0#u64) (by rw [s2,n2]; omega)
      refine ⟨o2,o3,r2,?_,fun _ => ⟨b,row,info,⟨q7,q7'⟩,⟨q8,q8'⟩,⟨shift,shift'⟩,r3⟩,fun h => by cases h⟩
      rw [s3,s2,is,chosen,number_is,u8,u7]; rfl
    | true =>
      simp only [rowSize] at ro
      obtain ⟨b,q7,q7',u7⟩ := Straight.timesSize i 12#usize (by simp; omega)
      obtain ⟨row,q8,q8',u8⟩ := Straight.plusSize P.relocations.offset b (by simp at u7 ⊢; omega)
      rw [show (12#usize : Std.Usize).val = 12 by simp] at u7
      obtain ⟨info,shift,shift',is⟩ := information32 number
      obtain ⟨o3,r3,s3⟩ := stores.halves o2 row (UScalar.cast .U32 slot) (info ||| 7#u32) (UScalar.cast .U32 (if P.mark = true then jump else 0#u64)) (by rw [s2,n2]; omega)
      refine ⟨o2,o3,r2,?_,fun h => (by cases h),fun _ => ⟨b,row,info,⟨q7,q7'⟩,⟨q8,q8'⟩,⟨shift,shift'⟩,r3⟩⟩
      rw [s3,s2,is,four_cast,four_cast,chosen,number_is,u8,u7]; rfl
  have both := And.intro (And.intro (And.intro p1 p1') (And.intro (And.intro p2 p2') (And.intro p3 p3'))) (And.intro (And.intro p4 p4') (And.intro (And.intro p5 p5') (And.intro p6 p6')))
  have both' := And.intro (And.intro (And.intro (And.intro q1 q1') (And.intro q2 q2')) (And.intro (And.intro q3 q3') (And.intro q4 q4')))
    (And.intro (And.intro q5 q5') (And.intro q6 q6'))
  have choice (jump : Std.U64) : (if P.mark = true then ok jump else ok 0#u64 : Result Std.U64) = ok (if P.mark = true then jump else 0#u64) := by split <;> rfl
  cases h : P.bound with
  | none =>
    obtain ⟨code,run,is⟩ := entry_exact P.code.address at_ slot w (by omega)
    obtain ⟨o1,r1,s1,n1⟩ := stores.piece (out := out) (p := place) rfl rfl is (by simp; omega)
    obtain ⟨first,f1,f1',v7⟩ := Straight.plus64 at_ 6#u64 (by simp; omega)
    obtain ⟨o2,o3,r2,s5,long,short⟩ := rest first at_ o1 _ s1 n1
    have more := And.intro f1 f1'
    refine ⟨o3,?_,?_⟩
    · cases narrow with
      | false =>
        obtain ⟨b,row,info,times,plus,shifts,r3⟩ := long rfl
        simp only [plt.entries_loop.body,Option.isSome_none,Option.getD_none,reduceIte,Bool.false_eq_true,step,uncurry,bind_ok,pure_,← m_is,← w_is,both,both',times,plus,more,run,r1,r2,r3,ask,shifts,plt.JUMP_SLOT,choice]
      | true =>
        obtain ⟨b,row,info,times,plus,shifts,r3⟩ := short rfl
        simp only [plt.entries_loop.body,Option.isSome_none,Option.getD_none,reduceIte,Bool.false_eq_true,step,uncurry,bind_ok,pure_,← m_is,← w_is,both,both',times,plus,more,run,r1,r2,r3,ask,shifts,plt.JUMP_SLOT,choice]
    · rw [s5]
      simp only [pieces,h,List.foldl_append,List.foldl_cons,List.foldl_nil,slot_is,at_is,place_is,word_is,wv,v7]
      rfl
  | some s =>
    obtain ⟨sa,so⟩ := b_ s h
    obtain ⟨address,t1,t1',x1⟩ := Straight.plus64 s.address a5 (by omega)
    obtain ⟨where_,t2,t2',x2⟩ := Straight.plusSize s.offset b2 (by omega)
    obtain ⟨jump,t3,t3',x3⟩ := Straight.plus64 address 4#u64 (by simp; omega)
    obtain ⟨code,run,is⟩ := bound_exact address slot (by omega)
    obtain ⟨code',run',is'⟩ := lazy_exact P.code.address at_ w (by omega)
    obtain ⟨o0,r0,s0,n0⟩ := stores.piece (out := out) (p := where_) rfl rfl is (by simp; omega)
    obtain ⟨o1,r1,s1,n1⟩ := stores.piece (p := place) s0 rfl is' (by rw [n0]; simp; omega)
    obtain ⟨o2,o3,r2,s5,long,short⟩ := rest at_ jump o1 _ s1 (n1.trans n0)
    have more := And.intro (And.intro t1 t1') (And.intro (And.intro t2 t2') (And.intro t3 t3'))
    have address_is : address.val = s.address.val+i.val*16 := by omega
    have where_is : where_.val = s.offset.val+i.val*16 := by omega
    refine ⟨o3,?_,?_⟩
    · cases narrow with
      | false =>
        obtain ⟨b,row,info,times,plus,shifts,r3⟩ := long rfl
        simp only [plt.entries_loop.body,Option.isSome_some,Option.getD_some,reduceIte,Bool.false_eq_true,step,uncurry,bind_ok,pure_,← m_is,← w_is,both,both',times,plus,more,run,run',r0,r1,r2,r3,ask,shifts,plt.JUMP_SLOT,choice]
      | true =>
        obtain ⟨b,row,info,times,plus,shifts,r3⟩ := short rfl
        simp only [plt.entries_loop.body,Option.isSome_some,Option.getD_some,reduceIte,step,uncurry,bind_ok,pure_,← m_is,← w_is,both,both',times,plus,more,run,run',r0,r1,r2,r3,ask,shifts,plt.JUMP_SLOT,choice]
    · rw [s5]
      simp only [pieces,h,List.foldl_append,List.foldl_cons,List.foldl_nil,slot_is,at_is,place_is,word_is,wv,x3,address_is,where_is]
      rfl

/-- **The writer puts the start of the PLT and the pieces of each entry into the file**, and changes nothing else. -/
theorem written (stores : Stores inst view) (P : plt.Plt) (count : Std.Usize) (out : I) (fits : Fits narrow P count.val (view out).length)
    (named : ∀ i : Std.Usize, i.val < count.val → ∃ v, call.call symbols i = ok v ∧ v.val = symbol i.val) :
    ∃ out', plt.write narrow inst call out P count symbols = ok out' ∧
      view out' = (starts P ++ (List.range count.val).flatMap fun i => pieces narrow P (symbol i) i).foldl store (view out) := by
  have piece_length (l : List Nat) (i : Nat) (lt : i < count.val) (fits : Fits narrow P count.val l.length) : ((pieces narrow P (symbol i) i).foldl store l).length = l.length := by
    obtain ⟨_,_,⟨_,co⟩,b_,⟨_,go⟩,ro⟩ := fits
    have fold : ∀ (ps : List Piece) (l : List Nat), (∀ x ∈ ps, x.1+x.2.length ≤ l.length) → (ps.foldl store l).length = l.length := by
      intro ps
      induction ps with
      | nil => intro _ _; rfl
      | cons x ps ih =>
        intro l room
        have one := store_length (room x List.mem_cons_self)
        rw [List.foldl_cons,ih _ fun y m => by rw [one]; exact room y (List.mem_cons_of_mem _ m),one]
    refine fold _ _ fun x m => ?_
    have step := row_step lt (rowSize narrow)
    cases h : P.bound with
    | none =>
      simp only [pieces,h,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl <;> simp only [eight_length,row_length] <;> first | omega | (simp; omega)
    | some s =>
      have := b_ s h
      simp only [pieces,h,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with (rfl | rfl) | rfl | rfl <;> simp only [eight_length,row_length] <;> first | omega | (simp; omega)
  have loop_ : ∀ (left : Nat) (i : Std.Usize) (out : I), count.val-i.val = left → i.val ≤ count.val → Fits narrow P count.val (view out).length →
      ∃ out', plt.entries_loop P.bound.isSome narrow inst call ⟨i,count⟩ out P.mark (P.bound.getD P.code) symbols P.code P.got P.relocations = ok out' ∧
        view out' = ((List.range' i.val left).flatMap fun i => pieces narrow P (symbol i) i).foldl store (view out) := by
    intro left
    induction left with
    | zero =>
      intro i out is upto _
      refine ⟨out,?_,rfl⟩
      unfold plt.entries_loop
      exact LoopRounds.last (by simp only [plt.entries_loop.body,LoopRounds.noNumber i count (by omega),bind_ok,uncurry])
    | succ left ih =>
      intro i out is upto fits
      obtain ⟨n,n_is,step⟩ := LoopRounds.number i count (by omega)
      obtain ⟨o1,run,sees⟩ := round stores P fits named i n count (by omega) step
      have len := piece_length (view out) i.val (by omega) fits
      obtain ⟨o2,go,all⟩ := ih n o1 (by omega) (by omega) (by rw [sees,len]; exact fits)
      refine ⟨o2,?_,by rw [all,sees,n_is,List.range'_succ,List.flatMap_cons,List.foldl_append]⟩
      unfold plt.entries_loop at go ⊢
      exact (LoopRounds.more run).trans go
  have fits_ := fits
  obtain ⟨_,_,⟨ca,co⟩,_,⟨ga,go⟩,_⟩ := fits_
  obtain ⟨code,run,is⟩ := header_exact P.code.address P.got.address (by omega) (by omega)
  obtain ⟨o1,r1,s1,n1⟩ := stores.piece (out := out) (p := P.got.offset) rfl rfl (bytes64 P.dynamic) (by rw [eight_length]; omega)
  obtain ⟨o2,r2,s2,n2⟩ := stores.piece (p := P.code.offset) s1 rfl is (by rw [n1]; simp; omega)
  obtain ⟨o3,all,sees⟩ := loop_ count.val 0#usize o2 (by simp) (by simp) (by rw [s2,n2,n1]; exact fits)
  refine ⟨o3,?_,?_⟩
  · simp only [plt.write,pure_,bind_ok,r1,run,r2]
    cases h : P.bound <;> · rw [h] at all; exact all
  rw [sees,s2,List.foldl_append,List.range_eq_range']
  simp only [starts,List.foldl_cons,List.foldl_nil,show (0#usize : Std.Usize).val = 0 by simp]

/-! ## What the file has at the end -/

/-- `x` is in the file. -/
def Has (l : List Nat) (x : Piece) : Prop := (l.drop x.1).take x.2.length = x.2

/-- They are at different places. -/
def Away (x y : Piece) : Prop := x.1+x.2.length ≤ y.1 ∨ y.1+y.2.length ≤ x.1

theorem store_get {l : List Nat} {x : Piece} (room : x.1+x.2.length ≤ l.length) (q : Nat) :
    (store l x)[q]? = if x.1 ≤ q ∧ q < x.1+x.2.length then x.2[q-x.1]? else l[q]? := by
  unfold store
  have cut : (l.take x.1).length = x.1 := by simp; omega
  by_cases a : q < x.1
  · rw [ite_eq_right (by omega),List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt a]
  · rw [List.append_assoc,List.getElem?_append_right (by omega),cut]
    by_cases b : q < x.1+x.2.length
    · rw [ite_eq_left ⟨by omega,b⟩,List.getElem?_append_left (by omega)]
    · rw [ite_eq_right (by omega),List.getElem?_append_right (by omega),List.getElem?_drop]
      congr 1; omega

theorem has_iff {l : List Nat} {x : Piece} : Has l x ↔ ∀ q < x.2.length, l[x.1+q]? = x.2[q]? := by
  constructor
  · intro h q lt
    have := congrArg (·[q]?) h
    simpa [List.getElem?_take_of_lt lt] using this
  · intro h
    refine List.ext_getElem? fun q => ?_
    rw [List.getElem?_take]
    split
    · rename_i lt; rw [List.getElem?_drop]; exact h q lt
    · rw [List.getElem?_eq_none (by omega)]

/-- Bytes stay if all others go elsewhere. -/
theorem has_all : ∀ (ps : List Piece) (l : List Nat), (∀ x ∈ ps, x.1+x.2.length ≤ l.length) → ps.Pairwise Away →
    (∀ x ∈ ps, Has (ps.foldl store l) x) ∧ (ps.foldl store l).length = l.length ∧
      ∀ x, (∀ y ∈ ps, Away x y) → Has l x → Has (ps.foldl store l) x
  | [], _, _, _ => ⟨by simp,rfl,fun _ _ h => h⟩
  | x :: ps, l, room, apart => by
    have fits := room x List.mem_cons_self
    have len := store_length fits
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨all,size,stay⟩ := has_all ps (store l x) (fun y m => by rw [len]; exact room y (List.mem_cons_of_mem _ m)) rest
    refine ⟨fun y m => ?_,size.trans len,fun y away h => stay y (fun z m => away z (List.mem_cons_of_mem _ m)) ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · refine stay y first (has_iff.mpr fun q lt => ?_)
        rw [store_get fits,ite_eq_left ⟨by omega,by omega⟩,Nat.add_sub_cancel_left]
      · exact all y m
    · refine has_iff.mpr fun q lt => ?_
      have := away x List.mem_cons_self
      rw [store_get fits,ite_eq_right (by unfold Away at this; omega)]
      exact has_iff.mp h q lt

/-- The sections have places of their own in the file. -/
structure Apart (narrow : Bool) (P : plt.Plt) (n : Nat) : Prop where
  code_got : P.code.offset.val+16+n*16 ≤ P.got.offset.val ∨ P.got.offset.val+24+n*8 ≤ P.code.offset.val
  code_rows : P.code.offset.val+16+n*16 ≤ P.relocations.offset.val ∨ P.relocations.offset.val+n*rowSize narrow ≤ P.code.offset.val
  got_rows : P.got.offset.val+24+n*8 ≤ P.relocations.offset.val ∨ P.relocations.offset.val+n*rowSize narrow ≤ P.got.offset.val
  bound : ∀ s, P.bound = some s → (s.offset.val+n*16 ≤ P.code.offset.val ∨ P.code.offset.val+16+n*16 ≤ s.offset.val) ∧
    (s.offset.val+n*16 ≤ P.got.offset.val ∨ P.got.offset.val+24+n*8 ≤ s.offset.val) ∧ (s.offset.val+n*16 ≤ P.relocations.offset.val ∨ P.relocations.offset.val+n*rowSize narrow ≤ s.offset.val)

/-- Where the pieces of an entry are. -/
theorem places {P : plt.Plt} {symbol i : Nat} {x : Piece} (m : x ∈ pieces narrow P symbol i) :
    x.1 = P.code.offset.val+16+i*16 ∧ x.2.length = 16 ∨ (∃ s, P.bound = some s ∧ x.1 = s.offset.val+i*16 ∧ x.2.length = 16) ∨
      x.1 = P.got.offset.val+(3+i)*8 ∧ x.2.length = 8 ∨ P.relocations.offset.val+i*rowSize narrow ≤ x.1 ∧ x.1+x.2.length ≤ P.relocations.offset.val+i*rowSize narrow+rowSize narrow := by
  cases h : P.bound with
  | none =>
    simp only [pieces,h,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact .inl ⟨rfl,by simp⟩
    · exact .inr (.inr (.inl ⟨rfl,by simp⟩))
    exact .inr (.inr (.inr (by simp)))
  | some s =>
    simp only [pieces,h,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (rfl | rfl) | rfl | rfl
    · exact .inr (.inl ⟨s,rfl,rfl,by simp⟩)
    · exact .inl ⟨rfl,by simp⟩
    · exact .inr (.inr (.inl ⟨rfl,by simp⟩))
    exact .inr (.inr (.inr (by simp)))

/-- **At the end the file has the start of the PLT, and for each entry its code, its word and its relocation.** -/
theorem present {P : plt.Plt} {n : Nat} {l : List Nat} (fits : Fits narrow P n l.length) (apart : Apart narrow P n) (symbol : Nat → Nat) :
    let l' := (starts P ++ (List.range n).flatMap fun i => pieces narrow P (symbol i) i).foldl store l
    l'.length = l.length ∧ (∀ x ∈ starts P, Has l' x) ∧ ∀ i < n, ∀ x ∈ pieces narrow P (symbol i) i, Has l' x := by
  obtain ⟨_,_,⟨_,co⟩,b_,⟨_,go⟩,ro⟩ := fits
  obtain ⟨a1,a2,a3,a4⟩ := apart
  have all : (∀ x ∈ starts P ++ (List.range n).flatMap fun i => pieces narrow P (symbol i) i, x.1+x.2.length ≤ l.length) ∧
      (starts P ++ (List.range n).flatMap fun i => pieces narrow P (symbol i) i).Pairwise Away := by
    have inside (i : Nat) (lt : i < n) (x : Piece) (m : x ∈ pieces narrow P (symbol i) i) : x.1+x.2.length ≤ l.length := by
      have step := row_step lt (rowSize narrow)
      rcases places m with ⟨a,b⟩ | ⟨s,h,a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
      · omega
      · have := (b_ s h).2; omega
      · omega
      · omega
    have cross (i j : Nat) (lt : i < j) (small : j < n) (x y : Piece) (m : x ∈ pieces narrow P (symbol i) i) (m' : y ∈ pieces narrow P (symbol j) j) : Away x y := by
      unfold Away
      have step := row_step lt (rowSize narrow)
      have step' := row_step small (rowSize narrow)
      rcases places m with ⟨a,b⟩ | ⟨s,h,a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> rcases places m' with ⟨a',b'⟩ | ⟨s',h',a',b'⟩ | ⟨a',b'⟩ | ⟨a',b'⟩ <;>
        first
        | omega
        | (have := a4 _ h; omega)
        | (have := a4 _ h'; omega)
        | (obtain rfl : s = s' := by simpa using h.symm.trans h'
           omega)
    have own (i : Nat) (lt : i < n) : (pieces narrow P (symbol i) i).Pairwise Away := by
      have step := row_step lt (rowSize narrow)
      cases h : P.bound with
      | none =>
        simp only [pieces,h,List.cons_append,List.nil_append,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Away,
          through_length,eight_length,row_length,List.length_append,List.length_cons,List.length_nil,four_length,distance_length]
        refine ⟨⟨?_,?_⟩,?_,by simp,.nil⟩ <;> omega
      | some s =>
        have := a4 s h
        simp only [pieces,h,List.cons_append,List.nil_append,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Away,
          through_length,late_length,eight_length,row_length,endbr_length,List.length_cons,List.length_nil]
        refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_,by simp,.nil⟩ <;> omega
    have front (x : Piece) (m : x ∈ starts P) : x = (P.got.offset.val,eight P.dynamic.val) ∨
        x = (P.code.offset.val,head P.code.address.val P.got.address.val [0x90,0x90,0x90,0x90]) := by simpa [starts] using m
    refine ⟨fun x m => ?_,List.pairwise_append.mpr ⟨?_,?_,fun x m y m' => ?_⟩⟩
    · rcases List.mem_append.mp m with m | m
      · rcases front x m with rfl | rfl <;> simp <;> omega
      · obtain ⟨i,lt,m⟩ := List.mem_flatMap.mp m
        exact inside i (List.mem_range.mp lt) x m
    · simp [starts,Away]; omega
    · refine List.pairwise_flatMap.mpr ⟨fun i m => own i (List.mem_range.mp m),?_⟩
      refine (List.pairwise_lt_range (n := n)).imp_of_mem fun {i j} _ m' lt x mx y my => cross i j lt (List.mem_range.mp m') x y mx my
    · obtain ⟨i,lt,m'⟩ := List.mem_flatMap.mp m'
      have lt := List.mem_range.mp lt
      have step := row_step lt (rowSize narrow)
      unfold Away
      rcases front x m with rfl | rfl <;> simp only [eight_length,head_length,List.length_cons,List.length_nil] <;>
        rcases places m' with ⟨a,b⟩ | ⟨s,h,a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> first | omega | (have := a4 _ h; omega)
  obtain ⟨has,len,_⟩ := has_all _ l all.1 all.2
  exact ⟨len,fun x m => has x (List.mem_append_left _ m),fun i lt x m => has x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,m⟩))⟩

/-- An entry without IBT has the code for the first call behind its jump. -/
theorem entry_tail (at_ slot i base : Nat) : (through [] at_ slot ([0x68] ++ four i ++ [0xe9] ++ distance (at_+16) base)).drop 6 = late [] (at_+6) i base [] := by
  unfold through late
  simp only [List.nil_append,List.length_nil,Nat.add_zero,List.append_nil]
  rfl

/-! ## The claim about whole links -/
open SystemLink.Meaning (Case)
open SystemLink.Stages (Code Reach lazily_exact)

/-- The first `n` bytes of a section are in memory as in the file. -/
def Mapped (c : Case) (s : plt.Section) (n : Nat) : Prop := ∀ k m, 0 < m → k+m ≤ n → c.near (s.address.val+k) m = some (s.offset.val+k)

/-- They are code that nothing changes. -/
def Fixed (c : Case) (s : plt.Section) (n : Nat) : Prop := ∀ k m, 0 < m → k+m ≤ n → c.constant (s.address.val+k) m 5 = true

/-- The file of the claim has the bytes `l`. -/
def Same (c : Case) (l : List Nat) : Prop := ∀ q (h : q < l.length), Relr.Elf.bytes c.bytes q = l[q]

theorem Has.front {l b b' : List Nat} {p : Nat} (h : Has l (p,b ++ b')) : Has l (p,b) := by
  refine has_iff.mpr fun q lt => ?_
  have lt : q < b.length := lt
  have := has_iff.mp h q (by simp only [List.length_append]; omega)
  simpa only [List.getElem?_append_left lt] using this

theorem code_of {c : Case} {l b : List Nat} {s : plt.Section} {n k : Nat} (same : Same c l) (mapped : Mapped c s n) (fixed : Fixed c s n) (upto : k+b.length ≤ n)
    (room : s.offset.val+n ≤ l.length) (has : Has l (s.offset.val+k,b)) : Code c (s.address.val+k) b := by
  refine ⟨⟨s.offset.val+k,fun j m some_ fits => ?_,fun j lt => ?_⟩,fun j m some_ fits => ?_⟩
  · rw [Nat.add_assoc,mapped _ _ some_ (by omega),Nat.add_assoc]
  · have := has_iff.mp has j lt
    simp only at this
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem lt] at this
    rw [same _ (by omega)]
    exact Option.some.inj this
  · rw [Nat.add_assoc]; exact fixed _ _ some_ (by omega)

theorem eight_value (n : Nat) (small : n < 2^64) : Relr.value (eight n) = n := by
  simp only [eight,List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,List.cons_append,Relr.value]
  omega

/-- The numbers of an ELF32 relocation are those of `rowBytes` if they fit. Bald tests this first (`narrow`). -/
theorem four_value (n : Nat) (small : n < 2^32) : Relr.value (four n) = n := by
  simp only [four,Relr.value]
  omega

theorem word_of {c : Case} {l : List Nat} {s : plt.Section} {n k v : Nat} (same : Same c l) (mapped : Mapped c s n) (upto : k+8 ≤ n)
    (room : s.offset.val+n ≤ l.length) (has : Has l (s.offset.val+k,eight v)) (small : v < 2^64) : c.number (s.address.val+k) 8 = some v := by
  unfold Case.number
  rw [mapped k 8 (by decide) upto,Option.map_some]
  refine congrArg some (Eq.trans ?_ (eight_value v small))
  unfold Relr.Elf.number Relr.Store.read
  refine congrArg _ (List.ext_getElem (by simp) fun j low _ => ?_)
  have lt : j < 8 := by simpa using low
  have := has_iff.mp has j (by simpa using lt)
  simp only at this
  rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by simpa using lt)] at this
  simp only [List.getElem_map,List.getElem_range]
  rw [same _ (by omega)]
  exact Option.some.inj this

/-- Where the program calls entry `i`. -/
def called (P : plt.Plt) (i : Nat) : Nat := match P.bound with
  | none => P.code.address.val+16+i*16
  | some s => s.address.val+i*16

/-- The word of entry `i`. -/
def word (P : plt.Plt) (i : Nat) : Nat := P.got.address.val+(3+i)*8

/-- Code of the section `s` reaches all words. Bald checks this (`check_x86_64_reach`). -/
def Reaches (P : plt.Plt) (n : Nat) (s : plt.Section) (size : Nat) : Prop :=
  s.address.val+size ≤ P.got.address.val+2^31 ∧ P.got.address.val+24+n*8 < s.address.val+2^31

/-- What the file and its loader do with the sections. -/
structure Loaded (c : Case) (P : plt.Plt) (n : Nat) (l : List Nat) : Prop where
  same : Same c l
  code : Mapped c P.code (16+n*16) ∧ Fixed c P.code (16+n*16) ∧ Reaches P n P.code (16+n*16)
  bound : ∀ s, P.bound = some s → Mapped c s (n*16) ∧ Fixed c s (n*16) ∧ Reaches P n s (n*16)
  got : Mapped c P.got (24+n*8)
  relocations : Mapped c P.relocations (n*24)
  few : 16+n*16 ≤ 2^31

theorem pieces_none {P : plt.Plt} (h : P.bound = none) (symbol i : Nat) :
    ((P.code.offset.val+(16+i*16),through [] (P.code.address.val+(16+i*16)) (word P i) ([0x68] ++ four i ++ [0xe9] ++ distance (P.code.address.val+(16+i*16)+16) P.code.address.val)) : Piece) ∈ pieces false P symbol i ∧
    ((P.got.offset.val+(3+i)*8,eight (P.code.address.val+(16+i*16)+6)) : Piece) ∈ pieces false P symbol i ∧
    ∃ rest, ((P.relocations.offset.val+i*24,eight (word P i) ++ rest) : Piece) ∈ pieces false P symbol i := by
  simp [pieces,h,word,rowBytes,rowSize,Nat.add_assoc]
  exact ⟨_,.inr (.inr rfl)⟩

theorem pieces_some {P : plt.Plt} {s : plt.Section} (h : P.bound = some s) (symbol i : Nat) :
    ((s.offset.val+i*16,through endbr (s.address.val+i*16) (word P i) [0x66,0x0f,0x1f,0x44,0,0]) : Piece) ∈ pieces false P symbol i ∧
    ((P.code.offset.val+(16+i*16),late endbr (P.code.address.val+(16+i*16)) i P.code.address.val [0x66,0x90]) : Piece) ∈ pieces false P symbol i ∧
    ((P.got.offset.val+(3+i)*8,eight (P.code.address.val+(16+i*16))) : Piece) ∈ pieces false P symbol i ∧
    ∃ rest, ((P.relocations.offset.val+i*24,eight (word P i) ++ rest) : Piece) ∈ pieces false P symbol i := by
  simp [pieces,h,word,rowBytes,rowSize,Nat.add_assoc]
  exact ⟨_,.inr (.inr (.inr rfl))⟩

/-- **The claim takes the code that the program calls for the entry of its word.** If the program can see the address in an output with IBT, the PLT has to be the one for IBT. -/
theorem called_exact {c : Case} {P : plt.Plt} {n : Nat} {l : List Nat} (fits : Fits false P n l.length) (loaded : Loaded c P n l) {symbol i : Nat} (lt : i < n) {seen : Bool}
    (has : ∀ x ∈ pieces false P symbol i, Has l x) (guarded : seen = true → SystemLink.features c.plan &&& 1 = 0 ∨ P.bound ≠ none)
    (filled : ((c.view.sites[word P i]?).any fun e => c.view.machine.request e.code == some .jump) = true → c.view.eager = true ∨ c.lazily (word P i) = true) :
    c.entry (called P i) seen = some (word P i) := by
  obtain ⟨_,_,⟨ca,co⟩,b_,⟨ga,go⟩,ro⟩ := fits
  have value : word P i = P.got.address.val+(3+i)*8 := rfl
  cases h : P.bound with
  | none =>
    obtain ⟨m,_,_⟩ := pieces_none h symbol i
    obtain ⟨mapped,fixed,low,high⟩ := loaded.code
    have code := code_of loaded.same mapped fixed (by simp; omega) (by omega) (has _ m)
    have at_ : called P i = P.code.address.val+(16+i*16) := by simp [called,h,Nat.add_assoc]
    rw [at_]
    exact SystemLink.Stages.entry_exact (.inl rfl) code ⟨by simp only [List.length_nil]; omega,by simp only [List.length_nil]; omega,by omega⟩ (fun s => (guarded s).imp_right fun x => absurd h x) filled
  | some s =>
    obtain ⟨m,_,_⟩ := pieces_some h symbol i
    obtain ⟨sa,so⟩ := b_ s h
    obtain ⟨mapped,fixed,low,high⟩ := loaded.bound s h
    have code := code_of loaded.same mapped fixed (by simp; omega) (by omega) (has _ m)
    have at_ : called P i = s.address.val+i*16 := by simp [called,h]
    rw [at_]
    exact SystemLink.Stages.entry_exact (.inr rfl) code ⟨by simp only [endbr_length]; omega,by simp only [endbr_length]; omega,by omega⟩ (fun _ => .inr rfl) filled

/-- **Before the first call each word leads to the loader**, which finds the number of its relocation there. -/
theorem waits {c : Case} {P : plt.Plt} {n : Nat} {l : List Nat} (fits : Fits false P n l.length) (loaded : Loaded c P n l) {symbol i : Nat} (lt : i < n)
    (has : ∀ x ∈ pieces false P symbol i, Has l x) (start : ∀ x ∈ starts P, Has l x) (empty : c.has (P.got.address.val+8) (List.replicate 16 0) = true)
    {s : Relr.Mapping.Segment} (own : s ∈ c.view.segments) (dynamic : s.kind = 2) (at_ : s.vaddr = P.dynamic.val) (got : c.view.tags.lookup 3 = some P.got.address.val)
    {sizes : Nat} (size : c.view.tags.lookup 2 = some sizes) (whole : n*24 ≤ sizes) (list : c.view.tags.lookup 23 = some P.relocations.address.val) :
    c.lazily (word P i) = true := by
  obtain ⟨few,_,⟨ca,co⟩,b_,⟨ga,go⟩,ro⟩ := fits
  simp only [rowSize] at ro
  obtain ⟨mapped,fixed,low,high⟩ := loaded.code
  have small := loaded.few
  have value : word P i = P.got.address.val+(3+i)*8 := rfl
  have first : c.number P.got.address.val 8 = some s.vaddr := by
    rw [at_]
    exact word_of (k := 0) loaded.same loaded.got (by omega) (by omega) (start _ (by simp [starts])) P.dynamic.hBounds
  have opening : Code c P.code.address.val (head P.code.address.val P.got.address.val [0x90,0x90,0x90,0x90]) :=
    code_of (k := 0) loaded.same mapped fixed (by simp) (by omega) (start _ (by simp [starts]))
  have second : Reach (P.code.address.val+6) (P.got.address.val+8) := ⟨by omega,by omega,by omega⟩
  have third : Reach (P.code.address.val+12) (P.got.address.val+16) := ⟨by omega,by omega,by omega⟩
  cases h : P.bound with
  | none =>
    obtain ⟨a,b,_,d⟩ := pieces_none h symbol i
    have code := code_of loaded.same mapped fixed (by simp; omega) (by omega) (has _ a)
    have tail : Code c (P.code.address.val+(16+i*16)+6) (late [] (P.code.address.val+(16+i*16)+6) i P.code.address.val []) := by
      rw [← entry_tail _ (word P i)]
      exact code.drop 6
    exact lazily_exact (.inl rfl) (word_of loaded.same loaded.got (by omega) (by omega) (has _ b) (by omega)) tail opening (by omega)
      ⟨by simp only [List.length_nil]; omega,by simp only [List.length_nil]; omega,by omega⟩ second third got empty own dynamic first size (by omega) list
      (by rw [Nat.mul_comm 24 i]; exact word_of loaded.same loaded.relocations (by omega) (by omega) (has _ d).front (by omega))
  | some s' =>
    obtain ⟨_,a,b,_,d⟩ := pieces_some h symbol i
    have code := code_of loaded.same mapped fixed (by simp; omega) (by omega) (has _ a)
    exact lazily_exact (.inr rfl) (word_of loaded.same loaded.got (by omega) (by omega) (has _ b) (by omega)) code opening (by omega)
      ⟨by simp only [endbr_length]; omega,by simp only [endbr_length]; omega,by omega⟩ second third got empty own dynamic first size (by omega) list
      (by rw [Nat.mul_comm 24 i]; exact word_of loaded.same loaded.relocations (by omega) (by omega) (has _ d).front (by omega))

/-- The conditions on the sections can hold together, for x86-64 and x32, with and without IBT: here they do for two entries in a file of 512 bytes. -/
theorem witness (narrow ibt : Bool) {l : List Nat} (size : l.length = 512) : ∃ P : plt.Plt, P.bound.isSome = ibt ∧ Fits narrow P 2 l.length ∧ Apart narrow P 2 ∧ Reaches P 2 P.code (16+2*16) ∧
    ∀ s, P.bound = some s → Reaches P 2 s (2*16) := by
  have r := (row_sizes narrow).2
  have a : (0x1000#u64 : Std.U64).val = 0x1000 := rfl
  have b : (0x1040#u64 : Std.U64).val = 0x1040 := rfl
  have c : (0x3000#u64 : Std.U64).val = 0x3000 := rfl
  have d : (0#usize : Std.Usize).val = 0 := by simp
  have e : (64#usize : Std.Usize).val = 64 := by simp
  have f : (128#usize : Std.Usize).val = 128 := by simp
  have g : (256#usize : Std.Usize).val = 256 := by simp
  refine ⟨⟨⟨0x1000#u64,0#usize⟩,if ibt then some ⟨0x1040#u64,64#usize⟩ else none,⟨0x3000#u64,128#usize⟩,⟨0x500#u64,256#usize⟩,0x2000#u64,true⟩,by cases ibt <;> rfl,?_,?_,?_,?_⟩
  · rw [size]
    refine ⟨by omega,by scalar_tac,?_,fun s h => ?_,?_,?_⟩
    · simp only [a,d]; omega
    · cases ibt <;> simp only [Bool.false_eq_true,reduceIte,reduceCtorEq,Option.some.injEq] at h
      subst h; simp only [b,e]; omega
    · simp only [c,f]; omega
    · simp only [g]; omega
  · refine ⟨?_,?_,?_,fun s h => ?_⟩
    · simp only [d,f]; omega
    · simp only [d,g]; omega
    · simp only [f,g]; omega
    cases ibt <;> simp only [Bool.false_eq_true,reduceIte,reduceCtorEq,Option.some.injEq] at h
    subst h; simp only [d,e,f,g]; omega
  · simp only [Reaches,a,c]; omega
  · intro s h
    cases ibt <;> simp only [Bool.false_eq_true,reduceIte,reduceCtorEq,Option.some.injEq] at h
    subst h; simp only [Reaches,b,c]; omega

/-! ## The dispatch of calls -/
open Relr.Dynamic.PltX86 (Bases Mir.header Mir.entry Mir.tailCode Mir.cold Mir.fields)

/-- The addresses for `DynPltX86`, whose theorems follow a call through these instructions. -/
def bases (P : plt.Plt) (s : Option plt.Section) : Bases := ⟨P.code.address.val,(s.getD P.code).address.val,P.got.address.val,P.relocations.address.val⟩

theorem octets_four (n : Nat) : Relr.octets 4 n = four n := by
  simp only [Relr.octets,four,Nat.div_div_eq_div_mul]

theorem four_disp (a b : Nat) : four (Relr.Dynamic.PltX86.disp a b) = distance b a := rfl

theorem info (symbol : Nat) : symbol <<< 32 ||| 7 = symbol*2^32+7 := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide),Nat.shiftLeft_eq]

/-- **The code, words and relocations are those of `DynPltX86`.** -/
theorem contract (P : plt.Plt) (symbol i : Nat) :
    pieces false P symbol i = (match P.bound with
      | none => [(P.code.offset.val+16+i*16,Mir.entry (bases P none) i false)]
      | some s => [(s.offset.val+i*16,Mir.entry (bases P (some s)) i true),(P.code.offset.val+16+i*16,Mir.tailCode (bases P (some s)) i)]) ++
      [(P.got.offset.val+(3+i)*8,eight (Mir.cold (bases P P.bound) i P.bound.isSome)),
        (P.relocations.offset.val+i*24,(Mir.fields (bases P P.bound) i symbol P.mark P.bound.isSome).flatMap eight)] := by
  have next : P.code.address.val+(1+i)*16 = P.code.address.val+16+i*16 := by omega
  cases h : P.bound with
  | none =>
    simp only [pieces,h,rowBytes,rowSize,bases,Mir.entry,Mir.cold,Mir.fields,octets_four,four_disp,next,Option.isSome_none]
    cases P.mark <;> simp [through,Relr.Dynamic.Emit.Mir.fields,info,next]
  | some s =>
    simp only [pieces,h,rowBytes,rowSize,bases,Mir.entry,Mir.tailCode,Mir.cold,Mir.fields,octets_four,four_disp,Option.isSome_some,Option.getD_some]
    cases P.mark <;> simp [through,late,endbr,info,Nat.add_assoc]

/-- So is the start of the PLT. -/
theorem contract_starts (P : plt.Plt) (ibt : Bool) :
    starts P = [(P.got.offset.val,eight P.dynamic.val),(P.code.offset.val,Mir.header (bases P P.bound) ibt)] := by
  cases ibt <;> simp [starts,head,bases,Mir.header,octets_four,four_disp]

#print axioms header_exact
#print axioms entry_exact
#print axioms bound_exact
#print axioms lazy_exact
#print axioms stores_slice
#print axioms round
#print axioms written
#print axioms present
#print axioms called_exact
#print axioms waits
#print axioms witness
#print axioms contract
#print axioms contract_starts
end PltWriter
