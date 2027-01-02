import ParseNames
import CrelReturns
open Aeneas Aeneas.Std Result ControlFlow ParseRun
namespace bald_input_parse.ShortTables
open bald_input_relocations bald_reloc_records
open bald_input_relocation_rows.short (ShortRows)
open bald_elf_crel (CrelTable CompactDecode)

/-- Decoding a short table publishes all its records at once. The fallbacks
leave every previously published range intact. -/
def Appended (v : ShortRows) (c : CrelTable) (o : Option Std.Usize) (w : ShortRows) : Prop :=
  match o with
  | none => w = v
  | some start => start.val = v.rows.val.length ∧ start.val < 2^24 ∧
      ∃ s ir buffer, CrelTable.compact c s = ok (.Ok (.Complete ir),buffer) ∧
        w.rows.val = v.rows.val ++ ir.rows.val

private theorem extended {v w : alloc.vec.Vec CompactRela} {s : Slice CompactRela}
    (ran : alloc.vec.Vec.extend_from_slice CompactRela.Insts.CoreCloneClone v s = ok w) :
    w.val = v.val ++ s.val := by
  by_cases room : v.val.length + s.val.length ≤ Usize.max
  · obtain ⟨y,h,eq⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec
      CompactRela.Insts.CoreCloneClone v s (fun _ _ => rfl) room)
    rw [ran] at h
    cases same h
    exact eq
  · unfold alloc.vec.Vec.extend_from_slice at ran
    rw [dite_eq_right room] at ran
    simp at ran

-- The checked translation uses a shift and the unchecked one lifts its wrapped value.
set_option linter.unusedSimpArgs false in
theorem append_spec {v n syms c size o w} (h : ShortRows.append v n syms c size = ok (o,w)) :
    Appended v c o w := by
  unfold ShortRows.append at h
  peel h with lim shift
  have cap : lim.val = 2^24 := by
    have large : 24 < UScalarTy.Usize.numBits := by
      change 24 < System.Platform.numBits
      rcases System.Platform.numBits_eq with h|h <;> omega
    let x := Std.Usize.wrapping_shl 1#usize (IScalar.hcast .U32 24#i32)
    have eq : 1#usize <<< 24#i32 = ok x := by
      rw [Straight.shl 1#usize 24#i32 ⟨by decide,large⟩]
      refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#usize : Std.Usize).bv.shiftLeft ?_))
      exact (Nat.mod_eq_of_lt large).symm
    simp only [eq,lift] at shift
    have result : x = lim := same shift
    rw [← result, ← same ((Straight.shl 1#usize 24#i32 ⟨by decide,large⟩).symm.trans eq)]
    change ((1#usize : Std.Usize).bv <<< 24).toNat = _
    rw [BitVec.toNat_shiftLeft,show (1#usize : Std.Usize).bv.toNat = 1 by change (1#usize : Std.Usize).val = 1; simp,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) large)
  obtain ⟨_,h⟩ | ⟨lt,h⟩ := tested h
  · cases same h; rfl
  peel h with mu _mu
  peel h with scratch _s
  obtain ⟨s,_⟩ := scratch
  dsimp only [Std.uncurry] at h
  peel h with count _count
  peel h with cut _cut
  obtain ⟨buf,_⟩ := cut
  dsimp only [Std.uncurry] at h
  peel h with branch br
  obtain ⟨cf,_⟩ := branch
  dsimp only [Std.uncurry] at h
  cases buf with
  | none =>
    cases same br
    peel h with absent none_
    cases same none_
    cases same h
    rfl
  | some buf =>
    cases same br
    peel h with out read
    obtain ⟨r,b⟩ := out
    dsimp only [Std.uncurry] at h
    peel h with so some_
    peel h with cf step
    cases r with
    | Err e =>
      cases same some_
      cases same step
      peel h with absent none_
      cases same none_
      cases same h
      rfl
    | Ok cd =>
      cases same some_
      cases same step
      cases cd with
      | NeedsFull => cases same h; rfl
      | Complete ir =>
        obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
        · cases same h; rfl
        obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
        · cases same h; rfl
        peel h with base reserved
        have eq : base = v.rows := by split at reserved <;> exact (same reserved).symm
        subst base
        peel h with next put
        cases same h
        have small : (alloc.vec.Vec.len v.rows).val < lim.val := by scalar_tac
        exact ⟨rfl,cap ▸ small,buf,ir,b,read,extended put⟩

#print axioms append_spec
def Decodes (data : Slice Std.U8) (t : bald_input_relocations.Table) (rows : Relocations) : Prop :=
  ∃ bytes c x buffer ir tail,
    bald_binary_read.slice_u64 data t.header.sh_offset t.header.sh_size = ok (some bytes) ∧
    CrelTable.parse bytes = ok (.Ok c) ∧ CrelTable.explicit c = ok (some x) ∧
    CrelTable.compact c buffer = ok (.Ok (.Complete ir),tail) ∧ rows = .Compact ir.rows

private theorem length_eq {bytes c count s ir buf}
    (parsed : CrelTable.parse bytes = ok (.Ok c)) (counted : CrelTable.count c = ok count)
    (read : CrelTable.compact c s = ok (.Ok (.Complete ir),buf)) :
    ir.rows.val.length = count.val := by
  have head := head_of parsed
  obtain ⟨_,small,header⟩ := bald_elf_crel.table_ok head
  obtain ⟨t,dec,_,_,pairs⟩ := bald_elf_crel.compact_ok head read
  obtain ⟨_,w,k,tag,len⟩ := bald_elf_crel.decode_counts dec
  cases Except.ok.inj (header.symm.trans tag)
  rw [pairs.length_eq,len,bald_elf_crel.sized small counted rfl]

/-- Every encoded range lies above the table indices of this file. -/
def Code (start n : Nat) (k : Std.U32) : Prop :=
  start < 2^24 ∧ 0 < n ∧ n < 256 ∧ k.val = n * 2^24 + start

private theorem packed (n start : Std.Usize) (pos : n ≠ 0#usize) (few : n.val < 256) (small : start.val < 2^24) :
    Code start.val n.val
      ((⟨(UScalar.cast .U32 n).bv <<< 24⟩ : Std.U32) ||| UScalar.cast .U32 start) := by
  refine ⟨small,by scalar_tac,few,?_⟩
  have x : (UScalar.cast .U32 n).bv.toNat = n.val := by
    change (UScalar.cast .U32 n).val = _
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change n.val < 2^32; omega)
  have y : (UScalar.cast .U32 start).bv.toNat = start.val := by
    change (UScalar.cast .U32 start).val = _
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change start.val < 2^32; omega)
  change (((UScalar.cast .U32 n).bv <<< 24) ||| (UScalar.cast .U32 start).bv).toNat = _
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,x,y,Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; change n.val * 2^24 < 2^32; omega),← Nat.shiftLeft_add_eq_or_of_lt small,Nat.shiftLeft_eq]

private theorem upper (x : Std.U32) : x <<< LENGTH_SHIFT = ok (⟨x.bv <<< 24⟩ : Std.U32) := by
  change UScalar.shiftLeft_UScalar _ _ = _
  simp [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,LENGTH_SHIFT]
private theorem hi (x : Std.U32) : Std.U32.wrapping_shl x LENGTH_SHIFT = (⟨x.bv <<< 24⟩ : Std.U32) := by
  simp [Std.U32.wrapping_shl,UScalar.wrapping_shl,LENGTH_SHIFT]

variable {σ : Type} [Foreign σ]

def Read (q : Inputs (σ := σ)) (t : bald_input_relocations.Table)
    (f : Found) (l : Later (σ := σ)) (o : Option Std.U32) (g : Found) (m : Later (σ := σ)) : Prop :=
  match o with
  | none => g = f ∧ m = l
  | some k =>
    l.ranges = true ∧ m.ranges = true ∧ m.lazy = l.lazy ∧ m.deferred = l.deferred ∧ g.stored = f.stored ∧
    g.allocated_ordered = f.allocated_ordered ∧ t.graph_source = true ∧
    ∃ rows, Decodes q.data t (.Compact rows) ∧ Code l.short.rows.val.length rows.val.length k ∧
      m.short.rows.val = l.short.rows.val ++ rows.val

set_option linter.unusedSimpArgs false in
theorem read_spec {q : Inputs (σ := σ)} {t f l o g m}
    (h : short.read q t f l = ok (o,g,m)) : Read q t f l o g m := by
  unfold short.read at h
  obtain ⟨ranges,h⟩ | ⟨_,h⟩ := tested h
  case inr => cases same h; exact ⟨rfl,rfl⟩
  obtain ⟨graph,h⟩ | ⟨_,h⟩ := tested h
  case inr => cases same h; exact ⟨rfl,rfl⟩
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · cases same h; exact ⟨rfl,rfl⟩
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · cases same h; exact ⟨rfl,rfl⟩
  peel h with b cut
  peel h with cf step
  cases b with
  | none =>
    cases same step; peel h with a left; cases same left; cases same h; exact ⟨rfl,rfl⟩
  | some bytes =>
    cases same step
    peel h with r parse
    peel h with b ok_
    peel h with cf step
    cases r with
    | Err e =>
      cases same ok_; cases same step; peel h with a left; cases same left; cases same h; exact ⟨rfl,rfl⟩
    | Ok c =>
      cases same ok_; cases same step
      peel h with n counted
      obtain ⟨_,h⟩ | ⟨pos,h⟩ := tested h
      · cases same h; exact ⟨rfl,rfl⟩
      peel h with max limit
      obtain ⟨_,h⟩ | ⟨le,h⟩ := tested h
      · cases same h; exact ⟨rfl,rfl⟩
      peel h with opt e
      obtain ⟨_,h⟩ | ⟨explicit_,h⟩ := tested h
      · cases same h; exact ⟨rfl,rfl⟩
      obtain ⟨x,rfl⟩ : ∃ x, opt = some x := by
        cases opt with
        | none => exact (explicit_ rfl).elim
        | some x => exact ⟨x,rfl⟩
      peel h with hint _hint
      peel h with cap _cap
      peel h with room _room
      peel h with p app
      obtain ⟨v,rows⟩ := p
      dsimp only [Std.uncurry] at h
      peel h with cf step
      have spec := append_spec app
      cases v with
      | none =>
        cases same step; peel h with a left; cases same left; cases same h
        change rows = l.short at spec
        subst rows
        exact ⟨rfl,rfl⟩
      | some start =>
        cases same step
        obtain ⟨prior,small,s,ir,buff,read,added⟩ := spec
        peel h with total _count
        peel h with width cast_
        cases same cast_
        peel h with high shift
        peel h with low cast_
        cases same cast_
        peel h with k key
        cases same key
        cases same h
        have few : n.val < 256 := by
          have last : max.val = 255 := by rw [← same limit]; simp [core.num.U8.MAX,U8.rMax]
          scalar_tac
        simp only [upper,hi,lift] at shift
        have top : (⟨(UScalar.cast .U32 n).bv <<< 24⟩ : Std.U32) = high := same shift
        subst high
        refine ⟨ranges,ranges,rfl,rfl,rfl,rfl,graph,ir.rows,⟨bytes,c,x,s,ir,buff,cut,parse,e,read,rfl⟩,?_,added⟩
        rw [length_eq parse counted read,← prior]
        exact packed n start pos few small

#print axioms read_spec

theorem first_range : FIRST_RANGE = ok (⟨(1#usize : Std.Usize).bv <<< 24⟩ : Std.Usize) ∧
    (⟨(1#usize : Std.Usize).bv <<< 24⟩ : Std.Usize).val = 2^24 := by
  have large : 24 < UScalarTy.Usize.numBits := by
    change 24 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h|h <;> omega
  constructor
  · unfold FIRST_RANGE
    change UScalar.shiftLeft_UScalar _ _ = _
    simp [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,LENGTH_SHIFT]
    exact large
  · change ((1#usize : Std.Usize).bv <<< 24).toNat = _
    rw [BitVec.toNat_shiftLeft,show (1#usize : Std.Usize).bv.toNat = 1 by change (1#usize : Std.Usize).val = 1; simp,Nat.shiftLeft_eq,one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) large)

private theorem mask_ok (x : Std.Usize) (bits : x.val = 2^24) : ∃ mask : Std.Usize, mask.val = 2^24 - 1 ∧
    x - 1#usize = ok mask ∧
    Std.Usize.wrapping_sub x 1#usize = mask := by
  obtain ⟨c,run,is⟩ := Straight.result (UScalar.sub_spec (x := x) (y := 1#usize) (by scalar_tac))
  have eq : c.val = 2^24 - 1 := by rw [is.1,bits];rfl
  refine ⟨c,eq,run,UScalar.eq_of_val_eq ?_⟩
  rw [Std.Usize.wrapping_sub_val_eq,bits,eq]
  have lt : 2^24 < UScalar.size .Usize := by
    rw [← bits];simpa [UScalar.size_def] using x.hBounds
  rw [show (1#usize : Std.Usize).val = 1 from rfl,
    show 2^24 + (UScalar.size .Usize - 1) = (2^24-1)+UScalar.size .Usize by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem sum_ok {i j : Std.Usize} (room : i.val + j.val ≤ UScalar.max .Usize) :
    ∃ k : Std.Usize, k.val = i.val + j.val ∧ i + j = ok k ∧ Std.Usize.wrapping_add i j = k := by
  obtain ⟨k,run,is⟩ := Straight.result (UScalar.add_spec (x := i) (y := j) room)
  refine ⟨k,is,run,UScalar.eq_of_val_eq ?_⟩
  rw [Std.Usize.wrapping_add_val_eq,← is]
  exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using k.hBounds)

private theorem lower (x : Std.U32) : x >>> LENGTH_SHIFT = ok (⟨x.bv >>> 24⟩ : Std.U32) := by
  change UScalar.shiftRight_UScalar _ _ = _
  simp [UScalar.shiftRight_UScalar,UScalar.shiftRight,LENGTH_SHIFT]

private theorem lo (x : Std.U32) : Std.U32.wrapping_shr x LENGTH_SHIFT = (⟨x.bv >>> 24⟩ : Std.U32) := by
  simp [Std.U32.wrapping_shr,UScalar.wrapping_shr,LENGTH_SHIFT]

private theorem exactSlice {T : Type} {s block : Slice T} {a b : List T} {i j : Std.Usize}
    (all : s.val = a ++ block.val ++ b)
    (start : i.val = a.length) (stop : j.val = a.length + block.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s
      {start := i, «end» := j} = ok block := by
  change core.slice.index.SliceIndexRangeUsizeSlice.index _ _ = _
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  simp only [UScalar.le_equiv,Slice.length,start,stop,all,List.length_append,Nat.le_add_right,
    and_self,↓reduceIte]
  apply congrArg ok
  apply Slice.ext
  simp [List.slice,List.append_assoc]

/-- The arithmetic in the slot reader is total for every bit pattern. In
particular, the slice bounds are the same in both arithmetic modes. -/
theorem split_slot (v : Std.U32) :
    ∃ (m k : Std.Usize),
      (⟨(1#usize : Std.Usize).bv <<< 24⟩ : Std.Usize) - 1#usize = ok m ∧
      Std.Usize.wrapping_sub ⟨(1#usize : Std.Usize).bv <<< 24⟩ 1#usize = m ∧
      v >>> LENGTH_SHIFT = ok (⟨v.bv >>> 24⟩ : Std.U32) ∧
      Std.U32.wrapping_shr v LENGTH_SHIFT = (⟨v.bv >>> 24⟩ : Std.U32) ∧
      (UScalar.cast .Usize v &&& m) + (UScalar.cast .Usize (⟨v.bv >>> 24⟩ : Std.U32)) = ok k ∧
      Std.Usize.wrapping_add (UScalar.cast .Usize v &&& m) (UScalar.cast .Usize (⟨v.bv >>> 24⟩ : Std.U32)) = k ∧
      (UScalar.cast .Usize v &&& m).val = v.val % 2^24 ∧
      k.val = v.val % 2^24 + v.val / 2^24 := by
  obtain ⟨m,val,sub,wrap⟩ := mask_ok _ first_range.2
  have start : (UScalar.cast .Usize v &&& m).val = v.val % 2^24 := by
    rw [UScalar.val_and,val,Nat.and_two_pow_sub_one_eq_mod]
    simp
  have n : (UScalar.cast .Usize (⟨v.bv >>> 24⟩ : Std.U32)).val = v.val / 2^24 := by
    have eq : (⟨v.bv >>> 24⟩ : Std.U32).val = v.val / 2^24 := by
      change (v.bv >>> 24).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      rfl
    simpa using eq
  have cap : (UScalar.cast .Usize v &&& m).val +
      (UScalar.cast .Usize (⟨v.bv >>> 24⟩ : Std.U32)).val ≤ UScalar.max .Usize := by
    rw [start,n]
    have up : v.val < 2^32 := v.hBounds
    have room : 2^24 + 256 ≤ UScalar.max .Usize := by scalar_tac
    omega
  obtain ⟨k,stop,add,sum⟩ := sum_ok cap
  rw [start,n] at stop
  exact ⟨m,k,sub,wrap,lower v,lo v,add,sum,start,stop⟩

set_option linter.unusedSimpArgs false in
/-- Each packed value recovers the exact list segment, even if later
tables appended additional rows to the same buffer. -/
theorem interval_ok {v : Std.U32} {s block : Slice CompactRela} {a b : List CompactRela}
    (code : Code a.length block.val.length v) (all : s.val = a ++ block.val ++ b)
    {t : RelaTables} {section_ : Std.Usize}
    (at_ : t.slots.val[section_.val]? = some v) (big : t.tables.val.length < v.val) (eq : t.compact = s) :
    t.get section_ = ok (.Compact block) := by
  have lookup : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) t.slots section_ = ok (some v) :=
    congrArg ok at_
  have ne : v ≠ 0#u32 := fun e => by rw [e] at big; simp at big
  have large : ¬ (UScalar.cast .Usize v : Std.Usize) ≤ t.tables.len := by
    rw [UScalar.le_equiv,Slice.len_val,show (UScalar.cast .Usize v).val = v.val by simp]
    exact Nat.not_le.mpr big
  unfold RelaTables.get
  refine bind_ok.mpr ⟨_,lookup,bind_ok.mpr ⟨some v,rfl,bind_ok.mpr ⟨v,rfl,?_⟩⟩⟩
  dsimp only
  rw [ite_eq_right ne]
  refine bind_ok.mpr ⟨UScalar.cast .Usize v,rfl,?_⟩
  rw [ite_eq_right large,eq]
  obtain ⟨m,k,sub,wrap,shr,wrapped,add,sum,start,stop⟩ := split_slot v
  obtain ⟨lt,_,_,code⟩ := code
  have off : v.val % 2^24 = a.length := by omega
  have len : v.val / 2^24 = block.val.length := by omega
  rw [off] at start
  rw [off,len] at stop
  have slice_ := exactSlice all start stop
  simp only [first_range.1,sub,wrap,shr,wrapped,lift,add,sum,slice_,Std.bind_ok]


#print axioms split_slot
#print axioms interval_ok

end bald_input_parse.ShortTables
