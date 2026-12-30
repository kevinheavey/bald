import GnuPropertyMetadata
import LinkFields
import LoopRounds
import SystemLinkInput

/-! Bald reads from the notes of an input what the Lean linker reads: which processor features, such as IBT, its code supports.
A section can hold several notes, and each a list of properties. -/
-- Some steps are only needed with overflow checks, or only without.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_gnu_property_metadata
open bald_elf_property_read bald_binary_read
namespace PropertyRead

abbrev Bytes := List Std.U8

/-- The four bytes at `p` as a number. -/
def word (d : Bytes) (p : Nat) : Nat := Stub.unsigned (Stub.field d p 4)

/-- Names, descriptors and properties are padded to 8 bytes in a 64-bit object. -/
def up (n : Nat) : Nat := (n+7)/8*8

/-- The properties from `q` to `stop`: each has a type, a size that is right for it, and its bytes. -/
inductive Properties (d : Bytes) (Valid : Std.U32 → Std.U32 → Prop) (stop : Nat) : Nat → List (Std.U32 × Bytes) → Prop where
  | done : Properties d Valid stop stop []
  | item {q : Nat} {k n : Std.U32} {xs} (kind : word d q = k.val) (size : word d (q+4) = n.val) (valid : Valid k n)
      (room : q+8+up n.val ≤ stop) (rest : Properties d Valid stop (q+8+up n.val) xs) :
      Properties d Valid stop q ((k,Stub.field d (q+8) n.val) :: xs)

/-- A note of type 5 with the owner "GNU" is at `p`. -/
structure Own (d : Bytes) (p : Nat) : Prop where
  room : p+16 ≤ d.length
  names : word d p = 4
  kind : word d (p+8) = 5
  owner : word d (p+12) = 0x554e47

/-- The section is a sequence of notes, as every compiler and linker writes it. Notes of others are allowed. -/
inductive Notes (d : Bytes) (Valid : Std.U32 → Std.U32 → Prop) : Nat → List (Std.U32 × Bytes) → Prop where
  | done {p} (stop : d.length < p+12) : Notes d Valid p []
  | other {p xs} (room : p+12 ≤ d.length) (no : ¬Own d p) (rest : Notes d Valid (p+up (12+word d p)+up (word d (p+4))) xs) : Notes d Valid p xs
  | own {p xs ys} (own : Own d p) (some_ : 8 ≤ word d (p+4)) (whole : word d (p+4) % 8 = 0) (room : p+16+word d (p+4) ≤ d.length)
      (props : Properties d Valid (p+16+word d (p+4)) (p+16) xs) (rest : Notes d Valid (p+16+word d (p+4)) ys) : Notes d Valid p (xs++ys)

/-! ## Numbers in the section -/

theorem unsigned_lt (l : Bytes) : Stub.unsigned l < 256^l.length := by
  induction l with
  | nil => simp [Stub.unsigned]
  | cons b l ih =>
    have : b.val < 256 := b.hBounds
    rw [Stub.unsigned,List.length_cons,Nat.pow_succ]; omega

theorem unsigned_inj {a b : Bytes} (size : a.length = b.length) (h : Stub.unsigned a = Stub.unsigned b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp size.symm).symm
  | cons x a ih =>
    cases b with
    | nil => cases size
    | cons y b =>
      have : x.val < 256 := x.hBounds
      have : y.val < 256 := y.hBounds
      simp only [Stub.unsigned] at h
      have first : x = y := UScalar.eq_of_val_eq (by omega)
      have rest : a = b := ih (by simpa using size) (by omega)
      rw [first,rest]

theorem word_lt (d : Bytes) (p : Nat) : word d p < 2^32 :=
  Nat.lt_of_lt_of_le (unsigned_lt _) (Nat.pow_le_pow_right (by decide) (by simp [Stub.field]) : _ ≤ 256^4)

theorem field_length {d : Bytes} {p n : Nat} (h : p+n ≤ d.length) : (Stub.field d p n).length = n := by simp [Stub.field]; omega

theorem field_cut (d : Bytes) (stop q j n : Nat) (h : q+j+n ≤ stop) : Stub.field ((d.take stop).drop q) j n = Stub.field d (q+j) n := by
  simp only [Stub.field,List.drop_drop,List.drop_take,List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem read32 (s : Slice Std.U8) (k : Std.Usize) : (s.val.length < k.val+4 → endian.Endian.read32 .Little s k = ok none) ∧
    (k.val+4 ≤ s.val.length → ∃ v, endian.Endian.read32 .Little s k = ok (some v) ∧ v.val = word s.val k.val) := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  have sum := Std.Usize.checked_add_bv_spec k 4#usize
  have four : (4#usize : Std.Usize).val = 4 := rfl
  simp only [endian.Endian.read32,endian.Endian.read,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,lift,bind_ok]
  cases e : Std.Usize.checked_add k 4#usize with
  | none =>
    rw [e] at sum
    have : Std.Usize.max < k.val+4 := by simpa [four] using sum
    exact ⟨fun _ => by simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual],fun h => by omega⟩
  | some m =>
    rw [e] at sum
    have is : m.val = k.val+4 := by have := sum.2.1; rwa [four] at this
    constructor
    · intro short
      have outside : ¬(k ≤ m ∧ m ≤ s.length) := by rintro ⟨_,h⟩; have : m.val ≤ s.val.length := h; omega
      simp only [core.option.Try.branch,bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,outside,ite_false,
        core.option.FromResidual.from_residual]
    · intro fits
      obtain ⟨t,cut,part⟩ : ∃ t, core.slice.index.SliceIndexRangeUsizeSlice.get {start := k, «end» := m} s = ok (some t) ∧
          t.val = Stub.field s.val k.val 4 := by
        have inside : k ≤ m ∧ m ≤ s.length := ⟨by scalar_tac,by change m.val ≤ s.val.length; omega⟩
        refine ⟨.from (s.val.slice k.val m.val) (by scalar_tac),?_,by simp [List.slice,Stub.field,is]⟩
        simp only [core.slice.index.SliceIndexRangeUsizeSlice.get,inside,and_self,ite_true]
      obtain ⟨a,copy,same⟩ := Stub.array (n := 4#usize) t (by rw [part,field_length fits]; rfl)
      refine ⟨core.num.U32.from_le_bytes a,?_,by rw [Stub.word32,same,part]; rfl⟩
      simp only [core.option.Try.branch,bind_ok,core.slice.Slice.get,cut,core.convert.TryInto.Blanket.try_into,copy,
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError,core.result.Result.ok,
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.from_bytes]

/-! ## The properties of one note -/

/-- What Bald keeps of a property. -/
def plain (x : Std.U32 × Slice Std.U8) : Std.U32 × Bytes := (x.1,x.2.val)

theorem size_of {x : Nat} (h : x ≤ Std.Usize.max) : ∃ u : Std.Usize, u.val = x := by
  have h : x < 2^UScalarTy.Usize.numBits := by scalar_tac
  exact ⟨UScalar.ofNatCore x h,UScalar.ofNatCore_val_eq h⟩

theorem rounds (x d n : Std.Usize) (eight : d.val = 8) (is : n.val = up x.val) :
    core.num.Usize.next_multiple_of x d = ok n ∧ Usize.checked_next_multiple_of x d = some n := by
  have round : UScalar.roundUp x.val d.val = up x.val := by rw [UScalar.roundUp,eight,up]; omega
  have fits : UScalar.roundUp x.val d.val < 2^UScalarTy.Usize.numBits := by
    rw [round,← is]; exact n.hBounds
  have same : (UScalar.ofNatCore _ fits : Std.Usize) = n := UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq,round,is])
  have go : UScalar.checked_next_multiple_of x d = some n := by
    rw [UScalar.checked_next_multiple_of,ite_eq_right (by omega),dite_eq_left fits,same]
  exact ⟨by rw [core.num.Usize.next_multiple_of,UScalar.next_multiple_of,go],go⟩

variable {T : Type} {f : core.ops.function.Fn T (Std.U32 × Std.U32) Bool} {t : T} {Valid : Std.U32 → Std.U32 → Prop}

theorem properties {d : Bytes} {stop : Nat} (inside : stop ≤ d.length) (small : d.length+8 ≤ Std.Usize.max)
    (sizes : ∀ k n, Valid k n → f.call t (k,n) = ok true) {q : Nat} {xs} (h : Properties d Valid stop q xs)
    (note next : Std.Usize) (descsz ntype : Std.U32) :
    ∀ (props : alloc.vec.Vec (Std.U32 × Slice Std.U8)) (rest : Slice Std.U8), rest.val = (d.take stop).drop q → props.val.length*8 ≤ q →
      ∃ ps, read_checked_loop0_loop0 f t .Little props 8#usize note descsz ntype next rest = ok (ps,next,none) ∧
        ps.val.map plain = props.val.map plain ++ xs ∧ ps.val.length*8 ≤ stop := by
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  induction h with
  | done =>
    intro props rest is few
    refine ⟨props,LoopRounds.last ?_,by simp,few⟩
    have : rest.val = [] := by rw [is]; simp
    simp [read_checked_loop0_loop0.body,core.slice.Slice.is_empty,Slice.len,this]
  | @item q k n xs kind size valid room _ ih =>
    intro props rest is few
    have long : rest.val.length = stop-q := by rw [is]; simp; omega
    have padded : n.val ≤ up n.val := by unfold up; omega
    obtain ⟨k',r1,v1⟩ := (read32 rest 0#usize).2 (by omega)
    obtain ⟨n',r2,v2⟩ := (read32 rest 4#usize).2 (by omega)
    rw [is,word,field_cut _ _ _ _ _ (by omega)] at v1 v2
    obtain rfl : k' = k := UScalar.eq_of_val_eq (by rw [v1,← kind]; rfl)
    obtain rfl : n' = n := UScalar.eq_of_val_eq (by rw [v2,← size]; rfl)
    obtain ⟨payload,r3,v3⟩ := Stub.tail rest 8#usize (by omega)
    have cast : (UScalar.cast .Usize n' : Std.Usize).val = n'.val := by simp
    have left : payload.val.length = stop-q-8 := by rw [v3,List.length_drop,long,eight]
    obtain ⟨value,r4,v4⟩ := Stub.head payload (UScalar.cast .Usize n') (by omega)
    obtain ⟨more,r5,v5⟩ := Straight.result (alloc.vec.Vec.push_spec props (k',value) (by omega))
    have bound : n'.val < 2^32 := n'.hBounds
    obtain ⟨pad,vpad⟩ := size_of (x := up n'.val) (by omega)
    have r6 := (rounds (UScalar.cast .Usize n') 8#usize pad rfl (by rw [vpad,cast])).1
    obtain ⟨after,r7,v7⟩ : ∃ after, core.slice.index.SliceIndexRangeFromUsizeSlice.get {start := pad} payload = ok (some after) ∧
        after.val = payload.val.drop pad.val := by
      refine ⟨payload.drop pad,?_,by simp⟩
      have : pad ≤ payload.length := by change pad.val ≤ payload.val.length; omega
      simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.get,this,ite_true]
    have small_ : ¬(UScalar.cast .Usize n' : Std.Usize) > Slice.len payload := by
      intro big
      have : (Slice.len payload).val < (UScalar.cast .Usize n' : Std.Usize).val := big
      have e : (Slice.len payload).val = payload.val.length := Slice.len_val payload
      omega
    obtain ⟨ps,run,all,size_⟩ := ih more after (by
        rw [v7,v3,is,List.drop_drop,List.drop_drop,vpad,eight]; congr 1; omega) (by rw [v5]; simp; omega)
    refine ⟨ps,(LoopRounds.more ?_).trans run,?_,size_⟩
    · have some_ : core.slice.Slice.is_empty rest = ok false := by
        have : rest.val.length ≠ 0 := by omega
        simp [core.slice.Slice.is_empty,Slice.len,this]
      simp only [read_checked_loop0_loop0.body,some_,r1,r2,bind_ok,Bool.false_eq_true,ite_false,core.slice.index.Slice.index,r3,lift,small_,
        sizes _ _ valid,ite_true,r4,r5,r6,core.slice.Slice.get,r7,core.option.Option.unwrap_or_default]
    · rw [all,v5,List.map_append,List.append_assoc]
      have : value.val = Stub.field d (q+8) n'.val := by
        rw [v4,v3,is,← field_cut d stop q 8 n'.val (by omega),cast]; rfl
      simp [plain,this]

/-! ## The notes of a section -/

theorem length_eq (d : Slice Std.U8) : (Slice.len d).val = d.val.length := Slice.len_val d

theorem saturates (x y : Std.Usize) : (core.num.Usize.saturating_add x y).val = min (x.val+y.val) Std.Usize.max := by
  have top := UScalar.max_def (ty := .Usize)
  have pos : 0 < 2^UScalarTy.Usize.numBits := by simp
  have : (core.num.Usize.saturating_add x y).val = (BitVec.ofNat UScalarTy.Usize.numBits (min (UScalar.max .Usize) (x.val+y.val))).toNat := rfl
  rw [this,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.min_comm]
  rw [show UScalar.max .Usize = Std.Usize.max by scalar_tac]

theorem up_eight {x : Nat} (h : x % 8 = 0) : up x = x := by unfold up; omega

theorem up_add {p x : Nat} (h : p % 8 = 0) : up (p+x) = p+up x := by unfold up; omega

/-- Where the padding after a name or a descriptor ends. -/
theorem framed (start : Std.Usize) (size : Std.U32) (room : up (start.val+size.val) ≤ Std.Usize.max) : ∃ r,
    read_checked.closure_1.Insts.CoreOpsFunctionFnPairUsizeU32OptionUsize.call f 8#usize (start,size) = ok (some r) ∧ r.val = up (start.val+size.val) := by
  have cast : (UScalar.cast .Usize size : Std.Usize).val = size.val := by simp
  have sum := Std.Usize.checked_add_bv_spec start (UScalar.cast .Usize size)
  have least : start.val+size.val ≤ up (start.val+size.val) := by unfold up; omega
  cases e : Std.Usize.checked_add start (UScalar.cast .Usize size) with
  | none => rw [e] at sum; have : Std.Usize.max < _ := sum; omega
  | some m =>
    rw [e] at sum
    have is : m.val = start.val+size.val := by rw [← cast]; exact sum.2.1
    obtain ⟨r,vr⟩ := size_of (x := up m.val) (by rw [is]; exact room)
    refine ⟨r,?_,by rw [vr,is]⟩
    unfold read_checked.closure_1.Insts.CoreOpsFunctionFnPairUsizeU32OptionUsize.call
    simp only [uncurry_apply_pair,lift,bind_ok,e,core.option.Try.branch,
      (rounds m 8#usize r rfl vr).2]

/-- A note that ends beyond every address has no end for Bald. -/
theorem endless (start : Std.Usize) (size : Std.U32) (far : Std.Usize.max < up (start.val+size.val)) :
    read_checked.closure_1.Insts.CoreOpsFunctionFnPairUsizeU32OptionUsize.call f 8#usize (start,size) = ok none := by
  have cast : (UScalar.cast .Usize size : Std.Usize).val = size.val := by simp
  have sum := Std.Usize.checked_add_bv_spec start (UScalar.cast .Usize size)
  unfold read_checked.closure_1.Insts.CoreOpsFunctionFnPairUsizeU32OptionUsize.call
  cases e : Std.Usize.checked_add start (UScalar.cast .Usize size) with
  | none => simp only [uncurry_apply_pair,lift,bind_ok,e,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some m =>
    rw [e] at sum
    have is : m.val = start.val+size.val := by rw [← cast]; exact sum.2.1
    have eight : (8#usize : Std.Usize).val = 8 := rfl
    have over : ¬UScalar.roundUp m.val (8#usize : Std.Usize).val < 2^UScalarTy.Usize.numBits := by
      rw [show UScalar.roundUp m.val (8#usize : Std.Usize).val = up m.val by rw [UScalar.roundUp,eight,up]; omega,is]
      scalar_tac
    have none_ : Usize.checked_next_multiple_of m 8#usize = none := by
      rw [Usize.checked_next_multiple_of,UScalar.checked_next_multiple_of,ite_eq_right (by decide),dite_eq_right over]
    simp only [uncurry_apply_pair,lift,bind_ok,e,core.option.Try.branch,none_]

theorem Notes.past {d : Bytes} {p : Nat} {xs} (h : Notes d Valid p xs) (far : d.length < p+12) : xs = [] := by
  cases h with
  | done => rfl
  | other room => omega
  | own own => exact absurd own.room (by omega)

theorem cut_out (data : Slice Std.U8) (a b : Std.Usize) (le : a.val ≤ b.val) (h : b.val ≤ data.val.length) : ∃ t,
    core.slice.index.SliceIndexRangeUsizeSlice.get {start := a, «end» := b} data = ok (some t) ∧ t.val = (data.val.take b.val).drop a.val := by
  have inside : a ≤ b ∧ b ≤ data.length := ⟨by scalar_tac,h⟩
  refine ⟨.from (data.val.slice a.val b.val) (by scalar_tac),?_,by simp [List.slice,List.drop_take]⟩
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get,inside,and_self,ite_true]

/-- Whether the owner is "GNU". -/
theorem owner (data : Slice Std.U8) (a b : Std.Usize) (order : b.val = a.val+4) : ∃ o,
    core.slice.index.SliceIndexRangeUsizeSlice.get {start := a, «end» := b} data = ok o ∧
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)))
      o (some (Array.to_slice (Array.make 4#usize [71#u8,78#u8,85#u8,0#u8]))) =
      ok (decide ¬(b.val ≤ data.val.length ∧ word data.val a.val = 0x554e47)) := by
  by_cases fits : b.val ≤ data.val.length
  · have inside : a ≤ b ∧ b ≤ data.length := ⟨by scalar_tac,fits⟩
    let t : Slice Std.U8 := .from (data.val.slice a.val b.val) (by scalar_tac)
    have part : t.val = Stub.field data.val a.val 4 := by simp [t,List.slice,Stub.field,order]
    refine ⟨some t,by simp only [core.slice.index.SliceIndexRangeUsizeSlice.get,inside,and_self,ite_true]; rfl,?_⟩
    have gnu : (Array.to_slice (Array.make 4#usize [71#u8,78#u8,85#u8,0#u8])).val = [71#u8,78#u8,85#u8,0#u8] := by simp [Array.to_slice,Array.make]
    have same : t.val = [71#u8,78#u8,85#u8,0#u8] ↔ word data.val a.val = 0x554e47 := by
      rw [part,word]
      exact ⟨fun h => by rw [h]; rfl,fun h => unsigned_inj (field_length (by omega)) (h.trans rfl)⟩
    have same : (t.val.map UScalar.val == [71#u8,78#u8,85#u8,0#u8].map UScalar.val) = decide (word data.val a.val = 0x554e47) := by
      exact Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (same.mp (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) (beq_iff_eq.mp h))),
        fun h => beq_iff_eq.mpr (congrArg _ (same.mpr (of_decide_eq_true h)))⟩
    simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,core.cmp.impls.PartialEqShared.eq,
      core.slice.cmp.PartialEqSlice.eq_u8,gnu,bind_ok,fits,true_and,same]
    simp
  · have outside : ¬(a ≤ b ∧ b ≤ data.length) := by rintro ⟨_,h⟩; exact fits h
    refine ⟨none,by simp only [core.slice.index.SliceIndexRangeUsizeSlice.get,outside,ite_false],?_⟩
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,fits]

theorem gnu_reader : Reader.Insts.CoreCmpPartialEqReader.eq .Gnu .LldObject = ok false := by
  simp [Reader.Insts.CoreCmpPartialEqReader.eq,Discriminant.read_discriminant,Reader.read_discriminant]

theorem notes {data : Slice Std.U8} (small : data.val.length+16 ≤ Std.Usize.max) (sizes : ∀ k n, Valid k n → f.call t (k,n) = ok true)
    {p : Nat} {xs} (h : Notes data.val Valid p xs) :
    p % 8 = 0 → ∀ (props : alloc.vec.Vec (Std.U32 × Slice Std.U8)) (note : Std.Usize), note.val = p → props.val.length*8 ≤ p →
      ∃ ps b, read_checked_loop0 f data .Gnu t .Little props 8#usize 8#usize note = ok (ps,b,none) ∧ ps.val.map plain = props.val.map plain ++ xs := by
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have s4 := fun x => saturates x 4#usize
  have s8 := fun x => saturates x 8#usize
  -- What the head of a note says.
  have head : ∀ note : Std.Usize, note.val % 8 = 0 → note.val+12 ≤ data.val.length → ∃ (n s k : Std.U32) (title : Std.Usize),
      endian.Endian.read32 .Little data note = ok (some n) ∧ endian.Endian.read32 .Little data (core.num.Usize.saturating_add note 4#usize) = ok (some s) ∧
      endian.Endian.read32 .Little data (core.num.Usize.saturating_add note 8#usize) = ok (some k) ∧
      n.val = word data.val note.val ∧ s.val = word data.val (note.val+4) ∧ k.val = word data.val (note.val+8) ∧
      note + 12#usize = ok title ∧ Std.Usize.wrapping_add note 12#usize = title ∧ title.val = note.val+12 := by
    intro note whole room
    obtain ⟨n,r1,v1⟩ := (read32 data note).2 (by omega)
    obtain ⟨s,r2,v2⟩ := (read32 data (core.num.Usize.saturating_add note 4#usize)).2 (by rw [s4]; omega)
    obtain ⟨k,r3,v3⟩ := (read32 data (core.num.Usize.saturating_add note 8#usize)).2 (by rw [s8]; omega)
    obtain ⟨title,r4,r4',v4⟩ := Straight.plusSize note 12#usize (by change note.val+12 ≤ _; omega)
    refine ⟨n,s,k,title,r1,r2,r3,v1,?_,?_,r4,r4',v4⟩
    · rw [v2,s4,four,Nat.min_eq_left (by omega)]
    · rw [v3,s8,eight,Nat.min_eq_left (by omega)]
  -- Where it ends, if there is such an address.
  have finish : ∀ (note title : Std.Usize) (n s : Std.U32), note.val % 8 = 0 → title.val = note.val+12 →
      note.val+up (12+n.val)+up s.val ≤ Std.Usize.max → ∃ body next : Std.Usize,
      read_checked.closure_1.Insts.CoreOpsFunctionFnPairUsizeU32OptionUsize.call f 8#usize (title,n) = ok (some body) ∧ body.val = note.val+up (12+n.val) ∧
      read_checked.closure_1.Insts.CoreOpsFunctionFnPairUsizeU32OptionUsize.call f 8#usize (body,s) = ok (some next) ∧
      next.val = note.val+up (12+n.val)+up s.val := by
    intro note title n s whole is room
    have one : up (title.val+n.val) = note.val+up (12+n.val) := by rw [is,Nat.add_assoc,up_add whole]
    obtain ⟨body,r5,v5⟩ := framed (f := f) title n (by omega)
    have two : up (body.val+s.val) = body.val+up s.val := up_add (by rw [v5]; unfold up; omega)
    obtain ⟨next,r6,v6⟩ := framed (f := f) body s (by omega)
    exact ⟨body,next,r5,by omega,r6,by omega⟩
  induction h with
  | @done p stop =>
    intro _ props note at_ _
    have last := (read32 data (core.num.Usize.saturating_add note 8#usize)).1 (by rw [s8]; omega)
    have any (x : Std.Usize) : ∃ o, endian.Endian.read32 .Little data x = ok o := by
      by_cases h : data.val.length < x.val+4
      · exact ⟨_,(read32 data x).1 h⟩
      · obtain ⟨v,r,_⟩ := (read32 data x).2 (by omega); exact ⟨_,r⟩
    obtain ⟨o,r1⟩ := any note
    obtain ⟨o',r2⟩ := any (core.num.Usize.saturating_add note 4#usize)
    refine ⟨props,false,LoopRounds.last ?_,by simp⟩
    simp only [read_checked_loop0.body,uncurry_apply_pair,bne_self_eq_false,bne_iff_ne,r1,r2,last,lift,bind_ok,gnu_reader]
    cases o <;> cases o' <;> rfl
  | @other p xs room no rest ih =>
    intro whole props note at_ few
    subst at_
    obtain ⟨n,s,k,title,r1,r2,r3,v1,v2,v3,r4,r4',v4⟩ := head note whole room
    by_cases far : Std.Usize.max < note.val+up (12+n.val)+up s.val
    · -- No section goes on so far.
      have none_ : xs = [] := rest.past (by rw [← v1,← v2]; omega)
      refine ⟨props,false,LoopRounds.last ?_,by simp [none_]⟩
      have one : up (title.val+n.val) = note.val+up (12+n.val) := by rw [v4,Nat.add_assoc,up_add whole]
      by_cases first : Std.Usize.max < up (title.val+n.val)
      · simp only [read_checked_loop0.body,uncurry_apply_pair,r1,r2,r3,lift,bind_ok,r4,r4',endless title n first,core.option.Option.and_then,gnu_reader,
          Bool.false_eq_true,ite_false]
      · obtain ⟨body,r5,v5⟩ := framed (f := f) title n (by omega)
        have two : up (body.val+s.val) = body.val+up s.val := up_add (by rw [v5]; unfold up; omega)
        simp only [read_checked_loop0.body,uncurry_apply_pair,r1,r2,r3,lift,bind_ok,r4,r4',r5,core.option.Option.and_then,
          read_checked.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionPairUsizeUsize.call_once,endless (f := f) body s (by omega),core.option.Try.branch,
          core.option.FromResidual.from_residual,gnu_reader,Bool.false_eq_true,ite_false]
    obtain ⟨body,next,r5,v5,r6,step⟩ := finish note title n s whole v4 (by omega)
    obtain ⟨past,r7,r7',v7⟩ := Straight.plusSize note 16#usize (by change note.val+16 ≤ _; omega)
    have v7 : past.val = note.val+16 := v7
    obtain ⟨o,r8,r9⟩ := owner data title past (by omega)
    rw [v1,v2] at step
    obtain ⟨ps,b,run,all⟩ := ih (by unfold up; omega) props next step (by omega)
    refine ⟨ps,b,(LoopRounds.more ?_).trans run,all⟩
    simp only [read_checked_loop0.body,uncurry_apply_pair,bne_self_eq_false,bne_iff_ne,r1,r2,r3,lift,bind_ok,r4,r4',r5,core.option.Option.and_then,
      read_checked.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionPairUsizeUsize.call_once,r6,core.option.Try.branch,gnu_reader,Bool.false_eq_true,ite_false]
    by_cases e1 : n = 4#u32
    · by_cases e2 : k = 5#u32
      · have : ¬(past.val ≤ data.val.length ∧ word data.val title.val = 0x554e47) := fun ⟨a,b⟩ =>
          no ⟨by omega,by rw [← v1,e1]; rfl,by rw [← v3,e2]; rfl,by rw [← v4]; exact b⟩
        simp only [bne_self_eq_false,bne_iff_ne,Bool.false_eq_true,e1,e2,ne_eq,not_true_eq_false,ite_false,r7,r7',lift,bind_ok,core.slice.Slice.get,r8,r9,this,not_false_eq_true,decide_true,ite_true]
      · simp only [bne_self_eq_false,bne_iff_ne,Bool.false_eq_true,e1,ne_eq,not_true_eq_false,ite_false,e2,not_false_eq_true,ite_true]
    · simp only [bne_iff_ne,ne_eq,e1,not_false_eq_true,ite_true]
  | @own p xs ys own some_ whole' room props_ _ ih =>
    intro whole props note at_ few
    subst at_
    have inside := own.room
    obtain ⟨n,s,k,title,r1,r2,r3,v1,v2,v3,r4,r4',v4⟩ := head note whole (by omega)
    obtain rfl : n = 4#u32 := UScalar.eq_of_val_eq (by rw [v1,own.names]; rfl)
    obtain rfl : k = 5#u32 := UScalar.eq_of_val_eq (by rw [v3,own.kind]; rfl)
    obtain ⟨past,r7,r7',v7⟩ := Straight.plusSize note 16#usize (by change note.val+16 ≤ _; omega)
    have v7 : past.val = note.val+16 := v7
    obtain ⟨o,r8,r9⟩ := owner data title past (by omega)
    have gnu : past.val ≤ data.val.length ∧ word data.val title.val = 0x554e47 := ⟨by omega,by rw [v4]; exact own.owner⟩
    have pad : up (12+(4#u32 : Std.U32).val) = 16 := rfl
    have desc : up s.val = word data.val (note.val+4) := by rw [v2]; unfold up; omega
    obtain ⟨body,next,r5,at_,r6,after⟩ := finish note title 4#u32 s whole v4 (by omega)
    rw [pad] at at_ after
    rw [desc] at after
    have cast : (UScalar.cast .Usize s : Std.Usize).val = s.val := by simp
    have sum := Std.Usize.checked_add_bv_spec body (UScalar.cast .Usize s)
    obtain ⟨m,r10,v10⟩ : ∃ m, Std.Usize.checked_add body (UScalar.cast .Usize s) = some m ∧ m.val = next.val := by
      cases e : Std.Usize.checked_add body (UScalar.cast .Usize s) with
      | none => rw [e] at sum; have : Std.Usize.max < _ := sum; omega
      | some m => rw [e] at sum; have : m.val = _ := sum.2.1; exact ⟨m,rfl,by omega⟩
    obtain ⟨val,r11,part⟩ := cut_out data body m (by omega) (by omega)
    rw [at_,v10] at part
    have long : val.val.length = word data.val (note.val+4) := by rw [part,List.length_drop,List.length_take]; omega
    have r12 : read_checked.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1SliceU8Bool.call_once f 8#usize val = ok true := by
      obtain ⟨z,go,is⟩ := Straight.result (Usize.rem_spec (Slice.len val) (y := 8#usize) (by decide))
      have big : Slice.len val ≥ 8#usize := by change 8 ≤ (Slice.len val).val; rw [length_eq]; omega
      have none_ : z = 0#usize := UScalar.eq_of_val_eq (by rw [is,length_eq,long]; exact whole')
      simp only [uncurry_apply_pair,read_checked.closure_5.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1SliceU8Bool.call_once,big,ite_true,go,bind_ok,none_,decide_true]
    rw [← after] at props_ ih
    obtain ⟨ps,run,all,size⟩ := properties (f := f) (t := t) (by omega) (by omega) sizes props_ note next s 5#u32 props val part (by omega)
    obtain ⟨qs,b,go,every⟩ := ih (by omega) ps next rfl size
    refine ⟨qs,b,(LoopRounds.more ?_).trans go,by rw [every,all,List.append_assoc]⟩
    have copy : @read_checked_loop0_loop1 T = read_checked_loop0_loop0 := rfl
    simp only [read_checked_loop0.body,uncurry_apply_pair,bne_self_eq_false,bne_iff_ne,r1,r2,r3,lift,bind_ok,r4,r4',r5,core.option.Option.and_then,
      read_checked.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionPairUsizeUsize.call_once,r6,core.option.Try.branch,gnu_reader,Bool.false_eq_true,ite_false,
      ne_eq,not_true_eq_false,r7,r7',core.slice.Slice.get,r8,r9,gnu,and_self,decide_false,r10,
      read_checked.closure_4.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared1SliceU8.call_once,r11,core.option.Option.filter,r12,ite_true,
      core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,copy,run]

/-! ## What Bald keeps -/

/-- The sizes that Bald accepts: a stack size has 8 bytes, a mark none, and each type for which `four` holds 4. -/
def Sized (four : Std.U32 → Bool) (k n : Std.U32) : Prop :=
  if k = 1#u32 then n = 8#u32 else if k = 2#u32 then n = 0#u32 else four k = true → n = 4#u32

/-- A property with a word, by its type and value. -/
def valued (x : Std.U32 × Bytes) : Option (Nat × Nat) :=
  if x.1 = 1#u32 ∨ x.1 = 2#u32 ∨ x.2.length ≠ 4 then none else some (x.1.val,Stub.unsigned x.2)

theorem Properties.sized {d : Bytes} {stop q : Nat} {xs} (inside : stop ≤ d.length) (h : Properties d Valid stop q xs) :
    ∀ x ∈ xs, ∃ n, Valid x.1 n ∧ x.2.length = n.val := by
  induction h with
  | done => simp
  | @item q k n xs kind size valid room _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨n,valid,field_length (by unfold up at room; omega)⟩
    · exact ih x mem

theorem Notes.sized {d : Bytes} {p : Nat} {xs} (h : Notes d Valid p xs) : ∀ x ∈ xs, ∃ n, Valid x.1 n ∧ x.2.length = n.val := by
  induction h with
  | done => simp
  | other _ _ _ ih => exact ih
  | own _ _ _ room props _ ih =>
    intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact props.sized room x mem
    · exact ih x mem

theorem folds {I B Item : Type} {it : core.iter.traits.iterator.Iterator I Item} {i : I} {xs : List Item} (h : it.Yields i xs)
    (g : core.ops.function.FnMut Unit (B × Item) B) (total : ∀ a, ∃ b, g.call_mut () a = ok (b,())) :
    ∀ a, ∃ b, core.iter.traits.iterator.Iterator.fold.default it g i a () = ok b := by
  induction h with
  | nil stop => exact fun a => ⟨a,LoopRounds.last (by simp only [stop,bind_ok,uncurry_apply_pair])⟩
  | @cons _ _ x _ step _ ih =>
    intro a
    obtain ⟨b,go⟩ := total (a,x)
    obtain ⟨c,run⟩ := ih b
    exact ⟨c,(LoopRounds.more (by simp only [step,bind_ok,uncurry_apply_pair,go])).trans run⟩

theorem merges (a b : Metadata) : ∃ m, Metadata.merge a b = ok m := by
  have larger (best : Option Std.U64) (x : Std.U64) : ∃ b, core.iter.traits.iterator.Iterator.max.default.step core.cmp.OrdU64 best x = ok b := by
    cases best with
    | none => exact ⟨some x,rfl⟩
    | some y => exact ⟨some (if core.cmp.impls.OrdU64.cmp y x = .gt then y else x),by
        simp only [core.iter.traits.iterator.Iterator.max.default.step,core.cmp.OrdU64,liftFun2,lift,bind_ok]⟩
  obtain ⟨m,go⟩ := folds ((core.iter.traits.iterator.Iterator.Yields.ofOption a.stack).chain (core.iter.traits.iterator.Iterator.Yields.ofOption b.stack))
    (g := { FnOnceInst := { call_once := fun _ p => core.iter.traits.iterator.Iterator.max.default.step core.cmp.OrdU64 p.1 p.2 },
            call_mut := fun s p => do let a ← core.iter.traits.iterator.Iterator.max.default.step core.cmp.OrdU64 p.1 p.2; ok (a, s) })
    (by
      rintro ⟨best,x⟩
      obtain ⟨b,go⟩ := larger best x
      exact ⟨b,by simp only [go,bind_ok]⟩) none
  refine ⟨{a with stack := m, no_copy := (a.no_copy || b.no_copy)},?_⟩
  unfold Metadata.merge
  simp only [core.option.IntoIter.into_iter,core.iter.traits.iterator.Iterator.chain.default,bind_ok,core.iter.traits.iterator.Iterator.max.default,go]

variable {f : core.ops.function.Fn T Std.U32 Bool} {four : Std.U32 → Bool}

theorem kept : ∀ (xs : List (Std.U32 × Bytes)) (iter : alloc.vec.into_iter.IntoIter (Std.U32 × Slice Std.U8)) (ws : alloc.vec.Vec (Std.U32 × Std.U32)) (m : Metadata),
    (∀ x ∈ xs, ∃ n, Sized four x.1 n ∧ x.2.length = n.val) → iter.val.map plain = xs → ws.val.length + xs.length ≤ Std.Usize.max →
    ∃ vs m', read_loop f iter false false ws m = ok (vs,m',none) ∧
      vs.val.map (fun w => (w.1.val,w.2.val)) = ws.val.map (fun w => (w.1.val,w.2.val)) ++ xs.filterMap valued := by
  intro xs
  induction xs with
  | nil =>
    intro iter ws m _ is _
    have empty : iter.val = [] := by simpa using is
    refine ⟨ws,m,LoopRounds.last ?_,by simp⟩
    have go : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next; split <;> simp_all
    simp only [read_loop.body,go,bind_ok,uncurry_apply_pair]
  | cons x xs ih =>
    intro iter ws m sized is few
    obtain ⟨⟨k,s⟩,rest,cut,rfl,tail⟩ : ∃ y rest, iter.val = y :: rest ∧ plain y = x ∧ rest.map plain = xs := by
      cases e : iter.val with
      | nil => rw [e] at is; cases is
      | cons y rest => rw [e] at is; exact ⟨y,rest,rfl,(List.cons.inj is).1,(List.cons.inj is).2⟩
    obtain ⟨next,go,after⟩ : ∃ next, alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some (k,s),next) ∧ next.val = rest := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · simp_all
      · next hd tl e => rw [cut] at e; cases e; exact ⟨_,rfl,by simp⟩
    obtain ⟨n,sized_,long⟩ := sized _ List.mem_cons_self
    simp only [plain] at sized_ long
    have small : (Slice.len s).val = n.val := by rw [length_eq,long]
    have later : ∀ x ∈ xs, ∃ n, Sized four x.1 n ∧ x.2.length = n.val := fun x mem => sized x (List.mem_cons_of_mem _ mem)
    rw [List.length_cons] at few
    -- A property that adds no word.
    have pass (m' : Metadata) (none_ : valued (plain (k,s)) = none) (round : read_loop.body f false false iter ws m = ok (.cont (next,ws,m'))) :
        ∃ vs m', read_loop f iter false false ws m = ok (vs,m',none) ∧
          vs.val.map (fun w => (w.1.val,w.2.val)) = ws.val.map (fun w => (w.1.val,w.2.val)) ++ (plain (k,s) :: xs).filterMap valued := by
      obtain ⟨vs,m',run,all⟩ := ih next ws m' later (by rw [after]; exact tail) (by omega)
      exact ⟨vs,m',(LoopRounds.more round).trans run,by rw [all,List.filterMap_cons,none_]⟩
    by_cases one : k = 1#u32
    · obtain rfl : n = 8#u32 := by simpa [Sized,one] using sized_
      subst one
      obtain ⟨z,r1,r1',v1⟩ := Straight.plusSize 0#usize (Slice.len s) (by change 0+_ ≤ _; rw [small]; scalar_tac)
      have eight : z.val = 8 := by rw [v1,small]; rfl
      obtain ⟨⟨t,back⟩,r2,wide⟩ := Straight.result (Array.index_mut_SliceIndexRangeUsizeSlice.step
        (Array.repeat 8#usize 0#u8) {start := 0#usize, «end» := z} (by simp) (by simp [eight]))
      have wide : t.length = z.val - 0 := wide.2.1
      have r3 : core.slice.Slice.copy_from_slice core.marker.CopyU8 t s = ok s := by
        unfold core.slice.Slice.copy_from_slice
        exact ite_eq_left (UScalar.eq_of_val_eq (by rw [length_eq,length_eq,long]; change t.length = _; rw [wide]; simp [eight]))
      obtain ⟨m',r4⟩ := merges m {stack := some (core.num.U64.from_le_bytes (back s)), no_copy := false, pauth := none}
      refine pass m' (by simp [valued,plain]) ?_
      simp only [read_loop.body,go,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
      simp only [r1,r1',lift,bind_ok,r2,uncurry_apply_pair,r3,r4]
      rfl
    by_cases two : k = 2#u32
    · subst two
      refine pass {m with no_copy := true} (by simp [valued,plain]) ?_
      simp only [read_loop.body,go,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
      rfl
    by_cases word_ : n = 4#u32
    · subst word_
      obtain ⟨a,r1,v1⟩ := Stub.four s long
      obtain ⟨more,r2,v2⟩ := Straight.result (alloc.vec.Vec.push_spec ws (k,core.num.U32.from_le_bytes a) (by omega))
      obtain ⟨vs,m',run,all⟩ := ih next more m later (by rw [after]; exact tail) (by rw [v2]; simp; omega)
      have four_ : Slice.len s = 4#usize := UScalar.eq_of_val_eq small
      refine ⟨vs,m',(LoopRounds.more ?_).trans run,?_⟩
      · simp only [read_loop.body,go,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
        split
        · exact absurd rfl one
        · exact absurd rfl two
        · simp only [four_,ite_true,r1,core.result.Result.unwrap,bind_ok,lift,r2]
      · have : valued (plain (k,s)) = some (k.val,(core.num.U32.from_le_bytes a).val) := by
          simp only [valued,plain,one,two,false_or]
          rw [ite_eq_right (by simp [long]),Stub.word32,v1]
        rw [all,v2,List.filterMap_cons,this]; simp
    · have other : ¬Slice.len s = 4#usize := fun e => word_ (UScalar.eq_of_val_eq (by rw [← small,e]; rfl))
      refine pass m ?_ ?_
      · simp only [valued,plain]
        exact ite_eq_left (.inr (.inr (by rw [long]; exact fun e => word_ (UScalar.eq_of_val_eq e))))
      · simp only [read_loop.body,go,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
        split
        · exact absurd rfl one
        · exact absurd rfl two
        · simp only [other,ite_false]

theorem sizes_right (total : ∀ k, f.call t k = ok (four k)) (k n : Std.U32) (h : Sized four k n) :
    (read.closure.Insts.CoreOpsFunctionFnPairU32U32Bool f).call (false,t) (k,n) = ok true := by
  simp only [read.closure.Insts.CoreOpsFunctionFnPairU32U32Bool,read.closure.Insts.CoreOpsFunctionFnPairU32U32Bool.call,uncurry_apply_pair]
  by_cases one : k = 1#u32
  · obtain rfl : n = 8#u32 := by simpa [Sized,one] using h
    subst one
    simp only [Bool.false_eq_true,ite_false,bind_ok]
    rfl
  by_cases two : k = 2#u32
  · obtain rfl : n = 0#u32 := by simpa [Sized,two] using h
    subst two; rfl
  simp only [Sized,one,two,ite_false] at h
  split
  · exact absurd rfl one
  · exact absurd rfl two
  · rw [total,bind_ok]
    cases e : four k with
    | false => rfl
    | true => simp [h e]

theorem Notes.few {d : Bytes} {p : Nat} {xs} (h : Notes d Valid p xs) : p ≤ d.length → p+xs.length*8 ≤ d.length := by
  have some_ {stop q ys} (g : Properties d Valid stop q ys) : q+ys.length*8 ≤ stop := by
    induction g with
    | done => simp
    | item _ _ _ _ _ ih => rw [List.length_cons]; omega
  induction h with
  | done => intro le; simpa using le
  | @other p xs room _ rest ih =>
    intro le
    by_cases inside : p+up (12+word d p)+up (word d (p+4)) ≤ d.length
    · have := ih inside; omega
    · cases rest with
      | done => simpa using le
      | other room => omega
      | own own => exact absurd own.room (by omega)
  | own _ _ _ room props _ ih =>
    intro _
    have := some_ props
    have := ih room
    rw [List.length_append]; omega

/-- **Bald keeps every property of a section that has a word**, in the order of the section, and refuses nothing. This is GNU mode, for a section of
a 64-bit little-endian object that is aligned to 8 bytes, as all of them are. A section for LLD mode must also end with its last note. -/
theorem words_read (total : ∀ k, f.call t k = ok (four k)) (data : Slice Std.U8) (small : data.val.length+16 ≤ Std.Usize.max)
    {xs} (h : Notes data.val (Sized four) 0 xs) :
    ∃ ws m, read f data false false 8#u64 false t false = ok (.Ok (ws,m)) ∧
      ws.val.map (fun w => (w.1.val,w.2.val)) = xs.filterMap valued := by
  obtain ⟨ps,b,run,all⟩ := notes small (f := read.closure.Insts.CoreOpsFunctionFnPairU32U32Bool f) (t := (false,t)) (sizes_right total) h rfl
    (alloc.vec.Vec.new _) 0#usize rfl (by simp)
  have all : ps.val.map plain = xs := by simpa using all
  have few := h.few (Nat.zero_le _)
  obtain ⟨ws,m,go,is⟩ := kept (f := f) xs ps (alloc.vec.Vec.new _) {stack := none, no_copy := false, pauth := none} h.sized all (by simp; omega)
  refine ⟨ws,m,?_,by simpa using is⟩
  have same : core.cmp.PartialEq.ne.trait_default Reader.Insts.CoreCmpPartialEqReader .Gnu .Gnu = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,Reader.Insts.CoreCmpPartialEqReader.eq]
  have pad : note_alignment 8#u64 = ok (some 8#usize) := by simp [note_alignment]; rfl
  have checked : read_checked (read.closure.Insts.CoreOpsFunctionFnPairU32U32Bool f) data false false 8#u64 .Gnu (false,t) = ok (.Ok ps) := by
    unfold read_checked
    simp only [Bool.false_eq_true,ite_false,bind_ok,same,pad,run,uncurry_apply_pair]
  unfold bald_gnu_property_metadata.read
  simp only [Bool.false_eq_true,ite_false,bind_ok,checked,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    Metadata.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    alloc.vec.IntoIteratorVec.into_iter,uncurry_apply_pair]
  erw [bind_ok,go]
  simp only [bind_ok,uncurry_apply_pair]

/-! ## The Lean linker -/

/-- The bits of the feature property in these properties. -/
def bits (property : Nat) : List (Std.U32 × Bytes) → Nat
  | [] => 0
  | x :: xs => (if x.1.val == property && x.2.length == 4 then Stub.unsigned x.2 else 0) ||| bits property xs

theorem bits_append (property : Nat) (xs ys) : bits property (xs++ys) = bits property xs ||| bits property ys := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih => rw [List.cons_append,bits,bits,ih,Nat.or_assoc]

theorem bits_valued {property bit : Nat} (one : property ≠ 1) (two : property ≠ 2) (xs : List (Std.U32 × Bytes)) :
    (bits property xs).testBit bit = true ↔ ∃ v, (property,v) ∈ xs.filterMap valued ∧ v.testBit bit = true := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true,ih,List.filterMap_cons]
    by_cases is : x.1.val = property ∧ x.2.length = 4
    · have : valued x = some (property,Stub.unsigned x.2) := by
        rw [valued,ite_eq_right,is.1]
        rintro (e | e | e)
        · exact one (by rw [← is.1,e]; rfl)
        · exact two (by rw [← is.1,e]; rfl)
        · exact e is.2
      simp [is.1,is.2,this,or_and_right,exists_or]
    · have not_ : (x.1.val == property && x.2.length == 4) = false := by simpa using is
      rw [not_]
      cases e : valued x with
      | none => simp
      | some y =>
        have other : y.1 ≠ property := by
          intro same
          unfold valued at e
          split at e
          · cases e
          · next h => cases e; exact is ⟨same,by_contra fun h' => h (.inr (.inr h'))⟩
        simp only [List.mem_cons,Bool.false_eq_true,ite_false,Nat.zero_testBit,false_or]
        exact ⟨fun ⟨v,mem,h⟩ => ⟨v,.inr mem,h⟩,fun ⟨v,mem,h⟩ => ⟨v,mem.resolve_left fun e => other (by rw [← e]),h⟩⟩

variable {number : Nat → Nat} {start property : Nat}

theorem property_bits {d : Bytes} {stop q : Nat} {xs} (same : ∀ q, q+4 ≤ d.length → number (start+q) = word d q) (inside : stop ≤ d.length)
    (h : Properties d Valid stop q xs) : ∀ fuel, stop < q+8*fuel →
      SystemLink.featureProperties number 8 property (start+stop) fuel (start+q) = bits property xs := by
  induction h with
  | done =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ fuel => rw [SystemLink.featureProperties,ite_eq_left (by omega),bits]
  | @item q k n xs kind size valid room _ ih =>
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have pad : n.val ≤ up n.val := by unfold up; omega
      rw [SystemLink.featureProperties,ite_eq_right (by omega),bits]
      have e1 : number (start+q) = k.val := (same q (by omega)).trans kind
      have e2 : number (start+q+4) = n.val := by rw [Nat.add_assoc]; exact (same (q+4) (by omega)).trans size
      simp only [e1,e2,field_length (d := d) (p := q+8) (n := n.val) (by omega)]
      rw [show start+q+8+(n.val+8-1)/8*8 = start+(q+8+up n.val) by unfold up; omega,ih fuel (by omega)]
      congr 1
      by_cases four : n.val = 4
      · rw [show start+q+8 = start+(q+8) by omega,same (q+8) (by omega),word,four]
      · simp [four]

theorem note_bits {d : Bytes} {p : Nat} {xs} (same : ∀ q, q+4 ≤ d.length → number (start+q) = word d q)
    (h : Notes d Valid p xs) : ∀ fuel, d.length < p+8*fuel →
      SystemLink.featureNotes number 8 property (start+d.length) fuel (start+p) = bits property xs := by
  induction h with
  | done stop =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ fuel => rw [SystemLink.featureNotes,ite_eq_left (by omega),bits]
  | @other p xs room no rest ih =>
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases tail : d.length < p+16
      · have none_ : xs = [] := by
          have far : d.length < p+up (12+word d p)+up (word d (p+4)) := by unfold up; omega
          cases rest with
          | done => rfl
          | other room => omega
          | own own => exact absurd own.room (by omega)
        rw [SystemLink.featureNotes,ite_eq_left (by omega),none_,bits]
      · rw [SystemLink.featureNotes,ite_eq_right (by omega)]
        have e1 : number (start+p) = word d p := same p (by omega)
        have e2 : number (start+p+4) = word d (p+4) := by rw [Nat.add_assoc]; exact same (p+4) (by omega)
        have e3 : number (start+p+8) = word d (p+8) := by rw [Nat.add_assoc]; exact same (p+8) (by omega)
        have e4 : number (start+p+12) = word d (p+12) := by rw [Nat.add_assoc]; exact same (p+12) (by omega)
        have not_ : (word d (p+8) == 5 && word d p == 4 && word d (p+12) == 0x00554e47) = false := by
          rw [Bool.eq_false_iff]
          intro all
          simp only [Bool.and_eq_true,beq_iff_eq] at all
          exact no ⟨by omega,all.1.2,all.1.1,all.2⟩
        simp only [e1,e2,e3,e4,not_,Bool.false_eq_true,ite_false,Nat.zero_or]
        rw [show start+p+(12+word d p+8-1)/8*8+(word d (p+4)+8-1)/8*8 = start+(p+up (12+word d p)+up (word d (p+4))) by unfold up; omega]
        exact ih fuel (by unfold up; omega)
  | @own p xs ys own some_ whole room props _ ih =>
    intro fuel enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [SystemLink.featureNotes,ite_eq_right (by omega)]
      have e1 : number (start+p) = 4 := (same p (by omega)).trans own.names
      have e2 : number (start+p+4) = word d (p+4) := by rw [Nat.add_assoc]; exact same (p+4) (by omega)
      have e3 : number (start+p+8) = 5 := by rw [Nat.add_assoc]; exact (same (p+8) (by omega)).trans own.kind
      have e4 : number (start+p+12) = 0x554e47 := by rw [Nat.add_assoc]; exact (same (p+12) (by omega)).trans own.owner
      simp only [e1,e2,e3,e4,BEq.rfl,Bool.and_self,ite_true]
      rw [show start+p+(12+4+8-1)/8*8 = start+(p+16) by omega,show start+(p+16)+word d (p+4) = start+(p+16+word d (p+4)) by omega,
        property_bits same room props _ (by omega),
        show start+(p+16)+(word d (p+4)+8-1)/8*8 = start+(p+16+word d (p+4)) by omega,ih fuel (by omega),bits_append]

/-- **Bald and the Lean linker read the same features** from a section of an x86-64 object: a feature is on in what the Lean linker reads exactly if
it is on in a word of this type that Bald keeps. -/
theorem features_read (total : ∀ k, f.call t k = ok (four k)) (file : Bytes) (start size : Nat) (inside : start+size ≤ file.length)
    (data : Slice Std.U8) (part : data.val = Stub.field file start size) (small : size+16 ≤ Std.Usize.max)
    {xs} (h : Notes data.val (Sized four) 0 xs) :
    ∃ ws m, read f data false false 8#u64 false t false = ok (.Ok (ws,m)) ∧ ∀ bit,
      (SystemLink.featureBits .x86 (LinkBytes.bytes file) 0xc0000002 start size).testBit bit = true ↔ ∃ w ∈ ws.val, w.1 = 0xc0000002#u32 ∧ w.2.val.testBit bit = true := by
  have long : data.val.length = size := by rw [part,field_length inside]
  obtain ⟨ws,m,run,is⟩ := words_read total data (by omega) h
  refine ⟨ws,m,run,fun bit => ?_⟩
  have same : ∀ q, q+4 ≤ data.val.length → (fun p => SystemLink.Machine.read .x86 (LinkBytes.bytes file) p 4) (start+q) = word data.val q := by
    intro q room
    change Relr.Elf.number (LinkBytes.bytes file) (start+q) 4 = _
    rw [LinkFields.number_unsigned _ _ _ (by omega),word,part]
    simp only [Stub.field,List.drop_take,List.take_take,List.drop_drop]
    rw [Nat.min_eq_left (by omega)]
  have bits_ := note_bits (number := fun p => SystemLink.Machine.read .x86 (LinkBytes.bytes file) p 4) (start := start) (property := 0xc0000002) same h (size/8+1) (by omega)
  rw [long] at bits_
  change (SystemLink.featureNotes _ 8 _ _ _ (start+0)).testBit bit = true ↔ _
  rw [bits_,bits_valued (by decide) (by decide),← is]
  simp only [List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨w,mem,kind,rfl⟩,on⟩
    exact ⟨w,mem,UScalar.eq_of_val_eq kind,on⟩
  · rintro ⟨w,mem,kind,on⟩
    exact ⟨_,⟨w,mem,by rw [kind]; rfl,rfl⟩,on⟩

#print axioms words_read
#print axioms features_read
end PropertyRead
