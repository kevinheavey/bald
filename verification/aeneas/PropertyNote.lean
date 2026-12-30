import OutputContent
import LeFields
import FileParts
import LoopRounds
import DriverGNUProperties

/-! The note in which Bald's output says which processor features, such as IBT, it supports: its bytes, and that a loader reads the merged bits from them. -/
-- Some steps are only needed with overflow checks, or only without.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result
open bald_output_content bald_output_notes FileParts
namespace PropertyNote

abbrev Property := bald_layout_records.GnuProperty
abbrev Bytes := List Std.U8

def low32 (x : Std.U32) : Bytes := (core.num.U32.to_le_bytes x).val
def low64 (x : Std.U64) : Bytes := (core.num.U64.to_le_bytes x).val

theorem low32_length (x : Std.U32) : (low32 x).length = 4 := by simp [low32]
theorem low64_length (x : Std.U64) : (low64 x).length = 8 := by simp [low64]

/-- The size of the value. -/
def size (p : Property) : Std.U32 := match p.payload with | .Empty => 0#u32 | .Word => 4#u32 | .Wide => 8#u32 | .Pair => 16#u32

theorem size_run (p : Property) : bald_layout_records.GnuProperty.payload_size p = ok (size p) := by
  unfold bald_layout_records.GnuProperty.payload_size size
  cases p.payload <;> rfl

/-- A property takes this space in a 64-bit file. -/
def wide (p : Property) : Nat := 8+(match p.payload with | .Empty => 0 | .Word => 8 | .Wide => 8 | .Pair => 16)

theorem wide_run (p : Property) : ∃ n, bald_layout_records.GnuProperty.encoded_size p false = ok n ∧ n.val = wide p := by
  have go (d : Std.U32) (n : Nat) (h : (d.val+7)/8*8 = n) (small : d.val ≤ 16) :
      ∃ y z, core.num.U64.next_multiple_of (core.convert.num.FromU64U32.from d) 8#u64 = ok y ∧ 8#u64 + y = ok z ∧ Std.U64.wrapping_add 8#u64 y = z ∧ z.val = 8+n := by
    have e : (core.convert.num.FromU64U32.from d).val = d.val := by simp
    have fits : UScalar.roundUp (core.convert.num.FromU64U32.from d).val (8#u64 : Std.U64).val < 2 ^ UScalarTy.U64.numBits := by
      rw [e]
      simp only [UScalarTy.U64_numBits_eq,UScalar.roundUp,show (8#u64 : Std.U64).val = 8 from rfl]; omega
    have v : (UScalar.ofNatCore (ty := .U64) _ fits).val = n := by
      rw [UScalar.ofNatCore_val_eq fits,e]; simp only [UScalar.roundUp,show (8#u64 : Std.U64).val = 8 from rfl]; omega
    obtain ⟨z,r2,r2',v2⟩ := Straight.plus64 8#u64 (UScalar.ofNatCore (ty := .U64) _ fits) (by rw [v]; scalar_tac)
    refine ⟨_,z,?_,r2,r2',by rw [v2,v]; rfl⟩
    unfold core.num.U64.next_multiple_of UScalar.next_multiple_of UScalar.checked_next_multiple_of
    rw [ite_eq_right (by decide),dite_eq_left fits]
  have ⟨y,z,r1,r2,r2',v⟩ := go (size p) (wide p - 8) (by unfold size wide; cases p.payload <;> rfl) (by unfold size; cases p.payload <;> decide)
  refine ⟨z,?_,by rw [v]; unfold wide; omega⟩
  unfold bald_layout_records.GnuProperty.encoded_size
  simp only [size_run,lift,bind_ok,Bool.false_eq_true,ite_false,r1,r2,r2']

/-- The bytes after the size: the value and its padding. The two words of the longest value say nothing about x86-64. -/
def payload (p : Property) (a b : Std.U64) : Bytes := match p.payload with
  | .Empty => []
  | .Word => low32 p.value ++ [0#u8,0#u8,0#u8,0#u8]
  | .Wide => low64 a
  | .Pair => low64 a ++ low64 b

/-- The bytes of a property. -/
def encoded (p : Property) (a b : Std.U64) : Bytes := low32 p.kind ++ low32 (size p) ++ payload p a b

theorem encoded_length (p : Property) (a b : Std.U64) : (encoded p a b).length = wide p := by
  unfold encoded payload wide
  cases p.payload <;> simp [low32_length,low64_length]

/-! ## Bytes that are stored one after another -/

theorem copied (s : Slice Std.U8) {t : Slice Std.U8} (h : s.val.length = t.val.length) : core.slice.Slice.copy_from_slice core.marker.CopyU8 s t = ok t :=
  FileParts.copied s t h

theorem set_part (s t : Bytes) (i : Nat) (h : i+t.length ≤ s.length) : s.setSlice! i t = s.take i ++ t ++ s.drop (i+t.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega),List.take_length]

/-- Bytes stored behind the ones so far, in front of zeros. -/
theorem stored (out : Slice Std.U8) (a b : Std.Usize) (pre t : Bytes) (rest : Nat) (is : out.val = pre ++ List.replicate rest 0#u8)
    (from_ : a.val = pre.length) (upto : b.val = pre.length+t.length) (room : t.length ≤ rest) : ∃ s back,
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out {start := a, «end» := b} = ok (s,back) ∧
      s.val.length = t.length ∧ ∀ u : Slice Std.U8, u.val = t → (back u).val = (pre++t) ++ List.replicate (rest-t.length) 0#u8 := by
  have long : out.val.length = pre.length+rest := by rw [is]; simp
  have inside : a ≤ b ∧ b ≤ out.length := ⟨by scalar_tac,by change b.val ≤ out.val.length; omega⟩
  refine ⟨_,_,by simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,inside,and_self,ite_true]; rfl,
    by simp [List.slice]; omega,?_⟩
  intro u eq
  simp only [Slice.from_val]
  rw [set_part _ _ _ (by rw [eq,from_]; omega),is,eq,from_,List.take_left,← List.drop_drop,List.drop_left,List.drop_replicate]

/-- The same for the first bytes. -/
theorem stored_first (out : Slice Std.U8) (b : Std.Usize) (t : Bytes) (rest : Nat) (is : out.val = List.replicate rest 0#u8)
    (upto : b.val = t.length) (room : t.length ≤ rest) : ∃ s back,
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out {«end» := b} = ok (s,back) ∧
      s.val.length = t.length ∧ ∀ u : Slice Std.U8, u.val = t → (back u).val = t ++ List.replicate (rest-t.length) 0#u8 := by
  have long : out.val.length = rest := by rw [is]; simp
  have inside : b ≤ out.length := by change b.val ≤ out.val.length; omega
  refine ⟨_,_,by simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,inside,ite_true]; rfl,
    by simp [List.slice]; omega,?_⟩
  intro u eq
  simp only [Slice.from_val]
  rw [set_part _ _ _ (by rw [eq]; omega),is,eq]
  simp

theorem first_run (p : Property) : ∃ x, bald_layout_records.GnuProperty.first p = ok x := by
  unfold bald_layout_records.GnuProperty.first
  have wrapped := Straight.shlU64 (UScalar.cast .U64 p.upper) 32#i32 (by decide)
  have shift := Straight.shl (UScalar.cast .U64 p.upper) 32#i32 (by decide)
  refine ⟨⟨(UScalar.cast .U64 p.upper : Std.U64).bv <<< (32#i32 : Std.I32).toNat⟩ ||| UScalar.cast .U64 p.value,?_⟩
  simp only [lift,bind_ok]
  first
    | rw [shift,bind_ok]
    | rw [wrapped]

theorem encodes (p : Property) (out : Slice Std.U8) (long : out.val.length = wide p) : ∃ s a b,
    bald_layout_records.GnuProperty.encode_into p out false = ok s ∧ s.val = encoded p a b := by
  obtain ⟨x,first⟩ := first_run p
  obtain ⟨o0,r0,_,v0⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 out 0#u8 (by simp [core.clone.CloneU8]))
  have v0 : o0.val = List.replicate (wide p) 0#u8 := by rw [v0]; exact congrArg (List.replicate · _) long
  have most : 8 ≤ wide p := by unfold wide; omega
  obtain ⟨s1,k1,r1,l1,w1⟩ := stored_first o0 4#usize (low32 p.kind) _ v0 (by rw [low32_length]; rfl) (by rw [low32_length]; omega)
  have w1 := w1 (Array.to_slice (core.num.U32.to_le_bytes p.kind)) (by simp [low32])
  obtain ⟨s2,k2,r2,l2,w2⟩ := stored (k1 (Array.to_slice (core.num.U32.to_le_bytes p.kind))) 4#usize 8#usize _ (low32 (size p)) _ w1
    (by rw [low32_length]; rfl) (by rw [low32_length,low32_length]; rfl) (by rw [low32_length,low32_length]; omega)
  have w2 := w2 (Array.to_slice (core.num.U32.to_le_bytes (size p))) (by simp [low32])
  have c1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Array.to_slice (core.num.U32.to_le_bytes p.kind)) = ok (Array.to_slice (core.num.U32.to_le_bytes p.kind)) :=
    copied s1 (by rw [l1]; simp [low32])
  have c2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 (Array.to_slice (core.num.U32.to_le_bytes (size p))) = ok (Array.to_slice (core.num.U32.to_le_bytes (size p))) :=
    copied s2 (by rw [l2]; simp [low32])
  -- What the value adds.
  have word_ (o : Slice Std.U8) (a b : Std.Usize) (pre t : Bytes) (u : Slice Std.U8) (rest : Nat) (is : o.val = pre ++ List.replicate rest 0#u8) (eq : u.val = t)
      (from_ : a.val = pre.length) (upto : b.val = pre.length+t.length) (room : t.length ≤ rest) : ∃ s back,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) o {start := a, «end» := b} = ok (s,back) ∧
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s u = ok u ∧ (back u).val = (pre++t) ++ List.replicate (rest-t.length) 0#u8 := by
    obtain ⟨s,back,r,l,w⟩ := stored o a b pre t rest is from_ upto room
    exact ⟨s,back,r,copied s (by rw [l,eq]),w u eq⟩
  have e32 (x : Std.U32) : (Array.to_slice (core.num.U32.to_le_bytes x)).val = low32 x := by simp [low32]
  have e64 (x : Std.U64) : (Array.to_slice (core.num.U64.to_le_bytes x)).val = low64 x := by simp [low64]
  have pre : (low32 p.kind ++ low32 (size p)).length = 8 := by simp [low32_length]
  rw [low32_length,low32_length] at w2
  cases kind : p.payload with
  | Empty =>
    have is : wide p = 8 := by simp [wide,kind]
    refine ⟨_,x,x,by
      unfold bald_layout_records.GnuProperty.encode_into
      simp only [r0,bind_ok,r1,uncurry_apply_pair,lift,Bool.false_eq_true,ite_false,c1,r2,size_run,c2,
        bald_layout_records.GnuProperty.encode_into.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU84.call,kind]; rfl,?_⟩
    rw [w2,is]; simp [encoded,payload,kind]
  | Word =>
    have is : wide p = 16 := by simp [wide,kind]
    obtain ⟨s3,k3,r3,c3,w3⟩ := word_ _ 8#usize 12#usize _ (low32 p.value) (Array.to_slice (core.num.U32.to_le_bytes p.value)) _ w2 (e32 _)
      (by rw [pre]; rfl) (by rw [pre,low32_length]; rfl) (by rw [low32_length]; omega)
    refine ⟨_,x,x,by
      unfold bald_layout_records.GnuProperty.encode_into
      simp only [r0,bind_ok,r1,uncurry_apply_pair,lift,Bool.false_eq_true,ite_false,c1,r2,size_run,c2,
        bald_layout_records.GnuProperty.encode_into.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU84.call,kind,r3,c3]; rfl,?_⟩
    rw [w3,is,low32_length]; simp [encoded,payload,kind,List.replicate]
  | Wide =>
    have is : wide p = 16 := by simp [wide,kind]
    obtain ⟨s3,k3,r3,c3,w3⟩ := word_ _ 8#usize 16#usize _ (low64 x) (Array.to_slice (core.num.U64.to_le_bytes x)) _ w2 (e64 _)
      (by rw [pre]; rfl) (by rw [pre,low64_length]; rfl) (by rw [low64_length]; omega)
    refine ⟨_,x,x,by
      unfold bald_layout_records.GnuProperty.encode_into
      simp only [r0,bind_ok,r1,uncurry_apply_pair,lift,Bool.false_eq_true,ite_false,c1,r2,size_run,c2,first,
        bald_layout_records.GnuProperty.encode_into.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU84.call,
        bald_layout_records.GnuProperty.encode_into.closure_1.Insts.CoreOpsFunctionFnTupleU64ArrayU88.call,kind,r3,c3]; rfl,?_⟩
    rw [w3,is,low64_length]; simp [encoded,payload,kind]
  | Pair =>
    have is : wide p = 24 := by simp [wide,kind]
    obtain ⟨s3,k3,r3,c3,w3⟩ := word_ _ 8#usize 16#usize _ (low64 x) (Array.to_slice (core.num.U64.to_le_bytes x)) _ w2 (e64 _)
      (by rw [pre]; rfl) (by rw [pre,low64_length]; rfl) (by rw [low64_length]; omega)
    obtain ⟨s4,k4,r4,c4,w4⟩ := word_ _ 16#usize 24#usize _ (low64 p.tail) (Array.to_slice (core.num.U64.to_le_bytes p.tail)) _ w3 (e64 _)
      (by rw [List.length_append,pre,low64_length]; rfl) (by rw [List.length_append,pre,low64_length,low64_length]; rfl) (by rw [low64_length,low64_length]; omega)
    refine ⟨_,x,p.tail,by
      unfold bald_layout_records.GnuProperty.encode_into
      simp only [r0,bind_ok,r1,uncurry_apply_pair,lift,Bool.false_eq_true,ite_false,c1,r2,size_run,c2,first,
        bald_layout_records.GnuProperty.encode_into.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU84.call,
        bald_layout_records.GnuProperty.encode_into.closure_1.Insts.CoreOpsFunctionFnTupleU64ArrayU88.call,kind,r3,c3,r4,c4]; rfl,?_⟩
    rw [w4,is,low64_length,low64_length]; simp [encoded,payload,kind]

/-- A property is appended to the note. -/
theorem appends (v : alloc.vec.Vec Std.U8) (p : Property) (room : v.val.length + wide p ≤ Std.Usize.max) : ∃ w a b,
    add_property v p false false = ok w ∧ w.val = v.val ++ encoded p a b := by
  obtain ⟨n,r1,v1⟩ := wide_run p
  have small : wide p ≤ 24 := by unfold wide; cases p.payload <;> decide
  have vc : (UScalar.cast .Usize n : Std.Usize).val = wide p := by
    rw [UScalar.cast_val_eq,v1]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have vl : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
  obtain ⟨e,r2,r2',v2⟩ := Straight.plusSize (alloc.vec.Vec.len v) (UScalar.cast .Usize n) (by omega)
  obtain ⟨w,r3,v3⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 v e 0#u8 rfl)
  have v3 : w.val = v.val ++ List.replicate (wide p) 0#u8 := by
    rw [v3,v2,vl,vc]; simp [List.resize]
  have inside : alloc.vec.Vec.len v ≤ w.length := by change (alloc.vec.Vec.len v).val ≤ w.val.length; rw [v3,vl]; simp
  obtain ⟨s,back,r4,v4,after⟩ : ∃ s back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) w {start := alloc.vec.Vec.len v} = ok (s,back) ∧
      s.val = List.replicate (wide p) 0#u8 ∧ ∀ u : Slice Std.U8, u.val.length = wide p → (back u).val = v.val ++ u.val := by
    obtain ⟨⟨s,back⟩,run,facts⟩ := Straight.result (alloc.vec.Vec.index_mut_RangeFrom_spec w {start := alloc.vec.Vec.len v} inside)
    refine ⟨s,back,run,facts.1.trans ?_,fun u long => (facts.2.2 u).trans ?_⟩
    · change w.val.drop (alloc.vec.Vec.len v).val = _
      rw [v3,vl,List.drop_left]
    · change w.val.setSlice! (alloc.vec.Vec.len v).val u.val = _
      rw [set_part _ _ _ (by rw [v3,vl,long]; simp),v3,vl,long,List.take_left,← List.drop_drop,List.drop_left]; simp
  obtain ⟨u,a,b,r5,v5⟩ := encodes p s (by rw [v4]; simp)
  refine ⟨back u,a,b,?_,by rw [after u (by rw [v5,encoded_length]),v5]⟩
  unfold add_property
  simp only [r1,bind_ok,lift,r2,r2',r3,r4,uncurry_apply_pair,r5]

/-! ## The whole note -/

/-- The bytes of a list of properties. -/
inductive Encodes : List Property → Bytes → Prop where
  | nil : Encodes [] []
  | cons {p ps l} (a b : Std.U64) (rest : Encodes ps l) : Encodes (p :: ps) (encoded p a b ++ l)

def total (ps : List Property) : Nat := (ps.map wide).sum

theorem Encodes.length {ps l} (h : Encodes ps l) : l.length = total ps := by
  induction h with
  | nil => rfl
  | cons a b _ ih => rw [List.length_append,encoded_length,ih]; simp [total]

theorem total_cons (p : Property) (ps : List Property) : total (p :: ps) = wide p + total ps := by simp [total]

theorem sizes (s : Slice Property) : ∀ (ps : List Property) (i : Nat) (n : Std.U64), s.val.drop i = ps → n.val+total ps < 2^64 →
    ∃ m, properties_note_loop0 ⟨s,i⟩ false n = ok m ∧ m.val = n.val+total ps := by
  intro ps
  induction ps with
  | nil =>
    intro i n at_ _
    exact ⟨n,LoopRounds.last (by simp only [properties_note_loop0.body,LoopRounds.noItem s i at_,bind_ok,uncurry_apply_pair]),by simp [total]⟩
  | cons p ps ih =>
    intro i n at_ room
    rw [total_cons] at room ⊢
    obtain ⟨next,tail,_⟩ := LoopRounds.item s i p ps at_
    obtain ⟨w,r1,v1⟩ := wide_run p
    obtain ⟨m,r2,r2',v2⟩ := Straight.plus64 n w (by rw [v1]; scalar_tac)
    obtain ⟨k,run,is⟩ := ih (i+1) m tail (by omega)
    exact ⟨k,(LoopRounds.more (by simp only [properties_note_loop0.body,next,bind_ok,uncurry_apply_pair,r1,r2,r2',lift])).trans run,by omega⟩

theorem fills (s : Slice Property) : ∀ (ps : List Property) (i : Nat) (v : alloc.vec.Vec Std.U8), s.val.drop i = ps → v.val.length+total ps ≤ Std.Usize.max →
    ∃ w l, properties_note_loop1 ⟨s,i⟩ .X86_64 false v = ok w ∧ Encodes ps l ∧ w.val = v.val ++ l := by
  intro ps
  induction ps with
  | nil =>
    intro i v at_ _
    exact ⟨v,[],LoopRounds.last (by simp only [properties_note_loop1.body,LoopRounds.noItem s i at_,bind_ok,uncurry_apply_pair]),.nil,by simp⟩
  | cons p ps ih =>
    intro i v at_ room
    rw [total_cons] at room
    obtain ⟨next,tail,_⟩ := LoopRounds.item s i p ps at_
    obtain ⟨w,a,b,r1,v1⟩ := appends v p (by omega)
    have little : bald_elf_types.Arch.big_endian .X86_64 = ok false := by simp [bald_elf_types.Arch.big_endian]
    obtain ⟨u,l,run,enc,is⟩ := ih (i+1) w tail (by rw [v1,List.length_append,encoded_length]; omega)
    exact ⟨u,_,(LoopRounds.more (by simp only [properties_note_loop1.body,next,bind_ok,uncurry_apply_pair,little,r1])).trans run,.cons a b enc,
      by rw [is,v1,List.append_assoc]⟩

theorem extend (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (h : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) (by simpa using h))
  exact ⟨w,run,by simpa using is⟩

theorem word (v : alloc.vec.Vec Std.U8) (x : Std.U32) (h : v.val.length + 4 ≤ Std.Usize.max) :
    ∃ w, put_word v x false = ok w ∧ w.val = v.val ++ low32 x := by
  obtain ⟨w,run,is⟩ := extend v (Array.to_slice (core.num.U32.to_le_bytes x)) (by simpa using h)
  exact ⟨w,by simp only [put_word,Bool.false_eq_true,ite_false,bind_ok,lift]; exact run,by rw [is]; simp [low32]⟩

/-- The owner of the note. -/
def gnu : Bytes := [71#u8,78#u8,85#u8,0#u8]

theorem head_run (s : Slice Std.U8) (is : s.val = gnu) (size kind : Std.U32) :
    ∃ v, head s size kind false = ok v ∧ v.val = low32 4#u32 ++ low32 size ++ low32 kind ++ gnu := by
  have top : 100 ≤ Std.Usize.max := by scalar_tac
  have long : (Slice.len s).val = 4 := by rw [Slice.len_val]; change s.val.length = 4; rw [is]; rfl
  obtain ⟨c,sum,sum',_⟩ := Straight.plusSize 12#usize (Slice.len s) (by rw [long]; change 12+4 ≤ _; omega)
  have e : (UScalar.cast .U32 (Slice.len s) : Std.U32) = 4#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,long]; rfl)
  have none_ : (alloc.vec.Vec.with_capacity Std.U8 c).val = [] := rfl
  obtain ⟨a,r1,v1⟩ := word (alloc.vec.Vec.with_capacity Std.U8 c) 4#u32 (by rw [none_,List.length_nil]; omega)
  rw [none_,List.nil_append] at v1
  obtain ⟨b,r2,v2⟩ := word a size (by rw [v1,low32_length]; omega)
  obtain ⟨d,r3,v3⟩ := word b kind (by rw [v2,v1,List.length_append,low32_length,low32_length]; omega)
  obtain ⟨f,r4,v4⟩ := extend d s (by rw [v3,v2,v1,is]; simp only [List.length_append,low32_length,gnu,List.length_cons,List.length_nil]; omega)
  refine ⟨f,?_,by rw [v4,v3,v2,v1,is]⟩
  unfold head
  simp only [sum,sum',bind_ok,lift,e,r1,r2,r3,r4]

/-- **Bald's note has a header and then every merged property in order.** `at_` is the place in the file, which Bald takes from the section. -/
theorem note_written (places : Places) (s : bald_layout_merge_types.OutputSectionId) (ps : Slice Property) (at_ : Std.Usize)
    (found : Places.find places s = ok (some at_)) (small : total ps.val < 2^31) :
    ∃ w l, properties_note .X86_64 places (some ⟨s,ps⟩) = ok (some (at_,w)) ∧ Encodes ps.val l ∧ ∃ n : Std.U32, n.val = l.length ∧
      w.val = low32 4#u32 ++ low32 n ++ low32 5#u32 ++ gnu ++ l := by
  have top : 2^31+100 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨m,r1,v1⟩ := sizes ps ps.val 0 0#u64 rfl (by change 0+_ < _; omega)
  have v1 : m.val = total ps.val := by rw [v1]; exact Nat.zero_add _
  obtain ⟨v,r2,v2⟩ := head_run (Array.to_slice (Array.make 4#usize [71#u8,78#u8,85#u8,0#u8])) (by simp [Array.to_slice,Array.make,gnu])
    (UScalar.cast .U32 m) bald_elf_types.NT_GNU_PROPERTY_TYPE_0
  have sixteen : v.val.length = 16 := by rw [v2]; simp [low32_length,gnu]
  obtain ⟨w,l,r3,enc,v3⟩ := fills ps ps.val 0 v rfl (by omega)
  have little : bald_elf_types.Arch.big_endian .X86_64 = ok false := by simp [bald_elf_types.Arch.big_endian]
  have large : bald_elf_types.Arch.is_32bit .X86_64 = ok false := by simp [bald_elf_types.Arch.is_32bit]
  refine ⟨w,l,?_,enc,UScalar.cast .U32 m,?_,?_⟩
  · unfold properties_note
    simp only [core.option.Try.branch,bind_ok,found,large,little,iter,lift,r1,r2,r3]
  · rw [UScalar.cast_val_eq,v1,enc.length]
    exact Nat.mod_eq_of_lt (by change _ < 2^32; omega)
  · rw [v3,v2,show bald_elf_types.NT_GNU_PROPERTY_TYPE_0 = 5#u32 by simp [bald_elf_types.NT_GNU_PROPERTY_TYPE_0]]

/-! ## What a loader reads -/

/-- The file has these bytes at `p`. -/
def At (b : ByteArray) (p : Nat) (l : Bytes) : Prop := ∀ i (h : i < l.length), Relr.Elf.bytes b (p+i) = l[i].val

theorem At.split {b : ByteArray} {p : Nat} {x y : Bytes} (h : At b p (x++y)) : At b p x ∧ At b (p+x.length) y := by
  refine ⟨fun i lt => ?_,fun i lt => ?_⟩
  · rw [h i (by simp; omega),List.getElem_append_left lt]
  · have := h (x.length+i) (by simp; omega)
    rw [Nat.add_assoc,this,List.getElem_append_right (by omega)]
    congr 2; omega

theorem At.number {b : ByteArray} : ∀ {l : Bytes} {p : Nat}, At b p l → Relr.Elf.number b p l.length = Stub.unsigned l := by
  intro l
  induction l with
  | nil => intro p _; rfl
  | cons x l ih =>
    intro p h
    have step : Relr.Elf.number b p (l.length+1) = Relr.Elf.bytes b p + 256*Relr.Elf.number b (p+1) l.length := by
      simp only [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,List.map_cons,List.map_map,Relr.value,Nat.add_zero]
      congr 4
      funext i; simp only [Function.comp_apply]; congr 1; omega
    have first := h 0 (by simp)
    have rest : At b (p+1) l := fun i lt => by
      have := h (i+1) (by simp; omega)
      rw [show p+1+i = p+(i+1) by omega,this]; rfl
    rw [List.length_cons,step,ih rest,Stub.unsigned]
    congr 1

theorem At.word {b : ByteArray} {p : Nat} {x : Std.U32} (h : At b p (low32 x)) : Relr.Elf.number b p 4 = x.val := by
  have := h.number
  rwa [low32_length,low32,LeFields.value32] at this

/-- The bits that the merged properties give the processor features. -/
def promised (ps : List Property) : Nat := ((ps.find? fun p => decide (p.kind = 0xc0000002#u32)).map (·.value.val)).getD 0

theorem zeros (i : Nat) (h : i < [0#u8,0#u8,0#u8,0#u8].length) : ([0#u8,0#u8,0#u8,0#u8][i] : Std.U8).val = 0 := by
  match i,h with
  | 0,_ => rfl
  | 1,_ => rfl
  | 2,_ => rfl
  | 3,_ => rfl

theorem size_wide (p : Property) : 8+((size p).val+7)/8*8 = wide p := by unfold size wide; cases p.payload <;> rfl

theorem rows {b : ByteArray} {ps l} (h : Encodes ps l) (words : ∀ p ∈ ps, p.kind = 0xc0000002#u32 → p.payload = .Word) :
    ∀ {q}, At b q l → DriverGNUProperties.Rows b (q+l.length) q (promised ps) := by
  induction h with
  | nil => intro q _; exact .done
  | @cons p ps l x y _ ih =>
    intro q at_
    have ih := @ih (fun p mem => words p (List.mem_cons_of_mem _ mem))
    obtain ⟨own,rest⟩ := at_.split
    have long := encoded_length p x y
    unfold encoded at own
    obtain ⟨front,value⟩ := own.split
    obtain ⟨kind,size_⟩ := front.split
    rw [low32_length] at size_
    rw [List.length_append,low32_length,low32_length] at value
    rw [long] at rest
    have wide_ := size_wide p
    by_cases is : p.kind = 0xc0000002#u32
    · have word_ := words p List.mem_cons_self is
      simp only [payload,word_] at value
      obtain ⟨v,pad⟩ := value.split
      rw [low32_length] at pad
      have w : wide p = 16 := by simp [wide,word_]
      have bits_ : promised (p :: ps) = p.value.val := by simp [promised,is]
      rw [bits_]
      refine .feature ?_ (kind.word.trans (by rw [is]; rfl)) (size_.word.trans (by simp [size,word_])) v.word ?_
      · rw [List.length_append,long,w]; omega
      · intro i lt
        have := pad i lt
        rw [show q+12+i = q+(4+4)+4+i by omega,this]
        exact zeros i lt
    · have bits_ : promised (p :: ps) = promised ps := by simp [promised,is]
      rw [bits_]
      have tail := ih rest
      have len : q+(encoded p x y ++ l).length = q+wide p+l.length := by rw [List.length_append,long]; omega
      rw [len]
      refine .skip (n := (size p).val) (next := q+wide p) (fun e => is (UScalar.eq_of_val_eq (kind.word.symm.trans e))) size_.word (by omega) (by omega) ?_ tail
      intro i lt
      have none_ : p.payload = .Word := by
        by_contra no
        unfold size wide at lt
        cases e : p.payload <;> simp [e] at lt no
      simp only [payload,none_] at value
      obtain ⟨_,pad⟩ := value.split
      rw [low32_length] at pad
      have s4 : (size p).val = 4 := by simp [size,none_]
      have w : wide p = 16 := by simp [wide,none_]
      rw [s4,w] at lt
      have := pad i (by simp; omega)
      rw [s4,show q+8+4+i = q+(4+4)+4+i by omega,this]
      exact zeros i _

/-- **A loader reads the merged features from Bald's note**, if the file has the note at a place that the two headers name: `PT_GNU_PROPERTY` for the
note alone, and a `PT_NOTE` with the same alignment around it. -/
theorem note_seen (places : Places) (s : bald_layout_merge_types.OutputSectionId) (ps : Slice Property) (at_ : Std.Usize)
    (found : Places.find places s = ok (some at_)) (small : total ps.val < 2^31) (words : ∀ p ∈ ps.val, p.kind = 0xc0000002#u32 → p.payload = .Word) :
    ∃ w, properties_note .X86_64 places (some ⟨s,ps⟩) = ok (some (at_,w)) ∧ w.val.length = 16+total ps.val ∧
      ∀ (b : ByteArray) (v : SystemLink.View) (seg : Relr.Mapping.Segment) (flags : Nat), At b at_.val w.val →
        v.access.filter (·.1.kind == 0x6474e553) = [(seg,flags,8)] → v.offset b seg.vaddr seg.filesz = some at_.val → seg.filesz = w.val.length →
        (∃ n : Relr.Mapping.Segment, ∃ f, (n,f,8) ∈ v.access ∧ n.kind = 4 ∧ n.vaddr ≤ seg.vaddr ∧ seg.vaddr+seg.filesz ≤ n.vaddr+n.filesz) →
        DriverGNUProperties.Evidence b v (promised ps.val) := by
  obtain ⟨w,l,run,enc,n,vn,is⟩ := note_written places s ps at_ found small
  have len : w.val.length = 16+l.length := by rw [is]; simp [low32_length,gnu]; omega
  refine ⟨w,run,by rw [len,enc.length],fun b v seg flags bytes unique mapped long cover => ?_⟩
  rw [is] at bytes
  obtain ⟨head_,tail⟩ := bytes.split
  obtain ⟨front,own⟩ := head_.split
  obtain ⟨front,kind⟩ := front.split
  obtain ⟨name_,desc⟩ := front.split
  simp only [List.length_append,low32_length,gnu,List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd] at tail own kind desc
  have rows_ := rows enc words tail
  have eight : Relr.Elf.number b (at_.val+8) 8 = 0x00554e4700000005 := by
    have both : At b (at_.val+8) (low32 5#u32 ++ gnu) := by
      intro i lt
      by_cases h : i < (low32 5#u32).length
      · rw [List.getElem_append_left h]; exact kind i h
      · rw [List.getElem_append_right (by omega)]
        have small : i-4 < gnu.length := by rw [List.length_append,low32_length] at lt; rw [low32_length] at h; omega
        have := own (i-4) small
        rw [low32_length] at h
        simp only [low32_length]
        refine Eq.trans ?_ this
        congr 1; omega
    have := both.number
    rw [show (low32 5#u32 ++ gnu).length = 8 by simp [low32_length,gnu]] at this
    rw [this]; decide +kernel
  refine .note unique mapped cover (by omega) (name_.word.trans rfl) (desc.word.trans (by rw [vn]; omega)) eight ?_
  rw [show at_.val+seg.filesz = at_.val+16+l.length by omega]
  exact rows_

#print axioms note_written
#print axioms note_seen
end PropertyNote
