import ParseSlim

/-! The header of a compressed section. If the reference can expand the section, the parser reads its size and its stream. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open bald_elf_abi (Shdr)
open bald_input_decompress (Stream compressed_stream)

theorem byte_get {l : List Std.U8} {i : Nat} (lt : i < l.length) : ((bytes l).get! i).toNat = l[i].val := by
  change (((bytes l).data)[i]!).toNat = _
  rw [getElem!_pos _ _ (by simpa [bytes] using lt)]
  simp [bytes,raw]

private theorem eight_list {l : List Std.U8} (long : 8 ≤ l.length) : unsigned (l.take 8).reverse =
    256*(256*(256*(256*(256*(256*(256*(256*0+l[0].val)+l[1].val)+l[2].val)+l[3].val)+l[4].val)+l[5].val)+l[6].val)+l[7].val := by
  match l,long with
  | a :: b :: c :: d :: e :: f :: g :: h :: t,_ => simp [unsigned]; omega

theorem big_ok {N : Std.Usize} {d p} {r : bald_binary_read.FixedRecord N} (at_ : At d p r) {k v}
    (h : bald_binary_read.FixedRecord.u64_be k r = ok v) : v.val = LinkFinish.bigEndian (bytes d.val) (p+k.val) 8 := by
  unfold bald_binary_read.FixedRecord.u64_be at h
  peel h with a eight
  obtain ⟨le,eq⟩ := eight_ok at_ eight
  rw [← same h]
  have value : (core.num.U64.from_be_bytes a).val = unsigned a.val.reverse := by
    rw [← Stub.little]
    have cast_ {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by subst n; rfl
    change ((BitVec.fromBEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toNat = _
    unfold BitVec.fromBEBytes
    rw [cast_,cast_,List.map_reverse]
  rw [value,eq]
  have room : p + k.val + 8 ≤ d.val.length := by have := at_.1; omega
  generalize p + k.val = q at room ⊢
  have here (i : Nat) (lt : i < 8) : ((bytes d.val).get! (q+i)).toNat = ((d.val.drop q)[i]'(by simp; omega)).val := by
    rw [byte_get (by omega),List.getElem_drop]
  unfold LinkFinish.bigEndian field
  have long : 8 ≤ (d.val.drop q).length := by simp; omega
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,List.foldl]
  rw [here 0 (by omega),here 1 (by omega),here 2 (by omega),here 3 (by omega),here 4 (by omega),here 5 (by omega),here 6 (by omega),here 7 (by omega)]
  exact eight_list long

theorem compressed_flag : bald_elf_types.SHF_COMPRESSED = ok 0x800#u64 := by
  unfold bald_elf_types.SHF_COMPRESSED; rfl

theorem loaded_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC; rfl

/-- An alignment that Bald takes. -/
def Round (a : Nat) : Prop := a = 0 ∨ ∃ n < 32, a = 2^n

theorem round_low {a : Nat} (h : Round a) : a ≤ 2147483648 := by
  obtain rfl | ⟨n,lt,rfl⟩ := h
  · omega
  · exact Nat.pow_le_pow_right (n := 2) (j := 31) (by decide) (by omega)

/-- What the header tells about the stream. -/
structure Streamed (raw : Slice Std.U8) (skip size tag : Nat) (lld : Bool) (s : Stream) : Prop where
  mode : s.lld = lld
  compression : s.ch_type.val = tag
  size : s.size.val = size
  rest : s.bytes.val = raw.val.drop skip

/-- The end of `compressed_stream` accepts a zlib or zstd stream with a sound alignment. -/
local macro "accept " h:ident round:ident supported:term : tactic => `(tactic| (
  peel $h with i3 top
  replace $h := (tested $h).resolve_left fun ⟨high,_⟩ => by
    have low := round_low $round
    rw [← same top] at high
    simp [core.num.U32.MAX,U32.rMax] at high
    omega
  obtain ⟨_,$h⟩ := $h
  have tag := Or.imp (UScalar.eq_equiv _ 1#u32).mpr (UScalar.eq_equiv _ 2#u32).mpr $supported
  obtain ⟨some_,$h⟩ | ⟨_,$h⟩ := tested $h
  · peel $h with b power
    replace $h := (tested $h).resolve_right fun ⟨no,_⟩ => no (by
      obtain zero | ⟨n,_,is⟩ := $round
      · exact absurd ((UScalar.eq_equiv _ 0#u64).mpr zero) (by simpa using some_)
      · rw [← same power]
        simp only [decide_eq_true_eq]
        exact ⟨n,is⟩)
    obtain ⟨_,$h⟩ := $h
    peel $h with b1 known
    rcases tag with one | two <;> [rw [one] at known; rw [two] at known] <;> cases same known <;> exact (same $h).symm
  · peel $h with b1 known
    rcases tag with one | two <;> [rw [one] at known; rw [two] at known] <;> cases same known <;> exact (same $h).symm))

theorem from_ok {raw s : Slice Std.U8} {n : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) raw { start := n } = ok s) :
    s.val = raw.val.drop n.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · rw [← same h]; simp
  · exact (failed h).elim

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem flagged_ok {raw : Slice Std.U8} {x : Shdr} {legacy lld r} (kind : x.sh_type.val ≠ 8) (flag : x.sh_flags.val &&& 0x800 ≠ 0)
    (long : 24 ≤ raw.val.length) (supported : number (bytes raw.val) 0 4 = 1 ∨ number (bytes raw.val) 0 4 = 2) (round : Round (number (bytes raw.val) 16 8))
    (h : compressed_stream raw x legacy false lld = ok r) :
    ∃ s a, r = .Ok (s,a) ∧ Streamed raw 24 (number (bytes raw.val) 8 8) (number (bytes raw.val) 0 4) lld s := by
  unfold compressed_stream at h
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => kind (by rw [no]; simp [bald_elf_types.SHT_NOBITS])
  obtain ⟨_,h⟩ := h
  peel h with i mask
  cases same (compressed_flag.symm.trans mask)
  peel h with i1 cut
  cases same cut
  have set_ : (x.sh_flags &&& 0x800#u64 != 0#u64) = true := by
    simp only [bne_iff_ne,ne_eq,UScalar.eq_equiv,UScalar.val_and]
    exact flag
  replace h := (tested h).resolve_right fun ⟨no,_⟩ => no set_
  obtain ⟨_,h⟩ := h
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
  obtain ⟨_,h⟩ := h
  first
    | (peel h with i2 again
       cases same again
       peel h with u _u
       replace h := (tested h).resolve_right fun ⟨no,_⟩ => no set_
       obtain ⟨_,h⟩ := h)
    | (peel h with i2 again
       cases same again
       replace h := (tested h).resolve_right fun ⟨no,_⟩ => no set_
       obtain ⟨_,h⟩ := h)
  peel h with o cut
  cases o with
  | none => have := record_none cut; simp at this; omega
  | some fr =>
    have at_ := record_ok cut
    peel h with r named
    cases same named
    peel h with cf go
    cases same go
    dsimp only at h
    peel h with t t_
    peel h with size size_
    peel h with align align_
    peel h with s from_
    have tag : t.val = number (bytes raw.val) 0 4 := by rw [u32_ok at_ t_]; simp
    have valid : t.val = 1 ∨ t.val = 2 := by rw [tag]; exact supported
    have round' : Round align.val := by rw [u64_ok at_ align_]; simpa using round
    refine ⟨⟨t,size,s,lld⟩,align,?_,rfl,tag,by rw [u64_ok at_ size_]; simp,from_ok from_⟩
    accept h round' valid

/-- The older form starts with these four bytes. -/
def zlibMark : List Std.U8 := [90#u8,76#u8,73#u8,66#u8]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem legacy_ok {raw : Slice Std.U8} {x : Shdr} {lld r} (kind : x.sh_type.val ≠ 8) (flag : x.sh_flags.val &&& 0x800 = 0)
    (long : 12 ≤ raw.val.length) (mark : raw.val.take 4 = zlibMark) (round : Round x.sh_addralign.val)
    (h : compressed_stream raw x true false lld = ok r) :
    ∃ s a, r = .Ok (s,a) ∧ Streamed raw 12 (LinkFinish.bigEndian (bytes raw.val) 4 8) 1 lld s := by
  unfold compressed_stream at h
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => kind (by rw [no]; simp [bald_elf_types.SHT_NOBITS])
  obtain ⟨_,h⟩ := h
  peel h with i mask
  cases same (compressed_flag.symm.trans mask)
  peel h with i1 cut
  cases same cut
  have clear : ¬(x.sh_flags &&& 0x800#u64 != 0#u64) = true := by
    simp only [bne_iff_ne,ne_eq,UScalar.eq_equiv,UScalar.val_and,Decidable.not_not]
    exact flag
  replace h := (tested h).resolve_left fun ⟨yes,_⟩ => clear yes
  obtain ⟨_,h⟩ := h
  first
    | (peel h with i2 again
       cases same again
       peel h with u _u
       replace h := (tested h).resolve_left fun ⟨yes,_⟩ => clear yes
       obtain ⟨_,h⟩ := h)
    | (peel h with i2 again
       cases same again
       replace h := (tested h).resolve_left fun ⟨yes,_⟩ => clear yes
       obtain ⟨_,h⟩ := h)
  peel h with o cut
  cases o with
  | none => have := record_none cut; simp at this; omega
  | some fr =>
    have at_ := record_ok cut
    peel h with o1 kept
    have there : o1 = some fr := by
      unfold core.option.Option.filter at kept
      peel kept with keep test
      suffices keep = true by rw [← same kept,this]; rfl
      unfold bald_input_decompress.compressed_stream.closure.Insts.CoreOpsFunctionFnOnceTupleShared2FixedRecord112Bool bald_input_decompress.compressed_stream.closure.Insts.CoreOpsFunctionFnOnceTupleShared2FixedRecord112Bool.call_once at test
      dsimp only at test
      peel test with a whole
      peel test with t cut_
      have is : t.val = zlibMark := by
        cases same whole
        simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut_
        split at cut_
        · rw [← same cut_]
          simp only [Slice.from_val,Array.to_slice,List.slice]
          rw [← mark,at_.2]
          simp [field,List.take_take]
        · exact (failed cut_).elim
      unfold core.array.equality.SliceArray.eq at test
      rw [is] at test
      exact (same (test.symm.trans (by simp [zlibMark,Std.Array.make,List.allM]; rfl)))
    subst there
    dsimp only at h
    peel h with size size_
    peel h with s from_
    have zlib' : bald_elf_types.ELFCOMPRESS_ZLIB.val = 1 := by simp [bald_elf_types.ELFCOMPRESS_ZLIB]
    refine ⟨⟨bald_elf_types.ELFCOMPRESS_ZLIB,size,s,lld⟩,x.sh_addralign,?_,rfl,zlib',by rw [big_ok at_ size_]; simp,from_ok from_⟩
    have valid : bald_elf_types.ELFCOMPRESS_ZLIB.val = 1 ∨ bald_elf_types.ELFCOMPRESS_ZLIB.val = 2 := .inl zlib'
    accept h round valid

#print axioms flagged_ok
#print axioms legacy_ok

end bald_input_parse
