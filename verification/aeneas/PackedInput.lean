import LayoutBinClassify
import AlignUp
import Straight

/-! A file packs each placed section with the fields of its header. `ChunkPlaces.place_exact` says what `place` does with them. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_classify
open bald_layout_bin_chunks (PackedClass SecClass ChunkId)
open bald_layout_bin_chunks.lookup (ChunkLookup Input)
namespace PackedInput
-- The two builds of the crates do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The flags that an output section takes from an input: permissions, SHF_TLS, SHF_MERGE and SHF_X86_64_LARGE.
LLD mode adds the bits of the processor and the system. -/
def taken (lld : Bool) : BitVec 64 := (if lld then 4293919751#64 else 268436487#64) ||| 16#64

private theorem shift (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : 1#u64 <<< k = ok ⟨1#64 <<< k.toNat⟩ := Straight.shl _ _ h

private theorem flag_values : bald_elf_types.SHF_ALLOC = ok 2#u64 ∧ bald_elf_types.SHF_WRITE = ok 1#u64 ∧ bald_elf_types.SHF_EXECINSTR = ok 4#u64 ∧
    bald_elf_types.SHF_TLS = ok 1024#u64 ∧ bald_elf_types.SHF_MERGE = ok 16#u64 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold bald_elf_types.SHF_ALLOC; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_WRITE; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_EXECINSTR; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_TLS; rw [shift _ (by decide)]; rfl
  · unfold bald_elf_types.SHF_MERGE; rw [shift _ (by decide)]; rfl

/-- **An uncompressed section goes to `place` with its name, type, flags, alignment and size**, without the bytes that relaxation
deleted. Its class holds the run and the place in it that `place` returns. In LLD mode this is about sections that a script claims;
`classify` can give the others another type. -/
theorem packed_exact {chunks : bald_layout_bin_chunks.Chunks} {lookup : ChunkLookup} {obj : bald_input_types.ObjectFile}
    {sec : bald_input_types.InputSectionId} {title : Slice Std.U8} {rank : bald_layout_bin_script.ContribRank} {gone : bald_layout_placement.Deletions}
    {lld : Bool} {h : bald_elf_abi.Shdr} {n a : Std.U64} (mode : ChunkLookup.lld lookup = ok lld) (claimed : lld = true → ∃ i, bald_layout_bin_script.ContribRank.spec rank = ok (some i))
    (here : obj.sections.val[(UScalar.cast .Usize sec.section : Std.Usize).val]? = some h) (plain : obj.decompressed = none)
    (x86 : obj.e_machine = 62#u16) (deleted : bald_layout_placement.Deletions.total gone sec = ok n) (less : n.val ≤ h.sh_size.val)
    (align : a = core.cmp.impls.OrdU64.max h.sh_addralign 1#u64) (power : AlignUp.Power a) :
    ∃ size wx seen, size.val = h.sh_size.val - n.val ∧ wx.bv = h.sh_flags.bv &&& taken lld ∧
      ∀ chunk rel lookup' chunks', chunk.val < 2^32 - 6 →
        ChunkLookup.place lookup chunks ⟨⟨title,h.sh_type⟩,rank,h.sh_flags,wx,a,size⟩ seen (Slice.len obj.sections) = ok (.Ok (chunk,rel),lookup',chunks') →
          ∃ c id, pack_section chunks lookup obj sec (title,rank) gone false = ok (.Ok c,chunks',lookup') ∧ id.val = chunk.val ∧
            PackedClass.new (.Normal id rel) = ok c := by
  obtain ⟨fa,fw,fx,ft,fm⟩ := flag_values
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have look : Slice.index_usize obj.sections (UScalar.cast .Usize sec.section) = ok h := by
    rw [Slice.index_usize,Slice.getElem?_Usize_eq,here]
  have geometry : bald_input_types.ObjectFile.section_geometry obj (UScalar.cast .Usize sec.section) = ok (h.sh_size,a) := by
    unfold bald_input_types.ObjectFile.section_geometry
    simp only [plain,look,bind_ok,lift,align]
  obtain ⟨size,minus,minus',sizev⟩ := Straight.minus64 h.sh_size n less
  obtain ⟨seen,next,next',seenv⟩ := Straight.plusSize (UScalar.cast .Usize sec.section) 1#usize (by
    have := obj.sections.property; simp at this ⊢; scalar_tac)
  have two : core.num.U64.is_power_of_two a = ok true := by
    simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,(AlignUp.power_iff a).mpr power,decide_true]
  refine ⟨size,h.sh_flags &&& ((((((2#u64 ||| 1#u64) ||| 4#u64) ||| 1024#u64) ||| 16#u64) ||| if lld then 4293918720#u64 else 0#u64) ||| 268435456#u64),seen,sizev,?_,?_⟩
  · cases lld <;> rfl
  intro chunk rel lookup' chunks' few run
  obtain ⟨limit,max_,small⟩ : ∃ i, PackedClass.MAX_CHUNKS = ok i ∧ ¬(chunk ≥ i) := by
    obtain ⟨top,cut,cut',tv⟩ := Straight.minus32 core.num.U32.MAX 5#u32 (by decide)
    refine ⟨UScalar.cast .Usize top,by simp only [PackedClass.MAX_CHUNKS,PackedClass.NORMAL,cut,cut',lift,bind_ok],?_⟩
    have wide : 2^32 ≤ 2^UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega)
    have value : top.val = 2^32 - 6 := by rw [tv]; rfl
    rw [ge_iff_le,UScalar.le_equiv,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  have id_ : (UScalar.cast .U32 chunk : Std.U32).val = chunk.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show chunk.val < 2^32; omega)
  obtain ⟨c,packed⟩ : ∃ c, PackedClass.new (.Normal (UScalar.cast .U32 chunk) rel) = ok c := by
    obtain ⟨code,sum,sum',_⟩ := Straight.plus32 (UScalar.cast .U32 chunk) 5#u32 (by scalar_tac)
    have shr : rel >>> 32#i32 = ok (⟨rel.bv >>> 32⟩ : Std.U64) := Straight.shr rel _ (by decide)
    have shr' : Std.U64.wrapping_shr rel (IScalar.hcast .U32 32#i32) = ⟨rel.bv >>> 32⟩ := Straight.shrU64 rel _ (by decide)
    have less : UScalar.cast .Usize (UScalar.cast .U32 chunk : Std.U32) < limit := by
      have same : UScalar.cast .Usize (UScalar.cast .U32 chunk : Std.U32) = chunk := UScalar.eq_of_val_eq (by
        rw [UScalar.cast_val_eq,id_]; exact Nat.mod_eq_of_lt chunk.hBounds)
      rw [same]; exact Nat.lt_of_not_le small
    refine ⟨⟨code,UScalar.cast .U32 rel,UScalar.cast .U32 (⟨rel.bv >>> 32⟩ : Std.U64)⟩,?_⟩
    simp only [PackedClass.new,ChunkId.get,PackedClass.NORMAL,sum,sum',shr,shr',lift,bind_ok,uncurry,max_,Straight.holds _ less]
    try rfl
  refine ⟨c,UScalar.cast .U32 chunk,?_,id_,packed⟩
  have whole : bald_layout_bin_names.FoldedSection.classify pack_section.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU8
      title (obj,h) h.sh_type false = ok ⟨title,h.sh_type⟩ := by
    unfold bald_layout_bin_names.FoldedSection.classify; rfl
  have fits : chunk ≤ UScalar.cast .Usize core.num.U32.MAX := by
    have wide : 2^32 ≤ 2^UScalarTy.Usize.numBits :=
      Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp only [UScalarTy.numBits]; omega)
    have value : core.num.U32.MAX.val = 2^32 - 1 := rfl
    rw [UScalar.le_equiv,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  have kept : (if lld then do
        let o1 ← bald_layout_bin_script.ContribRank.spec rank
        ok (core.option.Option.is_none o1)
      else ok false) = ok false := by
    cases lld with
    | false => rfl
    | true =>
      obtain ⟨i,known⟩ := claimed rfl
      simp only [known,bind_ok,↓reduceIte,core.option.Option.is_none,Option.isNone_some]
  have hidden : (if lld then ok 4293918720#u64 else ok 0#u64 : Result Std.U64) = ok (if lld then 4293918720#u64 else 0#u64) := by
    cases lld <;> rfl
  unfold pack_section
  simp only [bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,look,geometry,deleted,minus,minus',mode,kept,whole,hidden,
    fa,fw,fx,ft,fm,bald_arithmetic.Pow2Alignment.new,two,next,next',lift,bind_ok,uncurry,Bool.false_eq_true,↓reduceIte,x86,global_simps,run,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,max_,small,Straight.holds _ fits,ChunkId.from_usize_unchecked,packed]

#print axioms packed_exact
end PackedInput
