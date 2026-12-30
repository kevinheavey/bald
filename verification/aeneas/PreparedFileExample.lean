import PreparedFile
import ReplayWitness
import RunForward

/-! The object of `ReplayWitness`: two loaded sections with three relocations, for a local symbol and a global. The cache has nothing about it. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_pre bald_par RunForward
namespace PreparedFileExample
open ReplayWitness (file)

theorem cold : PreparedFile.Uncached (σ := Unit) () file := fun _ found _ asked => by
  have : ok none = ok found := asked
  exact (by simpa using this.symm)

theorem divide {a b : Nat} {ha hb} (h : b ≠ 0) : (num .Usize a ha / num .Usize b hb : Result Std.Usize) = ok (num .Usize (a/b) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m,run,is⟩ := (UScalar.div_spec (num .Usize a ha) (y := num .Usize b hb) (by rw [UScalar.ofNatCore_val_eq]; exact h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is]; simp only [UScalar.ofNatCore_val_eq]))
theorem remainder {a b : Nat} {ha hb} (h : b ≠ 0) : (num .Usize a ha % num .Usize b hb : Result Std.Usize) = ok (num .Usize (a%b) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)) := by
  obtain ⟨m,run,is⟩ := Straight.result (UScalar.rem_spec (num .Usize a ha) (y := num .Usize b hb) (by rw [UScalar.ofNatCore_val_eq]; exact h))
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is]; simp only [UScalar.ofNatCore_val_eq]))
theorem shifted {a n : Nat} {ha h} (low : n < 64) : (num .U64 a ha <<< num .Usize n h : Result Std.U64) = ok (num .U64 (a*2^n % 2^64) (Nat.mod_lt _ (by decide))) := by
  change UScalar.shiftLeft (num .U64 a ha) _ = _
  simp only [UScalar.shiftLeft,UScalar.ofNatCore_val_eq,UScalarTy.numBits,low,ite_true]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [UScalar.ofNatCore_val_eq]
  show ((num .U64 a ha).bv <<< n).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  show (num .U64 a ha).val * 2^n % 2^64 = _
  rw [UScalar.ofNatCore_val_eq]
theorem doubled {a : Nat} {ha} : (num .U64 a ha <<< 1#i32 : Result Std.U64) = ok (num .U64 (a*2 % 2^64) (Nat.mod_lt _ (by decide))) := by
  rw [Straight.shl _ _ (by decide)]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [UScalar.ofNatCore_val_eq]
  show ((num .U64 a ha).bv <<< 1).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  show (num .U64 a ha).val * 2^1 % 2^64 = _
  rw [UScalar.ofNatCore_val_eq]
theorem ones : core.num.U64.count_ones 8#u64 = 1#u32 ∧ core.num.U64.count_ones 0#u64 = 0#u32 := by
  constructor <;> exact UScalar.eq_of_val_eq (by simp [core.num.U64.count_ones]; rfl)
theorem top : (1#u32 <<< 31#i32 : Result Std.U32) = ok 2147483648#u32 := by
  rw [Straight.shl _ _ (by decide)]; rfl
theorem words : ((2 ⌈/⌉ 64 : Nat) = 1) ∧ ((4 ⌈/⌉ 64 : Nat) = 1) := by rw [Nat.ceilDiv_eq_add_pred_div,Nat.ceilDiv_eq_add_pred_div]; decide
theorem zeros32 : (default : Std.U32) = 0#u32 := rfl
theorem zeros64 : (default : Std.U64) = 0#u64 := rfl
theorem zerosEdge : (default : bald_gc_edges.GcEdge) = (0#u32 : Std.U32) := rfl

theorem ran : ∃ f, file_pre (σ := Unit) .alone () () file = ok (.Ok f) := by
  refine ⟨?_,?_⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [top,words,zeros32,zeros64,zerosEdge,List.replicate,List.set,divide,bald_elf_types.EM_ARM,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_GNU_RETAIN,bald_elf_types.SHF_GROUP,bald_elf_types.SHF_LINK_ORDER,bald_elf_types.SHF_MERGE,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_PROGBITS,remainder,shifted,doubled,ones,ReplayWitness.file,ReplayWitness.symbol,ReplayWitness.header,bald_gc_edges.EDGE_INDEX_LIMIT,bald_gc_edges.GcEdge.GLOBAL_BIT,bald_section_class.SHF_GNU_RETAIN,bald_section_class.SectionClass.ALLOC,bald_section_class.SectionClass.COPIED,bald_section_class.SectionClass.EH_FRAME,bald_section_class.SectionClass.GC_NAMED,bald_section_class.SectionClass.GC_PINNED,bald_section_class.SectionClass.MERGE,bald_section_class.SectionClass.NAMED,bald_section_class.SectionClass.SFRAME]
    rfl
/-- **The tables that `file_pre` returns come from a scan of both sections.** -/
theorem tables : ∃ f w, file_pre (σ := Unit) .alone () () file = ok (.Ok f) ∧ PreparedScan.Made file w f.edges ∧ f.referenced = w.referenced.words ∧
    group_companions file w.collectable.words = ok f.collectable := by
  obtain ⟨f,run⟩ := ran
  obtain ⟨w,made,referenced,_,_,companions,_⟩ := PreparedFile.file_made cold ReplayWitness.sound (fun si _ => ReplayWitness.under si) run
  exact ⟨f,w,run,made,referenced,companions⟩

#print axioms tables
end PreparedFileExample
