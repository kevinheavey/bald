import Classify
import Backend
import DynBackendMir
import DynScanMir

/-! Function results for arbitrary Rust relocation codes, addresses and flags.
The Arch correspondence is total. The discriminant check also proves that
two distinct targets cannot become equal after translation. -/
open Aeneas Aeneas.Std Result bald_output_dyn_relocs
namespace Relr.Dynamic.Backend.Extracted
open Wire (Arch layout)
abbrev Target := bald_elf_types.Arch

def target : Arch → Target
  | .X86_64 => .X86_64 | .X86 => .X86
  | .Aarch64 => .Aarch64 | .Aarch64Be => .Aarch64Be
  | .Arm => .Arm | .ArmBe => .ArmBe
  | .Riscv64 => .Riscv64 | .Riscv64Be => .Riscv64Be
  | .Riscv32 => .Riscv32 | .Riscv32Be => .Riscv32Be
  | .Sh4 => .Sh4 | .Sh4Be => .Sh4Be | .S390x => .S390x
  | .LoongArch64 => .LoongArch64 | .LoongArch32 => .LoongArch32
  | .Ppc64 => .Ppc64 | .Ppc64Be => .Ppc64Be | .Ppc64V1 => .Ppc64V1
  | .Ppc32 => .Ppc32 | .Sparc64 => .Sparc64 | .M68k => .M68k

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem families (a : Arch) :
    (target a).is_arm = ok (Mir.is_arm a) ∧ (target a).is_aarch64 = ok (Mir.is_aarch64 a) ∧
    (target a).is_ppc64 = ok (Mir.is_ppc64 a) ∧ (target a).is_sh4 = ok (Mir.is_sh4 a) ∧
    (target a).is_loongarch = ok (Mir.is_loongarch a) ∧ (target a).is_riscv = ok (Mir.is_riscv a) := by
  cases a <;> repeat' first | apply And.intro | rfl'

theorem reserved (a : Arch) :
    (do let r ← (target a).got_reserved; ok r.val) = ok (Scan.Mir.reserved a) := by
  cases a <;> simp only [target, bald_elf_types.Arch.got_reserved, bald_elf_types.Arch.is_aarch64,
    bald_elf_types.Arch.is_riscv, bald_elf_types.Arch.is_ppc64, bind_ok, ite_true,
    Bool.false_eq_true, ite_false] <;> rfl'

theorem lowByte (k : Std.U32) :
    (do let r ← bald_elf_sparc64.r_type k; ok r.val) = ok (Mir.r_type k.val) := by
  rw [bald_elf_sparc64.r_type, bind_ok]
  rfl

theorem scalarEq {ty} (x y : UScalar ty) :
    decide (x = y) = (x.val == y.val) := by
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv]

theorem pack (align p : Std.U64) (w : Nat) :
    bald_reloc.relr_packable align p = ok (Mir.relr_packable align.val p.val w) := by
  simp [bald_reloc.relr_packable, Mir.relr_packable, lift, scalarEq]
  split <;> simp_all

theorem prefixed (k : Std.U32) :
    bald_elf_ppc64.absolute34 k = ok (Mir.absolute34 k.val) := by
  simp [bald_elf_ppc64.absolute34, Mir.absolute34]
  split_ifs <;> simp_all

@[simp] theorem kindValue (k : BitVec 32) :
    (UScalar.mk k : Std.U32).val = k.toNat := rfl

theorem size (a : Arch) (k : Std.U32) :
    bald_reloc.size_site (target a) k = ok (Mir.size_site a k.val) := by
  cases a <;> simp [target, bald_reloc.size_site, Mir.size_site]
  all_goals first
    | split <;> simp_all [UScalar.eq_equiv]
    | rw [scalarEq, bald_elf_types.R_386_SIZE32]; rfl

theorem absolute (k : Std.U32) :
    bald_elf_ppc64.absolute_field k = ok (Mir.absolute_field k.val) := by
  simp [bald_elf_ppc64.absolute_field, prefixed, Mir.absolute_field]
  split
  · simp_all
  split <;> simp_all [UScalar.eq_equiv]
  split_ifs <;> simp_all


theorem eqTarget (a b : Arch) :
    bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq (target a) (target b) = ok (a == b) := by
  let lookup : List Arch := [.X86_64,.Aarch64,.Riscv64,.X86,.Riscv32,.Sh4,.Arm,.S390x,
    .LoongArch64,.LoongArch32,.Ppc64,.Ppc64V1,.Sparc64,.M68k,.Aarch64Be,.ArmBe,
    .Riscv64Be,.Riscv32Be,.Sh4Be,.Ppc32,.Ppc64Be]
  have back (t : Arch) :
      lookup[(read_discriminant (target t)).val.toNat]? = some t := by
    cases t <;> simp [target, Discriminant.read_discriminant, bald_elf_types.Arch.read_discriminant]
    all_goals rfl
  simp only [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq, Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    apply Option.some.inj
    rw [← back a, ← back b, h]
  · rintro rfl
    rfl

theorem tls (a : Arch) (k : Std.U32) :
    bald_reloc_scan.module_tls_word (target a) k = ok (Mir.module_tls_word a k.val) := by
  unfold bald_reloc_scan.module_tls_word
  rw [show bald_elf_types.Arch.Sparc64 = target .Sparc64 from rfl, eqTarget, bind_ok]
  simp [Mir.module_tls_word]
  split
  · split <;> simp_all [UScalar.eq_equiv]
  simp_all

theorem got (a : Arch) (k : Std.U32) :
    bald_reloc.got_address_site (target a) k = ok (Mir.got_address_site a k.val) := by
  unfold bald_reloc.got_address_site
  rw [show bald_elf_types.Arch.X86 = target .X86 from rfl,
    show bald_elf_types.Arch.S390x = target .S390x from rfl]
  simp [eqTarget, Mir.got_address_site, UScalar.eq_equiv, bald_elf_types.R_386_TLS_IE]
  split_ifs <;> simp_all
  split <;> simp_all [UScalar.eq_equiv]

theorem tp (a : Arch) (k : Std.U32) :
    bald_reloc_scan.tp_word (target a) k = ok (Mir.tp_word a k.val) := by
  unfold bald_reloc_scan.tp_word
  rw [show bald_elf_types.Arch.Ppc32 = target .Ppc32 from rfl,
    show bald_elf_types.Arch.Sparc64 = target .Sparc64 from rfl]
  simp only [tls, eqTarget, (families a).2.2.1, bald_elf_ppc64.R_PPC64_TPREL64,
    bald_elf_ppc32.R_PPC_TPREL32, Mir.tp_word, Mir.module_tls_word]
  split <;> simp_all [UScalar.eq_equiv]
  all_goals split_ifs <;> simp_all

/-- The two x86-64 ABIs agree on SIZE readers. The x32 address is
four bytes, so a wide absolute site cannot be a packed relative word. -/
theorem x32_sites (k : Std.U32) (lld : Bool) :
    bald_reloc.size_site .X32 k = ok (Mir.size_site .X86_64 k.val) ∧
    bald_elf_arch_dynamic.typed_relative_site .X32 lld k = ok (k.val == 1) ∧
    bald_reloc.relr_word_site .X32 k = ok (k.val != 1) := by
  have t (b : Bool) : bald_elf_arch_dynamic.typed_relative_site .X32 b k = ok (k.val == 1) := by
    cases b <;> simp [bald_elf_arch_dynamic.typed_relative_site, bald_elf_types.Arch.is_ppc64,
      bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq, Discriminant.read_discriminant,
      bald_elf_types.Arch.read_discriminant, UScalar.eq_equiv, bald_elf_types.R_X86_64_64]
    all_goals apply Bool.eq_iff_iff.mpr; simp
  refine ⟨?_, t lld, ?_⟩
  · exact size .X86_64 k
  · have h : core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch
        .X32 .X86_64 = ok true := by
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq, Discriminant.read_discriminant,
        bald_elf_types.Arch.read_discriminant]
    simp [bald_reloc.relr_word_site, t, h, bne]

theorem typed (a : Arch) (lld : Bool) (k : Std.U32) :
    bald_elf_arch_dynamic.typed_relative_site (target a) lld k =
      ok (Mir.typed_relative_site a lld k.val) := by
  unfold bald_elf_arch_dynamic.typed_relative_site
  have x32 : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq (target a) .X32 = ok false := by
    cases a <;> simp [target, bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,
      Discriminant.read_discriminant, bald_elf_types.Arch.read_discriminant]
  rw [show bald_elf_types.Arch.Sparc64 = target .Sparc64 from rfl]
  simp only [eqTarget, x32, bind_ok, (families a).2.2.1, absolute, bald_elf_sparc64.r_type,
    Mir.typed_relative_site, Mir.r_type]
  split
  · split <;> simp_all [UScalar.eq_equiv]
    split_ifs <;> simp_all
  split_ifs <;> simp_all

theorem neTarget (a b : Arch) :
    core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch
      (target a) (target b) = ok (a != b) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    eqTarget, bne]

theorem wide (a : Arch) (k : Std.U32) :
    bald_reloc.relr_word_site (target a) k = ok (Mir.relr_word_site a k.val) := by
  unfold bald_reloc.relr_word_site
  rw [show bald_elf_types.Arch.X86_64 = target .X86_64 from rfl]
  simp [neTarget, typed, Mir.relr_word_site, bald_elf_types.R_X86_64_32, UScalar.eq_equiv]
  cases a <;> simp [Mir.typed_relative_site]
  split <;> simp_all

theorem loaderWord (a : Arch) (k : Std.U32) :
    bald_reloc_scan.loader_type_word (target a) k = ok (Mir.loader_type_word a k.val) := by
  cases a <;> simp [target, bald_reloc_scan.loader_type_word, bald_elf_types.Arch.is_ppc64,
    bald_elf_types.Arch.is_loongarch, bald_elf_sparc64.r_type, bald_elf_sh4.R_SH_REL32,
    bald_elf_s390x.R_390_PC32DBL, scalarEq, Mir.loader_type_word, Mir.r_type, Mir.is_ppc64,
    Mir.is_loongarch]
  all_goals split <;> simp_all [UScalar.eq_equiv]
  all_goals split_ifs <;> simp_all

theorem loaderSite (a : Arch) (k : Std.U32) :
    bald_reloc.loader_type_site (target a) k = ok (Mir.loader_type_site a k.val) := by
  unfold bald_reloc.loader_type_site
  have x32 : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq (target a) .X32 = ok false := by
    cases a <;> simp [target, bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,
      Discriminant.read_discriminant, bald_elf_types.Arch.read_discriminant]
  have x86 : (target a).is_x86_64 = ok (a == .X86_64) := by cases a <;> rfl'
  rw [show bald_elf_types.Arch.X86 = target .X86 from rfl,
      show bald_elf_types.Arch.X86_64 = target .X86_64 from rfl,
      show bald_elf_types.Arch.Ppc32 = target .Ppc32 from rfl,
      show bald_elf_types.Arch.S390x = target .S390x from rfl]
  simp only [size, loaderWord, eqTarget, x32, x86, bind_ok, Bool.false_eq_true, ite_false, Mir.loader_type_site, bald_elf_types.R_386_PC32]
  split
  · simp_all
  cases a <;> simp_all [UScalar.eq_equiv]
  all_goals first
    | split <;> simp_all [UScalar.eq_equiv]
    | split_ifs <;> simp_all
  all_goals split <;> simp_all [UScalar.eq_equiv, show ∀ a b : Nat, decide (a ≤ b) = !decide (b < a) from by simp]

theorem own (a : Arch) (lld shared pie : Bool) :
    bald_got_types.tls.own_module_dynamic (target a) lld shared pie =
      ok (Mir.own_module_dynamic a lld shared pie) := by
  obtain ⟨arm,_,_,sh,loong,risc⟩ := families a
  simp only [bald_got_types.tls.own_module_dynamic, arm, sh, loong, risc, bind_ok,
    Mir.own_module_dynamic]
  split_ifs <;> simp_all

theorem weak (a : Arch) (lld : Bool) :
    bald_reloc_scan.nopie_weak_words (target a) lld = ok (Mir.nopie_weak_words a lld) := by
  cases a <;> cases lld <;> simp [bald_reloc_scan.nopie_weak_words, target,
    bald_elf_types.Arch.is_arm, bald_elf_types.Arch.is_loongarch,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq, Discriminant.read_discriminant,
    bald_elf_types.Arch.read_discriminant] <;> rfl'

theorem word (a : Arch) :
    ∃ w, (target a).word_size = ok w ∧ w.val = (layout a).t.width := by
  cases a <;> simp [target, bald_elf_types.Arch.word_size, bald_elf_types.Arch.is_32bit] <;> rfl

open bald_elf_arch_dynamic

theorem absCode (a : Arch) :
    ∃ c, r_abs64 (target a) = ok c ∧ c.val = (layout a).t.absolute := by
  cases a <;> simp only [target,r_abs64,dynamic,LOONGARCH64,LOONGARCH32,loongarch,
    bald_elf_loongarch.r_word, bald_elf_loongarch.r_tpoff, bald_elf_loongarch.r_tlsdesc,
    bald_elf_loongarch.r_dtpmod, bald_elf_loongarch.r_dtpoff,ite_false,ite_true,
    Bool.false_eq_true, bind_ok, Result.ok.injEq, exists_eq_left'] <;> rfl'

theorem unaligned (a : Arch) (lld : Bool) (p : Std.U64) :
    bald_reloc.unaligned_dynamic_word (target a) lld p =
      ok (Mir.unaligned_dynamic_word a lld p.val) := by
  obtain ⟨w, hw, val⟩ := word a
  unfold bald_reloc.unaligned_dynamic_word
  rw [show bald_elf_types.Arch.Sparc64 = target .Sparc64 from rfl]
  simp only [eqTarget, hw, core.num.U64.is_multiple_of, UScalar.is_multiple_of, val, bind_ok]
  cases a <;> cases lld <;> simp [target, Mir.unaligned_dynamic_word]
  all_goals exact Bool.eq_iff_iff.mpr (by simp)

theorem adjust (a : Arch) (lld : Bool) (p : Std.U64) (k : Std.U32) :
    (do let c ← unaligned_type (target a) lld p k; ok c.val) =
      ok (Mir.unaligned_type a lld p.val k.val) := by
  obtain ⟨w, hw, val⟩ := word a
  obtain ⟨c, hc, code⟩ := absCode a
  unfold unaligned_type
  rw [show bald_elf_types.Arch.Sparc64 = target .Sparc64 from rfl]
  simp only [neTarget, hw, hc, core.num.U64.is_multiple_of, UScalar.is_multiple_of,
    val, bind_ok, lift, (families a).2.2.1, bald_elf_ppc64.R_PPC64_ADDR32,
    bald_elf_ppc64.R_PPC64_ADDR16]
  cases a <;> cases lld <;> simp [target, Mir.unaligned_type, Mir.is_ppc64,
    UScalar.eq_equiv, code]
  all_goals split_ifs <;> simp_all

theorem symbolic (a : Arch) (k : Std.U32) :
    (do let c ← symbolic_type (target a) k; ok c.val) =
      ok (Mir.symbolic_type a k.val) := by
  obtain ⟨c,h,e⟩ := absCode a
  simp only [symbolic_type, loaderSite, bind_ok, Mir.symbolic_type, h]
  split <;> simp [e]

-- The m68k name R_68K_GOT32O only exists in #[cfg(test)]. Check the
-- production decoder itself for the code used by the scan fixtures.
open bald_elf_m68k in
theorem m68k :
    ∃ k : Std.U32, k.val = Scan.Mir.gotCode .M68k ∧
      classify k = ok (some (Op.GotOff, 4#usize)) := by
  refine ⟨10#u32, rfl, ?_⟩
  simp [classify]
  rw [show 10#u32 - 10#u32 = ok 0#u32 by rfl, bind_ok]
  simp [lift, classify.WIDTH, Array.index_usize]

#print axioms m68k
#print axioms families
#print axioms reserved
#print axioms lowByte
#print axioms scalarEq
#print axioms pack
#print axioms prefixed
#print axioms size
#print axioms x32_sites
#print axioms absolute
#print axioms eqTarget
#print axioms tls
#print axioms got
#print axioms tp
#print axioms typed
#print axioms neTarget
#print axioms wide
#print axioms loaderWord
#print axioms loaderSite
#print axioms own
#print axioms weak
#print axioms word
#print axioms absCode
#print axioms unaligned
#print axioms adjust
#print axioms symbolic
end Relr.Dynamic.Backend.Extracted
