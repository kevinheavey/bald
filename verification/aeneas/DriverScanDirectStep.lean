import ScanLoop

/-! The static path through scan_relocation. With no interposition or
IFUNCs the class has no RC_SYMBOL. In particular this path does not
require keep_slots = false (scan_pre sets it for fixed addresses). -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanDirect
open Scan.Static bald_reloc_scan_loop bald_reloc_records
variable {σ : Type} [Foreign σ] [Calls σ]

theorem step (x : X86 (σ := σ)) (absolute : Bool)
    (table : _root_.bald_reloc_scan_x86_64_classes.build_rclass false false false false absolute = ok x.classes)
    (cx : FileCx (σ := σ)) (direct : cx.common.gnu_hidden_calls = false)
    (j : Std.Usize) (text : X86Section) (out : demands.Demands)
    {rows : Relocations} {i : Std.Usize} {r : bald_elf_abi.Rela}
    (got : Relocations.get rows i = ok (some r)) (pc : (row r).code = 2) :
    scan_relocation false (target (σ := σ)) x text cx (j,rows,i) true out = ok (.Ok 1#usize,x,text,out) := by
  have lt : i.val < count rows := by
    by_contra over
    rw [past rows i over] at got
    simp at got
  obtain ⟨y,here,scratch⟩ := Scan.Static.read rows i lt
  have sameRow : y = r := by simpa using here.symm.trans got
  subst y
  obtain ⟨_,at_⟩ := scratch none
  obtain ⟨t,built,lookup⟩ := Scan.Classes.static_class false absolute
  have same : t = x.classes := by simpa using built.symm.trans table
  have classValue : Scan.Classes.look x.classes (row r).code = 17 := by
    rw [← same,pc,lookup]; decide
  obtain ⟨c,cls,value⟩ := known x cx.obj r (by rw [classValue])
  have eq : c = 17#u8 := UScalar.eq_of_val_eq (value.trans classValue)
  subst c
  have abs64 : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_ABS64 = ok 2#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_ABS64]
    rw [Straight.shl _ _ (by decide)]; rfl
  have full : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL = ok 8#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL]
    rw [Straight.shl _ _ (by decide)]; rfl
  have pie : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS = ok 4#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS]
    rw [Straight.shl _ _ (by decide)]; rfl
  have symbol : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_SYMBOL = ok 128#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_SYMBOL]
    rw [Straight.shl _ _ (by decide)]; rfl
  have abs : X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute x 17#u8 = ok false := by
    simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute,abs64,lift,bind_ok]
    rfl
  have need : X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves x cx 17#u8 = ok false := by
    simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves,full,pie,symbol,direct,lift,bind_ok]
    rfl
  unfold scan_relocation
  cases skipped : skipPC false cx r <;>
    simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,
      Bool.false_eq_true,ite_false,classify_exact _ _ _ _ _ cls,skipped,ite_true,quiet_debug,
      core.result.Result.Insts.CoreOpsTry.branch,abs,need]

#print axioms step
end LinkReference.Equivalence.DriverScanDirect
