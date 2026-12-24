import ScanStatic
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! In a static link the full path reaches the GOT and TLS part unchanged. -/
namespace Scan.Static
open Scan.Forms
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The types of the accesses to thread-local variables that need no call. -/
def accesses : List Nat := [22,34,35,44,45,50]

theorem full_access (self : X86) (s : Full) (text : X86Section)
    (out : bald_reloc_scan_loop.demands.Demands) (site : bald_input_types.SectionRelocationId)
    (shared : s.cx.shared = false) (even : s.flags.val % 2 = 0) (kind : s.rtype.val ∈ accesses) :
    X86.full self s text out site = X86.record_got_need self s text out := by
  have own := interposable s even
  have no (n : Std.U32) (h : n.val ∉ accesses) : s.rtype ≠ n := fun e => h (e ▸ kind)
  have reject : X86.reject_pie_absolute self s = ok (.Ok false) := by
    unfold X86.reject_pie_absolute
    split
    · split
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  have leaves : X86.leaves_image self s = ok false := by
    unfold X86.leaves_image
    split
    · split
      all_goals first
        | (rename_i h; exact absurd h (no _ (by decide)))
        | simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  have weak : Full.settled_weak s text.executable = ok false := by
    simp only [Full.settled_weak,Full.shared,shared,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    have : ∀ n ∈ accesses, n ≠ 1 ∧ n ≠ 10 ∧ n ≠ 11 ∧ n ≠ 24 := by decide
    obtain ⟨a,b,c,d⟩ := this _ kind
    split
    · rfl
    · split
      · simp only [GF_UNDEFINED_WEAK,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
          lift,bind_ok,bind_tc_ok]
        split
        · split
          · rename_i h; exact absurd (congrArg (·.val) h) a
          · rename_i h; exact absurd (congrArg (·.val) h) b
          · rename_i h; exact absurd (congrArg (·.val) h) c
          · rename_i h; exact absurd (congrArg (·.val) h) d
          · rfl
        · rfl
      · rfl
  have pc : ¬s.rtype = bald_elf_types.R_X86_64_PC64 := by
    intro h
    rw [h] at kind
    revert kind
    simp [bald_elf_types.R_X86_64_PC64,accesses]
  unfold X86.full
  simp only [Full.shared,shared,reject,leaves,weak,own,pc,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
    core.result.Result.Insts.CoreOpsTry.branch]

end Scan.Static
