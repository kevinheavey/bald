import PeDriverLldOptions

/-! The header bits that the options of a PE link add. -/
open Aeneas Aeneas.Std Result bald_pe_driver_lld_options
namespace PeCharacteristics

abbrev Pe := bald_args_pe.PeArgs

/-- The sum of the bits whose condition holds. -/
def total (bits : List (Bool × Nat)) : Nat := (bits.map fun (on,bit) => if on then bit else 0).sum

private theorem pick {α : Type} (c : Bool) (x y : α) : (if c then ok x else ok y : Result α) = ok (if c then x else y) := by
  cases c <;> rfl

/-- File characteristics: only for one processor, and copy to the swap file from a removable disk or the network. -/
def file (pe : Pe) : List (Bool × Nat) := [(pe.driver_uponly,0x4000),(pe.swaprun_cd,0x400),(pe.swaprun_net,0x800)]

theorem file_exact (pe : Pe) : ∃ bits, file_characteristics pe = ok bits ∧ bits.val = total (file pe) := by
  unfold file_characteristics
  simp only [pick,bind_ok]
  refine ⟨_,rfl,?_⟩
  unfold file
  generalize pe.driver_uponly = a, pe.swaprun_cd = b, pe.swaprun_net = c
  revert a b c
  decide +kernel

/-- LLVM's linkers mark programs as aware of terminal servers unless told otherwise, and never a DLL.
GNU ld marks either if asked. -/
def terminal (pe : Pe) (dll lld : Bool) : Bool :=
  if lld then !dll && pe.terminal_server_aware.getD true else pe.terminal_server_aware.getD false

/-- The bits of DllCharacteristics. Binding and isolation are refused by a bit, not allowed by one, and only
GNU ld writes that there is no exception handler. -/
def dll_bits (pe : Pe) (dll ld_lld : Bool) : List (Bool × Nat) :=
  let lld := pe.lld_link || ld_lld
  [(pe.header.app_container,0x1000),(pe.driver_wdm,0x2000),(!pe.header.allow_bind,0x800),(!pe.header.allow_isolation,0x200),
    (pe.header.integrity_check,0x80),(terminal pe dll lld,0x8000),(!lld && pe.no_seh,0x400)]

theorem dll_exact (pe : Pe) (dll ld_lld : Bool) :
    ∃ bits, dll_characteristics pe dll ld_lld = ok bits ∧ bits.val = total (dll_bits pe dll ld_lld) := by
  unfold dll_characteristics
  simp only [pick,lift,bind_ok]
  refine ⟨_,rfl,?_⟩
  unfold dll_bits terminal
  generalize pe.header.app_container = a, pe.driver_wdm = b, pe.header.allow_bind = c, pe.header.allow_isolation = d,
    pe.header.integrity_check = e, pe.terminal_server_aware = f, pe.lld_link = g, pe.no_seh = h
  rcases f with _ | f
  · revert a b c d e g h dll ld_lld
    decide +kernel
  · revert a b c d e f g h dll ld_lld
    decide +kernel

/-- With LLD's command line and none of the options that the Lean linker does not know, only three choices are left. -/
theorem dll_plain (pe : Pe) (dll ld_lld : Bool) (lld : pe.lld_link = true)
    (plain : pe.header.app_container = false ∧ pe.driver_wdm = false ∧ pe.header.integrity_check = false) :
    ∃ bits, dll_characteristics pe dll ld_lld = ok bits ∧ bits.val =
      (if !dll && pe.terminal_server_aware.getD true then 0x8000 else 0) + (if !pe.header.allow_bind then 0x800 else 0) +
        (if !pe.header.allow_isolation then 0x200 else 0) := by
  obtain ⟨bits,run,is⟩ := dll_exact pe dll ld_lld
  refine ⟨bits,run,is.trans ?_⟩
  simp only [total,dll_bits,terminal,lld,plain.1,plain.2.1,plain.2.2,Bool.true_or,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp; omega

/-- lld-link with `/tsaware:no` and `/allowisolation:no` -/
theorem plain_example (pe : Pe) : ∃ bits, dll_characteristics {pe with
      lld_link := true, driver_wdm := false, terminal_server_aware := some false
      header := {pe.header with app_container := false, integrity_check := false, allow_bind := true, allow_isolation := false}} false false = ok bits ∧
    bits.val = 0x200 :=
  dll_plain _ false false rfl ⟨rfl,rfl,rfl⟩

#print axioms file_exact
#print axioms dll_exact
#print axioms dll_plain
#print axioms plain_example
end PeCharacteristics
