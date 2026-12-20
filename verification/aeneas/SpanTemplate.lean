import SpanFront
import SpanRoute

/-! X139. Reserve an ELF TLS image, then append ordinary data or a GOT
entry to the very cursor returned by the template reservation. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans cursor
namespace LinkAllocation.Extracted

def Reserved (c : Cursor) (n a : Nat) (more : Std.U64)
    (out : core.result.Result Std.U64 String × Cursor) : Prop :=
  let bytes := max n 1
  let alignment := max a 8
  let q : Mir.Request := ⟨bytes,alignment⟩
  match out.1 with
  | .Err _ => out.2 = c ∧ ¬ Fits c.next.val c.end.val q
  | .Ok p =>
      Last (project c) bytes alignment p.val ∧
      p.val &&& 7 = 0 ∧ p.val &&& (a - 1) = 0 ∧
      out.2.next = c.next ∧ out.2.end = p ∧
      out.2.take more 8#u64 ⦃ second => Prefix out.2 more.val 8 second ⦄

private theorem clear (p d a : Nat) (pow : Mir.power a) (div : a ∣ d) (eq : p % d = 0) :
    p &&& (a - 1) = 0 := by
  have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero eq))
  obtain ⟨power,_⟩ := of_decide_eq_true pow
  rw [power,Nat.and_two_pow_sub_one_eq_mod,← power,zero]

theorem reservation (c : Cursor) (n a more : Std.U64) (pow : Mir.power a.val)
    (out : core.result.Result Std.U64 String × Cursor) (eq : result out = template c n a) :
    Reserved c n.val a.val more out := by
  obtain ⟨power,word,original⟩ := template_alignment _ pow
  obtain ⟨fit,safe⟩ := suffix_exact (project c) (max n.val 1) (max a.val 8) power
  unfold template at eq
  rw [← eq] at fit safe
  obtain ⟨answer,after⟩ := out
  cases answer with
  | Err _ => exact ⟨same after c safe,fit.mp rfl⟩
  | Ok p =>
    change Last _ _ _ _ ∧ project after = _ at safe
    obtain ⟨last,shape⟩ := safe
    simp only [project,Mir.Cursor.mk.injEq] at shape
    have endEq : after.end = p := UScalar.eq_of_val_eq shape.2
    have nextEq : after.next = c.next := UScalar.eq_of_val_eq shape.1
    refine ⟨last,clear p.val _ 8 (by decide) word last.2.1,
      clear p.val _ _ pow original last.2.1,nextEq,endEq,?_⟩
    exact appendExact after more 8#u64 (by rw [nextEq,endEq]; exact last.1)

theorem templateThenAppend (r d : Cursor) (n a more : Std.U64)
    (hr : r.next ≤ r.end) (hd : d.next ≤ d.end) (pow : Mir.power a.val) :
    Cursor.reserve_template r d n a ⦃ out =>
      alternate r out.2 = alternate r (r,d) ∧
      Reserved (selected r (r,d)) n.val a.val more (out.1,selected r out.2) ⦄ := by
  obtain ⟨out,run,unchanged,eq⟩ := returns (route r d n a hr hd)
  rw [run,WP.spec_ok]
  exact ⟨unchanged,reservation _ n a more pow _ eq⟩

#print axioms templateThenAppend

end LinkAllocation.Extracted
