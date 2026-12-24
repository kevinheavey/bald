import OutputNames

/-! In GNU mode, callers of `output_name` first look for a few names that GNU ld's script lists without a dot. Small data has
output sections of its own only on other machines. -/
open Aeneas Aeneas.Std Result
namespace GnuNames
open bald_layout_default_names OutputNames
open LinkReserved (ascii)

private theorem w0 : ascii ".stub" = [46,115,116,117,98] := by decide
private theorem w1 : ascii ".debug_line." = [46,100,101,98,117,103,95,108,105,110,101,46] := by decide
private theorem w2 : ascii ".debug_line_end" = [46,100,101,98,117,103,95,108,105,110,101,95,101,110,100] := by decide
private theorem w3 : ascii ".gnu_extab" = [46,103,110,117,95,101,120,116,97,98] := by decide

private theorem starts (n p : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 n p =
    ok ((bytes p).isPrefixOf (bytes n)) := core.slice.Slice.starts_with_u8 n p

def extra : List Row := [⟨.alone,".stub",.Text⟩,⟨.starts,".debug_line.",.DebugLine⟩,⟨.alone,".debug_line_end",.DebugLine⟩,⟨.starts,".gnu_extab",.GnuExtab⟩]

private theorem collector_exact (n : Slice Std.U8) : gnu_extra_collector n = ok ((extra.find? (·.hits (bytes n))).map (·.output)) := by
  have a0 (h) : (Array.make 5#usize [46#u8,115#u8,116#u8,117#u8,98#u8] h).val.map UScalar.val = [46,115,116,117,98] := rfl
  have a1 (h) : bytes (Array.to_slice (Array.make 12#usize [46#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8,108#u8,105#u8,110#u8,101#u8,46#u8] h)) =
    [46,100,101,98,117,103,95,108,105,110,101,46] := rfl
  have a2 (h) : (Array.make 15#usize [46#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8,108#u8,105#u8,110#u8,101#u8,95#u8,101#u8,110#u8,100#u8] h).val.map
    UScalar.val = [46,100,101,98,117,103,95,108,105,110,101,95,101,110,100] := rfl
  have a3 (h) : bytes (Array.to_slice (Array.make 10#usize [46#u8,103#u8,110#u8,117#u8,95#u8,101#u8,120#u8,116#u8,97#u8,98#u8] h)) =
    [46,103,110,117,95,101,120,116,97,98] := rfl
  unfold gnu_extra_collector
  simp only [array_exact,starts,lift,bind_ok,extra,List.find?_cons,List.find?_nil,Row.hits,hit,w0,w1,w2,w3,a0,a1,a2,a3]
  cases bytes n == [46,115,116,117,98] with
  | true => rfl
  | false =>
    cases [46,100,101,98,117,103,95,108,105,110,101,46].isPrefixOf (bytes n) with
    | true => rfl
    | false =>
      cases bytes n == [46,100,101,98,117,103,95,108,105,110,101,95,101,110,100] with
      | true => rfl
      | false => cases [46,103,110,117,95,101,120,116,97,98].isPrefixOf (bytes n) <;> rfl

/-- `gnu_extra_output_name` finds the first of these rows, or leaves the name alone. -/
theorem gnu_exact (n : Slice Std.U8) : ∃ s, gnu_extra_output_name n = ok s ∧
    bytes s = ((extra.find? (·.hits (bytes n))).map fun r => ascii (spelled r.output)).getD (bytes n) := by
  unfold gnu_extra_output_name
  rw [collector_exact,bind_ok]
  cases extra.find? (·.hits (bytes n)) with
  | none => exact ⟨n,rfl,rfl⟩
  | some r => exact name_exact r.output

/-- x86-64 has no small data in GNU mode. -/
theorem small_exact (n : Slice Std.U8) (shared : Bool) : small_name n 62#u16 shared false = ok none := by
  have other : small_target 62#u16 = ok false := rfl
  unfold small_name
  simp only [other,bind_ok,Bool.false_eq_true,ite_false]

#print axioms gnu_exact
#print axioms small_exact
end GnuNames
