import LayoutBuiltinOrder
import LoopRun

/-! Where GNU ld's default script puts a section without memory: `nonalloc_tie` gives a listed one twice its position in the script, and every
other one the odd number right behind `.comment`. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_order bald_layout_builtin_order.bald_gnu_default_order
namespace StatementOrder

variable {σ : Type} [Foreign σ]

def comment : List Std.U8 := [46#u8,99#u8,111#u8,109#u8,109#u8,101#u8,110#u8,116#u8]
/-- The position of a name in the script. -/
def listed (script : List (Slice Std.U8)) (n : List Std.U8) : Option Nat := script.findIdx? (·.val == n)
/-- The place among the sections without memory. -/
def place (script : List (Slice Std.U8)) (n : List Std.U8) : Nat := match listed script n with
  | some k => 2 * k
  | none => 2 * (listed script comment).getD 0 + 1

theorem same (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  refine congrArg ok ?_
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
  exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

-- One overflow mode wraps where the other adds.
set_option linter.unusedSimpArgs false in
/-- `position` returns the first statement with the name. -/
theorem position_exact (t : Slice (Slice Std.U8)) (n : Slice Std.U8) :
    ∃ r, position t n = ok r ∧ r.map (·.val) = t.val.findIdx? (·.val == n.val) := by
  refine LoopRun.run (fun i : Std.Usize => position_loop.body t n i) t.val.length
    (fun k i => i.val = k ∧ ∀ j < k, ∀ s, t.val[j]? = some s → s.val ≠ n.val) (fun r => r.map (·.val) = t.val.findIdx? (·.val == n.val)) ?_ 0 0#usize
    ⟨rfl,fun j h => absurd h (Nat.not_lt_zero j)⟩
  rintro k i ⟨rfl,before⟩
  unfold position_loop.body
  by_cases lt : i.val < t.val.length
  · have more : i < Slice.len t := by scalar_tac
    have f : t.val[i.val]? = some t.val[i.val] := List.getElem?_eq_getElem lt
    generalize e : t.val[i.val] = s at f
    simp only [more,ite_true,LoopRun.peek f,bind_ok]
    simp only [same,bind_ok]
    by_cases eq : s.val = n.val
    · refine .inr ⟨some i,by simp [eq],?_⟩
      symm
      simp only [Option.map_some]
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨lt,by obtain ⟨_,g⟩ := List.getElem?_eq_some_iff.mp f; simp only [g,eq,beq_self_eq_true],fun j h => ?_⟩
      have := before j h _ (List.getElem?_eq_getElem (by omega))
      simpa using this
    · obtain ⟨next,plus,wrap,after⟩ := LoopRun.up i (by scalar_tac)
      refine .inl ⟨next,by simp [eq,plus,wrap,lift],lt,after,fun j h s' g => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact before j h s' g
      · rw [f] at g; obtain rfl := Option.some.inj g; exact eq
  · have more : ¬i < Slice.len t := by scalar_tac
    refine .inr ⟨none,by simp only [more,ite_false],?_⟩
    symm
    simp only [Option.map_none]
    rw [List.findIdx?_eq_none_iff]
    intro s mem
    obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp mem
    simpa using before j (by omega) _ (List.getElem?_eq_getElem h)

-- One overflow mode wraps where the other adds and multiplies.
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- `nonalloc_tie` always returns, whichever names the table of the script has. -/
theorem tie_exact {script : Std.Array (Slice Std.U8) 94#usize} (table : STATEMENTS (σ := σ) = ok script) (n : Slice Std.U8) :
    ∃ r, nonalloc_tie (σ := σ) n = ok r ∧ r.val = place script.val n.val := by
  have long : script.val.length = 94 := by simp
  have small {k : Nat} {m : List Std.U8} (h : listed script.val m = some k) : k < 94 := by
    have := (List.findIdx?_eq_some_iff_getElem.mp h).1
    omega
  have twice {i : Std.Usize} (h : i.val < 94) : ∃ r, 2#u8 * UScalar.cast .U8 i = ok r ∧ Std.U8.wrapping_mul 2#u8 (UScalar.cast .U8 i) = r ∧ r.val = 2 * i.val := by
    have c : (UScalar.cast .U8 i).val = i.val := by simp [UScalar.cast_val_eq]; omega
    have fits : (2#u8).val * (UScalar.cast .U8 i).val ≤ UScalar.max .U8 := by rw [c]; scalar_tac
    have run := Straight.mul 2#u8 (UScalar.cast .U8 i) fits
    have v := UScalar.mul_equiv 2#u8 (UScalar.cast .U8 i)
    have run' := run
    change UScalar.mul 2#u8 (UScalar.cast .U8 i) = _ at run'
    rw [run'] at v
    exact ⟨_,run,rfl,by rw [v.2.1,c]; rfl⟩
  have flat : (Array.to_slice script).val = script.val := by simp
  unfold nonalloc_tie place
  simp only [table,lift,bind_ok]
  obtain ⟨a,first,is⟩ := position_exact (Array.to_slice script) n
  rw [flat] at is
  rw [first,show listed script.val n.val = a.map (·.val) from is.symm]
  cases a with
  | some i =>
    obtain ⟨r,run,wrap,v⟩ := twice (i := i) (small (m := n.val) is.symm)
    exact ⟨r,by simp [run,wrap],v⟩
  | none =>
    obtain ⟨b,second,js⟩ := position_exact (Array.to_slice script) (Array.to_slice (Array.make 8#usize comment (by rfl)))
    rw [flat] at js
    have js : listed script.val comment = b.map (·.val) := js.symm
    unfold comment at second
    simp only [bind_ok,Option.map_none,second,js]
    cases b with
    | none => exact ⟨1#u8,by simp,rfl⟩
    | some i =>
      obtain ⟨r,run,wrap,v⟩ := twice (i := i) (small js)
      have := small js
      have fits : r.val + (1#u8).val ≤ UScalar.max .U8 := by rw [v]; scalar_tac
      have more := Straight.add r 1#u8 fits
      have v' := UScalar.add_equiv r 1#u8
      rw [more] at v'
      refine ⟨_,?_,v'.2.1.trans (by rw [v]; rfl)⟩
      simp only [run,wrap,more,bind_ok]
      try rfl

#print axioms position_exact
#print axioms tie_exact
end StatementOrder
