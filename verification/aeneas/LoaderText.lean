import SystemLinkVersionBytes

/-! The claim's reader of a string stops at the first NUL. -/
open SystemLink (View)
open SystemLink.VersionBytes (Has)
open Relr
namespace LoaderText

theorem text_loop (b : ByteArray) : ∀ (w : List Nat) (n p : Nat) (out : List Nat), Has b p (w ++ [0]) → 0 ∉ w → p + n = max p b.size →
    (forIn (m := Id) (List.range' p n) out fun i out => if (Elf.bytes b i == 0) = true then .done out else .yield (Elf.bytes b i :: out)) = w.reverse ++ out
  | w, 0, p, out, has, solid, size => by
    cases w with
    | nil => rfl
    | cons c w =>
      have c_ : Elf.bytes b p = c := has 0 c rfl
      rw [Elf.bytes,dite_eq_right (by omega)] at c_
      exact absurd (List.mem_cons.2 (.inl c_)) solid
  | [], n+1, p, out, has, _, _ => by
    have zero : Elf.bytes b p = 0 := has 0 0 rfl
    rw [List.range'_succ,List.forIn_cons]
    simp only [zero,beq_self_eq_true,ite_true]; rfl
  | c :: w, n+1, p, out, has, solid, size => by
    have c_ : Elf.bytes b p = c := has 0 c rfl
    have no : (c == 0) = false := by simpa using fun h : c = 0 => solid (by simp [h])
    have rest := text_loop b w n (p+1) (c :: out) (fun i v h => by rw [show p+1+i = p+(i+1) by omega]; exact has (i+1) v h)
      (fun h => solid (List.mem_cons_of_mem _ h)) (by omega)
    rw [List.range'_succ,List.forIn_cons]
    simp only [c_,no,Bool.false_eq_true,ite_false,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact rest

/-- The claim's reader gets a text up to its NUL. -/
theorem text_here {b : ByteArray} {p : Nat} {w : List Nat} (has : Has b p (w ++ [0])) (solid : 0 ∉ w) : View.text b p = w := by
  have loop := text_loop b w (b.size-p) p [] has solid (by omega)
  have back := congrArg List.reverse loop
  rw [List.append_nil,List.reverse_reverse] at back
  unfold View.text
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  rw [show (b.size-p+1-1)/1 = b.size-p by omega]
  exact back

#print axioms text_here
end LoaderText
