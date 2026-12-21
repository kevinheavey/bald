import IdentChunks

open Aeneas Aeneas.Std Result ident alloc.vec
namespace Wasm.Identifier

theorem consume (xs : Octets) (it : Pairs) (v : Output)
    (width : it.width = 2#usize) (tail : it.rest.val = xs)
    (space : v.val.length + xs.length ≤ Std.Usize.max) :
    ∃ r, parse_hex_loop it v = ok r ∧ Decoded v.val xs r := by
  match xs with
  | [] => exact ⟨_,finish it v tail,⟨[],.empty,(List.append_nil _).symm⟩⟩
  | [x] => exact endDigit x it v width tail (by simp at space;omega)
  | x::y::ys =>
    obtain ⟨s,rest,read,data,w,remaining⟩ := nextPair it x (y::ys) width tail
    have code := double s x y data
    by_cases bad : pair x y = none
    · rw [bad] at code
      refine ⟨_,reject _ _ _ v read code,?_⟩
      simp only [Decoded,data]
      cases hx : nibble x with
      | none => exact badHead _ _ hx
      | some a =>
        cases hy : nibble y with
        | none => exact badSecond x y ys a hx hy
        | some b => simp [pair,hx,hy] at bad
    · cases hx : nibble x with
      | none => simp [pair,hx] at bad
      | some a =>
        cases hy : nibble y with
        | none => simp [pair,hx,hy] at bad
        | some b =>
          simp [pair,hx,hy] at code
          simp only [List.length_cons] at space
          obtain ⟨u,step,eq⟩ := put _ _ _ v _ read code (by omega)
          obtain ⟨r,run,out⟩ := consume ys rest u w remaining (by simp [eq];omega)
          refine ⟨r,step.trans run,?_⟩
          cases r with
          | Ok outBuf =>
            obtain ⟨bs,literal,bytes⟩ := out
            exact ⟨_,.cons hx hy literal,by simp [bytes,eq]⟩
          | Err e =>
            cases e with
            | InvalidHex pairBytes => exact later hx hy out
            | Unknown _ => exact False.elim out
termination_by xs

theorem literal (s : Slice Std.U8) :
    ∃ r, parse_hex s = ok r ∧ Decoded [] s.val r := by
  have spec := core.num.Usize.div_ceil.spec_bounds (Slice.len s) 2#usize (by decide)
  have existsCount : ∃ n, core.num.Usize.div_ceil (Slice.len s) 2#usize = ok n := by
    cases h : core.num.Usize.div_ceil (Slice.len s) 2#usize <;> simp_all
  obtain ⟨n,eq⟩ := existsCount
  obtain ⟨r,loopRun,out⟩ := consume s.val ⟨s,2#usize,by decide⟩
    (Vec.with_capacity Std.U8 n) rfl rfl (by change 0 + s.val.length ≤ _; rw [Nat.zero_add]; exact s.property)
  refine ⟨r,?_,out⟩
  simp only [parse_hex,eq,bind_ok,core.slice.Slice.chunks,
    dite_eq_left (by decide : 0 < (2#usize).val),loopRun]

#print axioms consume
#print axioms literal

end Wasm.Identifier
