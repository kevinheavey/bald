import CoffNames

/-! The name that `CoffObject::symbol_name` gives. -/
open Aeneas Aeneas.Std Result bald_coff
open LinkBytes (bytes)
open Relr.Elf (number)
open Stub (field)
open CoffRecords CoffSymbols CoffNames
namespace CoffSpelled
-- The two builds of the crate do not need the same steps.
set_option linter.unusedSimpArgs false

/-- A name ends at the first zero, so more bytes behind it change nothing. -/
theorem cut_more {l : List Std.U8} {n : Nat} (ends : 0#u8 ∈ l.take n) : cut l = cut (l.take n) := by
  unfold cut
  conv => lhs; rw [← List.take_append_drop n l]
  rw [List.takeWhile_append,ite_eq_right]
  intro whole
  have same := (List.takeWhile_sublist (l := l.take n) (· != 0#u8)).eq_of_length whole
  rw [← same] at ends
  simpa using List.all_eq_true.mp List.all_takeWhile _ ends

/-- **The name of a symbol is the one that the Lean linker reads.** -/
theorem symbol_name_exact {data : Slice Std.U8} {h : PeLink.Header} {place : Nat} {row : PeLink.Row} {s : bald_coff_types.Symbol} {obj : CoffObject}
    (is : obj.data = data) (start : obj.string_table_off.val = h.table+h.rows*h.width)
    (raw : s.name_raw.val = field data.val (h.row place) 8) (at_ : s.at.val = h.row place)
    (read : PeLink.rowAt (bytes data.val) h place = .ok row) (fits : h.row place+8 ≤ data.val.length) :
    ∃ v, CoffObject.symbol_name obj s = ok v ∧ row.name = text v.val := by
  obtain ⟨o,off,ov⟩ := offset_exact raw fits
  unfold CoffObject.symbol_name
  by_cases long : number (bytes data.val) (h.row place) 4 = 0
  · have found := long_read read long
    rw [ite_eq_left long] at ov
    obtain ⟨room,four,inside,ends,is_⟩ := long_text found
    cases o with
    | none => simp at ov
    | some i =>
    have iv : i.val = _ := Option.some.inj ov
    obtain ⟨p,p1,p2,pv⟩ := Straight.plusSize obj.string_table_off i (by scalar_tac)
    obtain ⟨u,run,uv⟩ := Stub.tail data p (by omega)
    obtain ⟨v,search,vv⟩ := until_exact u
    refine ⟨v,?_,?_⟩
    · obtain ⟨n,nv⟩ : ∃ n, i.val = n+1 := ⟨i.val-1,by omega⟩
      simp only [off,bind_ok,nv,p1,p2,lift,is,core.slice.index.Slice.index,run]
      exact search
    · rw [is_,vv,uv,pv,start,iv,cut_more ends]; rfl
  · rw [ite_eq_right long] at ov
    cases o with
    | some i => simp at ov
    | none =>
    have wide : (UScalar.cast .Usize s.at : Std.Usize).val = s.at.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le s.at.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
    obtain ⟨p,p1,p2,pv⟩ := Straight.plusSize (UScalar.cast .Usize s.at) 8#usize (by rw [wide]; scalar_tac)
    simp only [UScalar.ofNatCore_val_eq] at pv
    obtain ⟨u,run,uv⟩ := Stub.middle data (UScalar.cast .Usize s.at) p (by omega) (by omega)
    obtain ⟨v,search,vv⟩ := until_exact u
    refine ⟨v,?_,?_⟩
    · simp only [off,bind_ok,p1,p2,lift,is,core.slice.index.Slice.index,run]
      exact search
    · rw [vv,uv,short_name read long,field,wide,at_,pv,wide,at_,Nat.add_sub_cancel_left]

#print axioms symbol_name_exact
end CoffSpelled
