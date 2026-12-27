import DriverDriverEmulationScan

open Aeneas Aeneas.Std Result bald_args_types
namespace LinkReference.Equivalence.DriverDriverEmulation
open bald_driver_options scan.selected_pe_override.closure.Insts
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1000000

def Ending (s : Str) := s.val.getLast? ≠ some 101#u8 ∧ s.val.getLast? ≠ some 112#u8

def NoM (s : Str) := s.val[0]? = some 45#u8 → s.val[1]? ≠ some 109#u8

private theorem other {s : Str} (h : Ending s) : scan.pe_emulation s = ok false := by
  have a : s ≠ toStr "i386pep" := by rintro rfl; exact h.2 (by decide +kernel)
  have b : s ≠ toStr "i386pe" := by rintro rfl; exact h.1 (by decide +kernel)
  have c : s ≠ toStr "arm64pe" := by rintro rfl; exact h.1 (by decide +kernel)
  have d : s ≠ toStr "arm64ecpe" := by rintro rfl; exact h.1 (by decide +kernel)
  have e : s ≠ toStr "thumb2pe" := by rintro rfl; exact h.1 (by decide +kernel)
  simp [scan.pe_emulation,core.str.traits.PartialEqStr.eq,a,b,c,d,e]

private theorem ix (s : Str) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize,h]

private theorem named {s : Str} (h : Ending s) (hb : 3 ≤ s.val.length → Str.boundary s 3 = true) :
    ∃ t, scan.emulation_name .Gnu s = ok t ∧ Ending t := by
  simp only [scan.emulation_name,bind_ok,ite_true,core.str.Str.as_bytes]
  by_cases ge : Slice.len s ≥ 3#usize
  · have l : 3 ≤ s.val.length := by scalar_tac
    have hd : Ending (Slice.drop s 3#usize) := by
      unfold Ending
      simp only [Slice.getElem!_val_drop,List.getLast?_drop]
      split
      · simp
      · exact h
    have cut := hb l
    simp only [ite_eq_left ge,ix s 0#usize (by scalar_tac),ix s 1#usize (by scalar_tac),
      ix s 2#usize (by scalar_tac),bind_ok]
    repeat' split
    all_goals simp [core.str.Str.split_at,cut,hd,h]
  · simp [ge,h]

theorem quietAt {origin : ProgramDriver} {s : Str} (nm : NoM s) (h : Ending s) (hb : 3 ≤ s.val.length → Str.boundary s 3 = true) :
    QuietAt origin s := by
  have result : ∃ t, scan.emulation_name origin s = ok t ∧ Ending t := by
    cases origin
    all_goals first | exact named h hb | exact ⟨s, by simp [scan.emulation_name], h⟩
  obtain ⟨t,run,endt⟩ := result
  intro pe
  cases pe <;> simp only [CoreOpsFunctionFnTupleShared3Shared4StrBool.call,scan.pe_candidate,core.str.Str.as_bytes,bind_ok]
  all_goals
    by_cases ge : Slice.len s ≥ 2#usize
    · have l : 2 ≤ s.val.length := by scalar_tac
      simp only [ite_eq_left ge,ix s 0#usize (by scalar_tac),ix s 1#usize (by scalar_tac),bind_ok]
      repeat' split
      all_goals try solve | simp [run,other endt]
      rename_i _ a _ b
      change s.val[0] = 45#u8 at a
      change s.val[1] = 109#u8 at b
      exact False.elim (nm (by simp [a,show 0 < s.val.length by omega])
        (by simp [b,show 1 < s.val.length by omega]))
    · simp [ge,run,other endt]

theorem quiet {s : Str} (nm : NoM s) (h : Ending s) (hb : 3 ≤ s.val.length → Str.boundary s 3 = true) :
    Quiet s := quietAt nm h hb

#print axioms quiet
end LinkReference.Equivalence.DriverDriverEmulation
