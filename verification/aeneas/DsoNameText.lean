import DsoListed
import SystemLinkSymbols

/-! Names in the string table of a library, as the reference and as Bald read them. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open Stub (field)
open bald_dso_tables (spelled)
open Relr.Elf.Objects (Section)

/-- A name as the reference writes it: a character for each byte. -/
def letters (t : List Std.U8) : String := CoreLink.ofLetters (t.map (·.val))

theorem byte_at (d : List Std.U8) (i : Nat) (h : i < d.length) : Relr.Elf.bytes (LinkBytes.bytes d) i = d[i].val := by
  have one := LinkFields.number_unsigned d i 1 (by omega)
  have cut : field d i 1 = [d[i]] := by
    simp only [field]; rw [List.drop_eq_getElem_cons h]; rfl
  rw [cut] at one
  simpa [Relr.Elf.number,Relr.Store.read,Relr.value,Stub.unsigned] using one

theorem spelled_take (t : List Std.U8) : ∀ n, n < t.length → t[n]? = some 0#u8 → (∀ j < n, t[j]? ≠ some 0#u8) →
    t.takeWhile (· != 0#u8) = t.take n := by
  induction t with
  | nil => intro n h; cases h
  | cons b t ih =>
    intro n h zero before
    cases n with
    | zero => simp at zero; simp [zero]
    | succ n =>
      have b_ : b ≠ 0#u8 := fun e => before 0 (Nat.succ_pos _) (by simp [e])
      rw [List.takeWhile_cons,ite_eq_left (by simpa using b_),List.take_succ_cons,
        ih n (Nat.lt_of_succ_lt_succ h) (by simpa using zero) fun j hj => by simpa using before (j+1) (Nat.succ_lt_succ hj)]

/-- A name that the reference reads is the one that Bald reads, and ends inside the table. -/
theorem spelt_ok {d strtab : List Std.U8} {s : Section} (is : strtab = field d s.start s.size) {at_ : Nat} {list : List Nat}
    (run : Relr.Elf.Objects.nameAt (LinkBytes.bytes d) s at_ = .ok list) : at_ < strtab.length ∧ list = (spelled strtab at_).map (·.val) := by
  unfold Relr.Elf.Objects.nameAt Relr.Elf.Objects.stringAt at run
  obtain ⟨_,room,run⟩ := CoreLink.bind_ok.mp run
  have ends : s.start + s.size ≤ d.length := by
    by_contra far
    have : decide (s.start + s.size ≤ (LinkBytes.bytes d).size) = false := by simpa using far
    rw [this] at room; cases room
  cases stop : Relr.Elf.terminator (LinkBytes.bytes d) (s.start+at_) (s.start+s.size-(s.start+at_)) with
  | none => rw [stop] at run; cases run
  | some e =>
    rw [stop] at run
    obtain ⟨low,high,zero,before⟩ := (Relr.Elf.terminator_iff _ _ _ _).mp stop
    cases run
    have size : strtab.length = s.size := by rw [is]; simp [field]; omega
    have cell (j : Nat) (h : j < s.size) : strtab[j]? = some d[s.start+j] := by
      conv_lhs => rw [is]
      simp only [field,List.getElem?_take,ite_eq_left h,List.getElem?_drop]
      exact List.getElem?_eq_getElem (by omega)
    refine ⟨by omega,?_⟩
    have cut : spelled strtab at_ = (strtab.drop at_).take (e-(s.start+at_)) := by
      refine spelled_take _ _ (by rw [List.length_drop]; omega) ?_ fun j hj => ?_
      · rw [List.getElem?_drop,cell _ (by omega)]
        rw [byte_at _ _ (by omega)] at zero
        refine congrArg some (UScalar.eq_of_val_eq (Eq.trans ?_ zero))
        congr 2; omega
      · rw [List.getElem?_drop,cell _ (by omega)]
        intro z
        refine before (s.start+(at_+j)) (by omega) (by omega) ?_
        rw [byte_at _ _ (by omega),Option.some.inj z]; rfl
    rw [cut]
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_take,List.getElem?_drop]
    by_cases hj : j < e-(s.start+at_)
    · rw [List.getElem?_range hj,ite_eq_left hj,cell _ (by omega)]
      simp only [Option.map_some]
      rw [byte_at _ _ (by omega)]
      congr 3; omega
    · rw [ite_eq_right hj,List.getElem?_eq_none (by simpa using hj)]; rfl

theorem text_ok {d strtab : List Std.U8} {s : Section} (is : strtab = field d s.start s.size) {at_ : Nat} {n : String}
    (ok : SystemLink.nameText (LinkBytes.bytes d) s at_ = .ok n) : at_ < strtab.length ∧ n = letters (spelled strtab at_) := by
  unfold SystemLink.nameText at ok
  obtain ⟨list,run,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  obtain ⟨inside,rfl⟩ := spelt_ok is run
  exact ⟨inside,by unfold letters; rfl⟩

#print axioms text_ok

end bald_dynamic
