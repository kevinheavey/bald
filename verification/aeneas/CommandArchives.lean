import CommandInputs
import NameFields

/-! `--exclude-libs`: Bald's `exclude` splits a list of archives where the reference does. -/
open Aeneas Aeneas.Std Result
open bald_args CommandWords CommandInputs NameFields
namespace CommandArchives

def separator (c : Char) : Bool := c == ',' || c == ':'

/-- The names in a list. -/
def archives (x : String) : List String := ((x.toList.splitOnP separator).filter (!·.isEmpty)).map String.ofList

/-- How many separators a word has. -/
def parting (w : String) : Nat := w.toList.countP separator

theorem archives_few (x : String) : (archives x).length ≤ parting x + 1 := by
  rw [archives,List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [parting]
  induction x.toList with
  | nil => simp
  | cons c cs ih =>
    rw [List.splitOnP_cons_eq_ite_modifyHead]
    split <;> rename_i h
    · simp [h]; omega
    · simp [h]; omega

theorem parting_append (a b : String) : parting (a ++ b) = parting a + parting b := by simp [parting]

abbrev raw (bs : List Std.U8) : List UInt8 := bs.map fun b => b.val.toUInt8

abbrev encoded (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

theorem encoded_text (cs : List Char) : (String.ofList cs).toByteArray.data.toList = encoded cs := by
  simp [String.toByteArray_ofList,List.utf8Encode,encoded]

theorem parting_size (w : String) : parting w ≤ w.utf8ByteSize := by
  refine List.countP_le_length.trans ?_
  have same := congrArg List.length (encoded_text w.toList)
  rw [String.ofList_toList,Array.length_toList] at same
  rw [← String.size_toByteArray,show w.toByteArray.size = _ from same]
  induction w.toList with
  | nil => simp
  | cons c cs ih =>
    have := Char.utf8Size_pos c
    have ih : cs.length ≤ (cs.flatMap String.utf8EncodeChar).length := ih
    rw [encoded,List.flatMap_cons,List.length_append,List.length_cons,String.length_utf8EncodeChar]
    omega

/-- A separator is a byte of its own, and of no other character. -/
theorem separator_bytes (c : Char) : if separator c then ∃ b ∈ [(44#u8 : Std.U8),58#u8], String.utf8EncodeChar c = [b.val.toUInt8]
    else ∀ u ∈ String.utf8EncodeChar c, u ≠ 44 ∧ u ≠ 58 := by
  by_cases small : c.toNat ≤ 127
  · have e : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
      have : c.val.toNat ≤ 127 := small
      simp only [String.utf8EncodeChar,this,ite_true]
      rfl
    split <;> rename_i h
    · simp only [separator,Bool.or_eq_true,beq_iff_eq] at h
      rcases h with rfl | rfl
      · exact ⟨44#u8,by simp,by decide +kernel⟩
      · exact ⟨58#u8,by simp,by decide +kernel⟩
    · simp only [separator,Bool.or_eq_true,beq_iff_eq,not_or] at h
      rw [e]
      intro u m
      rw [List.mem_singleton] at m
      subst m
      constructor
      · intro same
        have := congrArg UInt8.toNat same
        simp at this
        exact h.1 (Char.toNat_inj.mp (by change c.toNat = 44; omega))
      · intro same
        have := congrArg UInt8.toNat same
        simp at this
        exact h.2 (Char.toNat_inj.mp (by change c.toNat = 58; omega))
  · have no : separator c = false := by
      simp only [separator,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
      constructor <;> · rintro rfl; exact small (by decide)
    rw [no,ite_eq_right Bool.false_ne_true]
    intro u m
    have high : 128 ≤ u.toNat := by
      have big : ¬ c.val.toNat ≤ 0x7f := small
      simp only [String.utf8EncodeChar,big,ite_false] at m
      split at m
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
      split at m <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      · rcases m with rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
      · rcases m with rfl | rfl | rfl | rfl <;> simp only [UInt8.toNat_ofNat'] <;> omega
    constructor <;> · rintro rfl; exact absurd high (by decide)

private theorem split_run {α : Type} {p : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = false) (r : List α) :
    (l ++ r).splitOnP p = (r.splitOnP p).modifyHead (l ++ ·) := by
  induction l with
  | nil => rw [List.nil_append]; cases r.splitOnP p <;> rfl
  | cons x l ih =>
    rw [List.cons_append,List.splitOnP_cons_eq_ite_modifyHead,h x (by simp),ih fun y m => h y (by simp [m])]
    cases r.splitOnP p <;> rfl

private theorem split_same (cs : List Char) : ∀ bs : List Std.U8, raw bs = encoded cs →
    (bs.splitOnP (· ∈ [(44#u8 : Std.U8),58#u8])).map raw = (cs.splitOnP separator).map encoded := by
  induction cs with
  | nil => intro bs h; obtain rfl := List.map_eq_nil_iff.mp h; simp [encoded]
  | cons c cs ih =>
    intro bs h
    obtain ⟨l,r,rfl,el,er⟩ := List.map_eq_append_iff.mp (h.trans List.flatMap_cons)
    have ih := ih r er
    have facts := separator_bytes c
    rw [List.splitOnP_cons_eq_ite_modifyHead]
    split at facts <;> rename_i sep
    · obtain ⟨b,m,e⟩ := facts
      obtain ⟨d,l,rfl,ed,en⟩ := List.map_eq_cons_iff.mp (el.trans e)
      obtain rfl := List.map_eq_nil_iff.mp en
      obtain rfl := byte ed
      rw [sep,ite_eq_left rfl,List.cons_append,List.nil_append,List.splitOnP_cons_eq_ite_modifyHead,
        decide_eq_true m,ite_eq_left rfl,List.map_cons,List.map_cons,ih]
      rfl
    · have clear : ∀ x ∈ l, decide (x ∈ [(44#u8 : Std.U8),58#u8]) = false := by
        intro x m
        have := facts x.val.toUInt8 (el ▸ List.mem_map_of_mem m)
        simp only [List.mem_cons,List.not_mem_nil,or_false,decide_eq_false_iff_not]
        rintro (rfl | rfl)
        · exact this.1 (by decide)
        · exact this.2 (by decide)
      rw [ite_eq_right sep,split_run clear]
      revert ih
      cases r.splitOnP (· ∈ [(44#u8 : Std.U8),58#u8]) <;> cases cs.splitOnP separator <;>
        simp only [List.map_nil,List.map_cons,List.modifyHead,List.cons.injEq,and_imp,reduceCtorEq,imp_self]
      intro one two
      exact ⟨by simp only [raw,List.map_append]; rw [el]; simp only [encoded,List.flatMap_cons]; exact congrArg _ one,two⟩

/-- The fields between the bytes of the separators are the names. -/
theorem archives_fields {v : Str} {x : String} (t : Text v x) :
    (fields [44#u8,58#u8] v.val).map raw = (archives x).map (·.toByteArray.data.toList) := by
  have same := split_same x.toList v.val (t.bytes.symm.trans (by rw [← encoded_text,String.ofList_toList]))
  rw [archives,List.map_map,fields]
  have made : ((·.toByteArray.data.toList) ∘ String.ofList : List Char → List UInt8) = encoded := funext encoded_text
  rw [made]
  revert same
  generalize v.val.splitOnP _ = l
  generalize x.toList.splitOnP _ = r
  intro same
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at same
    | cons b r =>
      simp only [List.map_cons,List.cons.injEq] at same
      have ih := ih r same.2
      have empty : a = [] ↔ b = [] := by
        rw [← List.map_eq_nil_iff (f := fun b : Std.U8 => b.val.toUInt8),show a.map (fun b : Std.U8 => b.val.toUInt8) = _ from same.1]
        cases b with
        | nil => simp [encoded]
        | cons c b =>
          have : String.utf8EncodeChar c ≠ [] := by
            intro no; have := congrArg List.length no; rw [String.length_utf8EncodeChar] at this
            have := Char.utf8Size_pos c; simp at *
          simp [encoded,this]
      cases a with
      | nil => rw [empty.mp rfl]; simpa using ih
      | cons a _ =>
        cases b with
        | nil => exact absurd (empty.mpr rfl) (by simp)
        | cons c b => simpa using ⟨same.1,ih⟩

#print axioms archives_fields
end CommandArchives
