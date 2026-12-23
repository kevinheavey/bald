import ElfErrorPolicy

/-! Filter options without `-shared` are reported in the order and up to the limit of the driver. -/
open Aeneas Aeneas.Std Result bald_elf_error_policy
namespace FilteeErrors

set_option linter.unusedSimpArgs false

/-- One line for each option used, `-F` first. -/
def lines (filters auxiliary : List String) : List String :=
  (if filters = [] then [] else ["-F may not be used without -shared"]) ++ (if auxiliary = [] then [] else ["-f may not be used without -shared"])

/-- GNU ld stops at the first line. LLD stops when it would go past its limit, if that is not zero, and says so. -/
def reported (all : List String) : Option Nat → List String
  | none => all.take 1
  | some limit => if limit = 0 ∨ all.length ≤ limit then all else
      all.take limit ++ ["too many errors emitted, stopping now (use --error-limit=0 to see all errors)"]

/-- The bytes of the lines. -/
def text (all : List String) : List Std.U8 := (String.intercalate "\n" all).toByteArray.toList.map fun b => ⟨b.toBitVec⟩

theorem text_is (s : String) (h) : Slice.val (toStr s h) = text [s] := by
  simp [toStr,text]

theorem chunks_are (ss : List String) (h) : Slice.val (toStrChunks ss h) = text [String.join ss] := by
  rw [toStrChunks_eq,text_is]

theorem same_text (a b : List String) (h : String.intercalate "\n" a = String.intercalate "\n" b) : text a = text b := by
  rw [text,h]; rfl

/-- An error is given exactly if a filter option is used without `-shared`, with the lines which the driver prints. -/
theorem filtees_exact (shared : Bool) (filters auxiliary : Slice String) (limit : Option Std.Usize) :
    (check_filtees shared filters auxiliary limit = ok (.Ok ()) ∧ (shared = true ∨ filters.val = [] ∧ auxiliary.val = [])) ∨
    (∃ message, check_filtees shared filters auxiliary limit = ok (.Err message) ∧ shared = false ∧ (filters.val ≠ [] ∨ auxiliary.val ≠ []) ∧
      Slice.val message = text (reported (lines filters.val auxiliary.val) (limit.map (·.val)))) := by
  cases shared with
  | true => exact .inl ⟨rfl,.inl rfl⟩
  | false =>
    have e1 : core.slice.Slice.is_empty filters = ok (decide (filters.val = [])) := by
      simp [core.slice.Slice.is_empty]
    have e2 : core.slice.Slice.is_empty auxiliary = ok (decide (auxiliary.val = [])) := by
      simp [core.slice.Slice.is_empty]
    have one (line : String) : reported [line] (limit.map (·.val)) = [line] := by
      cases limit with
      | none => rfl
      | some n => simp only [Option.map_some,reported,List.length_singleton]; rw [ite_eq_left (by omega)]
    simp only [check_filtees,Bool.false_eq_true,ite_false,e1,e2,bind_ok,bind_tc_ok,decide_eq_true_eq]
    by_cases h1 : filters.val = [] <;> by_cases h2 : auxiliary.val = [] <;>
      simp only [h1,h2,decide_true,decide_false,Bool.false_eq_true,not_true,not_false_iff,ite_true,ite_false,lines,List.nil_append,List.append_nil,one]
    · exact .inl ⟨trivial,.inr ⟨trivial,trivial⟩⟩
    · exact .inr ⟨_,rfl,trivial,.inr h2,text_is _ _⟩
    · exact .inr ⟨_,rfl,trivial,.inl h1,text_is _ _⟩
    · refine .inr ?_
      cases limit with
      | none => exact ⟨_,rfl,trivial,.inl h1,text_is _ _⟩
      | some n =>
        by_cases one : n.val = 1
        · simp only [Option.map_some,one]
          refine ⟨_,rfl,trivial,.inl h1,(chunks_are _ _).trans (same_text _ _ (by decide +kernel))⟩
        · have all : n.val = 0 ∨ 2 ≤ n.val := by omega
          simp only [Option.map_some,reported,List.cons_append,List.nil_append,List.length_cons,List.length_nil,Nat.reduceAdd,all,ite_true]
          exact ⟨_,rfl,trivial,.inl h1,(chunks_are _ _).trans (same_text _ _ (by decide +kernel))⟩

#print axioms filtees_exact

end FilteeErrors
