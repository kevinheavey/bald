import LibraryReference
import LinkReferenceJob
import Straight

/-! The usual places of libraries on x86-64. Both programs look there after the directories of the command. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
open LinkReference.Command LinkReference.ScriptSource LibraryReference
namespace LibraryDirs

private theorem bytes (w : String) (h) : Bytes (toStr w h) w := by
  have back : ∀ x : UInt8, UInt8.ofNat (⟨x.toBitVec⟩ : Std.U8).val = x := fun x => UInt8.ofNat_toNat
  simp only [Bytes,toStr,Slice.from_val,List.map_map,Function.comp_def,ByteArray.toList_eq_data]
  exact (List.map_congr_left fun x _ => back x).trans (List.map_id _)

/-- Bald and the reference have the same places in the same order. -/
theorem system_dirs : ∃ a, bald_input_selection.x86_64_dirs = ok a ∧
    List.Forall₂ Bytes a.val ((standardDirs .x86).map (rooted "")) := by
  have names : (standardDirs .x86).map (rooted "") = ["/usr/local/lib/x86_64-linux-gnu","/lib/x86_64-linux-gnu",
      "/usr/lib/x86_64-linux-gnu","/usr/lib/x86_64-linux-gnu64","/usr/local/lib64","/lib64","/usr/lib64","/usr/local/lib",
      "/lib","/usr/lib","/usr/x86_64-linux-gnu/lib64","/usr/x86_64-linux-gnu/lib"] := by decide +kernel
  rw [names]
  refine ⟨_,rfl,?_⟩
  repeat' constructor
  all_goals exact bytes _ _

/-! ## The order of a search -/

/-- The directory that the answer stands for. -/
def pick {α : Type} (listed usual : List α) : bald_input_selection.Directory → Option α
  | .Given n => listed[n.val]?
  | .Usual n => usual[n.val]?

private theorem less {x y : Std.Usize} (h : y.val ≤ x.val) :
    ∃ i : Std.Usize, i.val = x.val - y.val ∧ x - y = ok i ∧ x.wrapping_sub y = i := by
  obtain ⟨i,run,iv⟩ := Straight.result (Usize.sub_spec (x := x) (y := y) (by scalar_tac))
  have iv : i.val = x.val - y.val := by scalar_tac
  refine ⟨i,iv,run,UScalar.eq_of_val_eq ?_⟩
  have small := x.hBounds
  have low := y.hBounds
  have big : UScalar.size .Usize = 2 ^ UScalarTy.Usize.numBits := UScalar.size_def _
  refine (UScalar.wrapping_sub_val_eq x y).trans ?_
  rw [show x.val + (UScalar.size .Usize - y.val) = (x.val - y.val) + UScalar.size .Usize by omega,
    Nat.add_mod_right,iv]
  exact Nat.mod_eq_of_lt (by omega)

private theorem order {α F : Type} (own usual scripts : List α) (tell : core.ops.function.FnOnce F Unit Std.Usize) (f : F)
    {count first listed : Std.Usize} (tells : tell.call_once f () = ok count) (many : count.val = usual.length)
    (mine : first.val = own.length) (all : listed.val = (own ++ scripts).length) (n : Std.Usize) :
    ∃ r, bald_input_selection.directory tell n first listed f = ok r ∧
      r.bind (pick (own ++ scripts) usual) = (own ++ usual ++ scripts)[n.val]? := by
  unfold bald_input_selection.directory
  rw [List.length_append] at all
  by_cases a : n < first
  · refine ⟨_,by simp only [a,ite_true]; rfl,?_⟩
    have : n.val < own.length := by scalar_tac
    simp only [Option.bind_some,pick]
    rw [List.append_assoc,List.getElem?_append_left this,List.getElem?_append_left this]
  obtain ⟨i,iv,run,wrap⟩ := less (x := n) (y := first) (by scalar_tac)
  have past : own.length ≤ n.val := by scalar_tac
  by_cases b : i < count
  · refine ⟨_,by simp only [a,ite_false,tells,run,wrap,lift,bind_ok,bind_tc_ok,b,ite_true]; rfl,?_⟩
    have : n.val - own.length < usual.length := by scalar_tac
    simp only [Option.bind_some,pick]
    rw [List.append_assoc,List.getElem?_append_right past,List.getElem?_append_left this,iv,mine]
  obtain ⟨j,jv,run',wrap'⟩ := less (x := n) (y := count) (by scalar_tac)
  have behind : usual.length ≤ n.val - own.length := by scalar_tac
  have last : (own ++ usual ++ scripts)[n.val]? = scripts[n.val - own.length - usual.length]? := by
    rw [List.append_assoc,List.getElem?_append_right past,List.getElem?_append_right behind]
  rw [last]
  by_cases c : j < listed
  · refine ⟨_,by simp only [a,ite_false,tells,run,wrap,run',wrap',lift,bind_ok,bind_tc_ok,b,c,ite_true]; rfl,?_⟩
    simp only [Option.bind_some,pick]
    rw [List.getElem?_append_right (by omega),jv]
    congr 1
    omega
  · refine ⟨none,by simp only [a,ite_false,tells,run,wrap,run',wrap',lift,bind_ok,bind_tc_ok,b,c],?_⟩
    rw [List.getElem?_eq_none (by scalar_tac)]
    rfl

/-- `directory` gives these directories one after another, and then none, if it gets the right numbers of them. -/
def Listed {α : Type} (own usual scripts dirs : List α) : Prop :=
  ∀ (F : Type) (tell : core.ops.function.FnOnce F Unit Std.Usize) (f : F) (count first listed : Std.Usize),
    tell.call_once f () = ok count → count.val = usual.length → first.val = own.length → listed.val = (own ++ scripts).length →
      ∀ n, ∃ r, bald_input_selection.directory tell n first listed f = ok r ∧ r.bind (pick (own ++ scripts) usual) = dirs[n.val]?

/-- **The order of the directories.** Those of the command come first, then the usual ones, then those of scripts. The
numbers go through all of them, and end behind the last one. -/
theorem directory_order {α : Type} (own usual scripts : List α) : Listed own usual scripts (own ++ usual ++ scripts) := by
  intro F tell f count first listed tells many mine all n
  exact order own usual scripts tell f tells many mine all n

#print axioms system_dirs
#print axioms directory_order
end LibraryDirs
