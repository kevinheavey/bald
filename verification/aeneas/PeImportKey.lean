import PeNameOrder
import PartialLoop
import ParseRun

/-! What Bald sorts the pieces of import tables by. Between two pieces of a DLL are only pieces of the same one, the front is before its imports, and the end
is behind them. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_section_order
open PartialLoop (bound pushed)
open ParseRun (same)
open PeNameOrder (text)
namespace PeImportKey

/-- The key of a piece: archive, DLL and role, and the member's name for an import. -/
def key (archive dll : List Std.U8) (role : Std.U8) (member : List Std.U8) : List Std.U8 :=
  archive ++ 0#u8 :: (dll ++ 0#u8 :: role :: if role = 1#u8 then member else [])

private theorem extended {v out : alloc.vec.Vec Std.U8} {s : Slice Std.U8} (ran : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok out) :
    out.val = v.val ++ s.val := by
  by_cases room : v.val.length+s.val.length ≤ Std.Usize.max
  · obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)
    cases same (run.symm.trans ran)
    exact is
  · have := out.property
    unfold alloc.vec.Vec.extend_from_slice at ran
    simp [room] at ran

theorem key_ok {archive dll member : Slice Std.U8} {role : Std.U8} {out} (ran : import_key.import_key archive dll role member = ok out) :
    out.val = key archive.val dll.val role member.val := by
  unfold import_key.import_key at ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨a,one,ran⟩ := bound ran
  obtain ⟨b,two,ran⟩ := bound ran
  obtain ⟨c,three,ran⟩ := bound ran
  obtain ⟨d,four,ran⟩ := bound ran
  obtain ⟨e,five,ran⟩ := bound ran
  have so_far : e.val = archive.val ++ 0#u8 :: (dll.val ++ [0#u8,role]) := by
    rw [pushed _ five,pushed _ four,extended three,pushed _ two,extended one]
    simp [alloc.vec.Vec.with_capacity]
  split at ran
  · rename_i is
    rw [extended ran,so_far]
    simp [key,is]
  · rename_i is
    cases same ran
    rw [so_far]
    simp [key,is]

/-! ## The order -/

/-- Keys in the order that Bald gives them. -/
def Upto (a b : List Std.U8) : Prop := text a b ≠ .gt

private theorem text_cons (x y : Std.U8) (a b : List Std.U8) : text (x::a) (y::b) = (compare x.val y.val).then (text a b) := by
  unfold text
  have : compare (x::a).length (y::b).length = compare a.length b.length := by
    simp only [List.length_cons]
    rcases Nat.lt_trichotomy a.length b.length with h | h | h
    · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]
    · rw [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr (by omega)]
    · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]
  rw [this]
  rfl

theorem upto_prefix (p : List Std.U8) {a b : List Std.U8} : Upto (p++a) (p++b) ↔ Upto a b := by
  induction p with
  | nil => rfl
  | cons x p ih => rw [List.cons_append,List.cons_append,Upto,text_cons,Nat.compare_eq_eq.mpr rfl]; exact ih

theorem upto_head {x y : Std.U8} {a b : List Std.U8} (h : Upto (x::a) (y::b)) : x.val ≤ y.val := by
  rw [Upto,text_cons] at h
  by_contra lt
  rw [Nat.compare_eq_gt.mpr (by omega)] at h
  exact h rfl

/-- **What is between two keys that begin alike begins like them.** -/
theorem between (p : List Std.U8) : ∀ {a c y : List Std.U8}, Upto (p++a) y → Upto y (p++c) → ∃ b, y = p++b ∧ Upto a b ∧ Upto b c := by
  induction p with
  | nil => exact fun one two => ⟨_,rfl,one,two⟩
  | cons x p ih =>
    intro a c y one two
    cases y with
    | nil => exact absurd rfl one
    | cons z y =>
      have eq : x = z := by have := upto_head one; have := upto_head two; scalar_tac
      subst eq
      obtain ⟨b,rfl,one,two⟩ := ih ((upto_prefix [x]).mp one) ((upto_prefix [x]).mp two)
      exact ⟨b,rfl,one,two⟩

private theorem until_zero : ∀ {a b c d : List Std.U8}, 0#u8 ∉ a → 0#u8 ∉ b → a ++ 0#u8 :: c = b ++ 0#u8 :: d → a = b ∧ c = d
  | [], [], _, _, _, _, h => ⟨rfl,by simpa using h⟩
  | [], y::b, _, _, _, hb, h => by simp only [List.nil_append,List.cons_append,List.cons.injEq] at h; exact absurd (by simp [h.1]) hb
  | x::a, [], _, _, ha, _, h => by simp only [List.nil_append,List.cons_append,List.cons.injEq] at h; exact absurd (by simp [h.1]) ha
  | x::a, y::b, _, _, ha, hb, h => by
    simp only [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,rfl⟩ := until_zero (fun m => ha (List.mem_cons_of_mem _ m)) (fun m => hb (List.mem_cons_of_mem _ m)) h.2
    exact ⟨by rw [h.1],rfl⟩

/-- **A DLL's pieces are together**: a key between two of them is of the same archive and DLL, with a role between theirs. No name has a zero byte. -/
theorem together {archive dll archive' dll' m m' m'' : List Std.U8} {r r' r'' : Std.U8} (a : 0#u8 ∉ archive) (d : 0#u8 ∉ dll) (a' : 0#u8 ∉ archive') (d' : 0#u8 ∉ dll')
    (one : Upto (key archive dll r m) (key archive' dll' r' m')) (two : Upto (key archive' dll' r' m') (key archive dll r'' m'')) :
    archive' = archive ∧ dll' = dll ∧ r.val ≤ r'.val ∧ r'.val ≤ r''.val := by
  have shape (r : Std.U8) (m : List Std.U8) : key archive dll r m = (archive ++ 0#u8 :: (dll ++ [0#u8])) ++ (r :: if r = 1#u8 then m else []) := by simp [key]
  rw [shape] at one two
  obtain ⟨b,is,one,two⟩ := between _ one two
  have is : archive' ++ 0#u8 :: (dll' ++ 0#u8 :: r' :: (if r' = 1#u8 then m' else [])) = archive ++ 0#u8 :: (dll ++ 0#u8 :: b) := by simpa [key] using is
  obtain ⟨same_archive,rest⟩ := until_zero a' a is
  obtain ⟨same_dll,rest⟩ := until_zero d' d rest
  subst rest
  exact ⟨same_archive,same_dll,upto_head one,upto_head two⟩

#print axioms key_ok
#print axioms together
end PeImportKey
