import Straight
import LayoutBuiltinOrder

/-! Which names GNU ld's default script has. The test returns for every name, and `.data.rel.ro` and `.bss.rel.ro` are among
them, because the script takes everything that starts with `.data.` or `.bss.`. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order.bald_layout_default_names
namespace ScriptNames

/-- The call returns. -/
def Total {α : Type} (m : Result α) : Prop := ∃ x, m = ok x

private theorem bind_total {α β : Type} {m : Result α} {f : α → Result β} (h : Total m) (g : ∀ x, Total (f x)) : Total (m >>= f) := by
  obtain ⟨x,run⟩ := h
  obtain ⟨y,go⟩ := g x
  exact ⟨y,(Straight.pass run _).trans go⟩

private theorem either {α : Type} {c : Prop} [Decidable c] {x y : Result α} (yes : c → Total x) (no : Total y) : Total (if c then x else y) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no

private theorem compared {a b : Slice Std.U8} {k : Std.Usize} (e : Slice.len a = k) (y : b.val.length = k.val) :
    Total (core.intrinsics.slice_prefix_mismatch a b k) := by
  have x : a.val.length = k.val := by rw [← e]; simp
  obtain ⟨i,run,_⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec a b k (by simp [Slice.length,x]) (by simp [Slice.length,y]))
  exact ⟨i,run⟩

private theorem equal (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b =
    ok (a.val.map UScalar.val == b.val.map UScalar.val) := core.slice.cmp.PartialEqSlice.eq_u8 a b

private theorem starts_total (a b : Slice Std.U8) : Total (core.slice.Slice.starts_with core.cmp.PartialEqU8 a b) :=
  ⟨_,core.slice.Slice.starts_with_u8 a b⟩

theorem prefix_total (n p : Slice Std.U8) : Total (section_prefix n p) := by
  unfold section_prefix
  refine bind_total ⟨_,equal n p⟩ fun b => ?_
  split
  · exact ⟨_,rfl⟩
  · refine bind_total (starts_total n p) fun b => ?_
    split
    · refine bind_total ⟨_,rfl⟩ fun o => ?_
      cases o <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

/-- A name that goes on with a dot. -/
theorem dotted {n p : Slice Std.U8} {rest : List Std.U8} (h : n.val = p.val ++ 46#u8 :: rest) : section_prefix n p = ok true := by
  unfold section_prefix
  rw [equal,bind_ok]
  split
  · rfl
  · rw [core.slice.Slice.starts_with_u8,bind_ok]
    have at_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) n (Slice.len p) = ok n.val[p.val.length]? := by
      rw [show p.val.length = (Slice.len p).val by simp]; rfl
    split
    · dsimp only
      rw [at_,h,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,bind_ok]
      simp [core.option.PartialEqOption.eq,core.cmp.impls.PartialEqShared.eq]
    · rename_i no
      exact absurd (by rw [h]; simp) no

/-- The comparisons with words of one length. -/
macro "words" : tactic => `(tactic| (
  repeat' first
    | exact ⟨_,rfl⟩
    | refine bind_total (compared (by assumption) (by simp)) fun _ => ?_
    | refine either (fun _ => ?_) ?_
    | split))

theorem total (n : Slice Std.U8) : Total (named_by_default_script n) := by
  unfold named_by_default_script
  simp only [lift,bind_ok]
  refine bind_total (by words) fun b => ?_
  repeat' first
    | exact ⟨_,rfl⟩
    | refine bind_total (prefix_total _ _) fun _ => ?_
    | refine bind_total (starts_total _ _) fun _ => ?_
    | refine bind_total (compared (by assumption) (by simp)) fun _ => ?_
    | refine bind_total (by words) fun _ => ?_
    | refine either (fun _ => ?_) ?_
    | words

private theorem chosen {m : Result Bool} {k : Result Bool} (h : Total m) (g : k = ok true) :
    (do let b ← m; if b = true then ok true else k) = ok true := by
  obtain ⟨b,run⟩ := h
  rw [run,bind_ok]
  cases b
  · exact g
  · rfl

/-- What starts with `.data.` or `.bss.`. -/
theorem named {n : Slice Std.U8} {rest : List Std.U8}
    (h : n.val = [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8] ++ rest ∨ n.val = [46#u8,98#u8,115#u8,115#u8,46#u8] ++ rest) :
    named_by_default_script n = ok true := by
  unfold named_by_default_script
  simp only [lift,bind_ok]
  refine chosen (by words) ?_
  rcases h with h | h
  · refine chosen (prefix_total _ _) (chosen (prefix_total _ _) ?_)
    rw [dotted (rest := rest) (by rw [h]; rfl)]
    simp only [bind_ok,↓reduceIte]
  · rw [dotted (rest := rest) (by rw [h]; rfl)]
    simp only [bind_ok,↓reduceIte]

#print axioms total
#print axioms named
end ScriptNames
