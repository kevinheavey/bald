import Aeneas

/-! Bytes as the characters with the same codes. That is how the Lean linker keeps names. -/
open Aeneas Aeneas.Std
namespace ByteText

def text (l : List Std.U8) : String := String.ofList (l.map fun b => Char.ofNat b.val)

theorem code {n : Nat} (small : n < 256) : (Char.ofNat n).toNat = n := by
  have valid : Nat.isValidChar n := .inl (by omega)
  unfold Char.ofNat; rw [dite_eq_left valid]; rfl

theorem low (b : Std.U8) : b.val < 256 := by scalar_tac

theorem is_char (b : Std.U8) (c : Char) : (Char.ofNat b.val = c) ↔ b.val = c.toNat := by
  constructor
  · rintro rfl; exact (code (low b)).symm
  · intro h; rw [h]; exact Char.ofNat_toNat c

private theorem char_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Char.ofNat a = Char.ofNat b) : a = b := by rw [← code ha,h,code hb]

theorem codes_inj : ∀ {a b : List Nat}, (∀ x ∈ a, x < 256) → (∀ x ∈ b, x < 256) → a.map Char.ofNat = b.map Char.ofNat → a = b := by
  intro a
  induction a with
  | nil => intro b _ _ e; cases b <;> simp_all
  | cons x a ih =>
    intro b la lb e
    cases b with
    | nil => simp at e
    | cons y b =>
      simp only [List.map_cons,List.cons.injEq] at e
      rw [char_inj (la x List.mem_cons_self) (lb y List.mem_cons_self) e.1,ih (fun z m => la z (List.mem_cons_of_mem _ m)) (fun z m => lb z (List.mem_cons_of_mem _ m)) e.2]

theorem text_inj {a b : List Std.U8} (h : text a = text b) : a = b := by
  have h := String.ofList_injective h
  have e : (a.map (·.val)).map Char.ofNat = (b.map (·.val)).map Char.ofNat := by rw [List.map_map,List.map_map]; exact h
  have := codes_inj (by intro x m; obtain ⟨b,_,rfl⟩ := List.mem_map.mp m; exact low b) (by intro x m; obtain ⟨b,_,rfl⟩ := List.mem_map.mp m; exact low b) e
  exact List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) this

set_option maxRecDepth 100000 in
private theorem lower_char : ∀ n : Fin 256, (Char.ofNat n.val).toLower = Char.ofNat (if 65 ≤ n.val ∧ n.val ≤ 90 then n.val+32 else n.val) := by decide

private theorem lower_low (b : Std.U8) : core.str.lowerAscii b < 256 := by
  have := low b
  unfold core.str.lowerAscii; split <;> omega

theorem text_lower (l : List Std.U8) : (text l).toLower = String.ofList ((l.map core.str.lowerAscii).map Char.ofNat) := by
  unfold text String.toLower
  apply String.toList_injective
  rw [String.toList_map,String.toList_ofList,String.toList_ofList,List.map_map,List.map_map]
  apply List.map_congr_left
  intro b _
  exact lower_char ⟨b.val,low b⟩

/-- Rust compares without regard to case as the Lean linker does. `s` is the word in lower case. -/
theorem ignoring (t s : List Std.U8) {word : String} (spelled : String.ofList ((s.map core.str.lowerAscii).map Char.ofNat) = word) :
    t.map core.str.lowerAscii = s.map core.str.lowerAscii ↔ (text t).toLower = word := by
  rw [text_lower,← spelled]
  constructor
  · intro h; rw [h]
  · intro h
    exact codes_inj (by intro x m; obtain ⟨b,_,rfl⟩ := List.mem_map.mp m; exact lower_low b) (by intro x m; obtain ⟨b,_,rfl⟩ := List.mem_map.mp m; exact lower_low b) (String.ofList_injective h)

end ByteText
