import EdgeStage

/-! The names at the ends of the code and the data, seen from every output section of an ordinary image, and not only from those with inputs. The claim about the
layout asks for this (`SystemLink.Stages.LayoutResult.known`). -/
open Aeneas Aeneas.Std Result
namespace LayoutEdges
open EdgeStage BaldStage
open LinkReference LinkPlan

variable {image after before : List Out} {a : Addresses} {start : Nat} {relro : Nat × Nat}

/-- Where the names have to be. -/
structure Edges (e : bald_layout_linker_names.ImageEdges) (image : List Out) : Prop where
  text : ∀ o ∈ image, code o → fin o ≤ e.exec_end.val
  data : ∀ o ∈ image, ¬zero o → o.flags.val.testBit 0 → fin o ≤ e.file_backed_end.val ∧ fin o ≤ e.bss_start.val
  zeros : ∀ o ∈ image, zero o → e.file_backed_end.val ≤ o.addr.val ∧ e.bss_start.val ≤ o.addr.val
  last : ∀ o ∈ image, fin o ≤ e.end.val

theorem at_most (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {i j : Nat} {o p : Out}
    (le : i ≤ j) (x : image[i]? = some o) (y : image[j]? = some p) : fin o ≤ fin p := by
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · have := apart laid is u lt x y
    unfold fin at *; omega
  · cases x.symm.trans y; exact Nat.le_refl _

/-- The last section of the image ends last. -/
theorem last_most (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {last : Out} (at_ : image.getLast? = some last) :
    ∀ o ∈ image, fin o ≤ fin last := fun o mem => by
  obtain ⟨i,x⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getLast?_eq_getElem?] at at_
  exact at_most laid is u (by have := (List.getElem?_eq_some_iff.mp x).1; omega) x at_

/-- All code lies together, so its last section ends it. -/
theorem code_most (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {k : Nat} {last : Out} (ends : LastCode image k)
    (at_ : image[k]? = some last) : ∀ o ∈ image, code o → fin o ≤ fin last := fun o mem c => by
  obtain ⟨⟨l,x,cl⟩,next⟩ := ends
  cases at_.symm.trans x
  obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp mem
  rcases Nat.lt_or_ge k i with g|le
  · exfalso
    obtain ⟨n,z⟩ : ∃ n, image[k+1]? = some n := ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp y).1; omega)⟩
    rcases Nat.lt_or_eq_of_le g with g|rfl
    · exact next n z (u.code k i (k+1) _ _ n (by omega) g at_ y z cl c)
    · cases y.symm.trans z; exact next _ y c
  · exact at_most laid is u le y at_

/-- The last stored section behind RELRO ends all stored data. -/
theorem data_most (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) (stocked : Stocked image relro) {k : Nat} {last : Out}
    (ends : LastData image relro k) (at_ : image[k]? = some last) :
    (∀ o ∈ image, ¬zero o → fin o ≤ fin last) ∧ ∀ o ∈ image, zero o → fin last ≤ o.addr.val := by
  obtain ⟨⟨l,x,nz,np⟩,later⟩ := ends
  cases at_.symm.trans x
  obtain ⟨n,d,y,dz,past⟩ := stocked
  have behind : relro.2 < fin last := by
    rcases Nat.lt_or_ge k n with g|le
    · rcases later n d g y with z|z
      · exact absurd z dz
      · unfold protected_ at z; omega
    · have := at_most laid is u le y at_; omega
  constructor
  · intro o mem s
    obtain ⟨i,z⟩ := List.mem_iff_getElem?.mp mem
    rcases Nat.lt_or_ge k i with g|le
    · rcases later i o g z with h|h
      · exact absurd h s
      · unfold protected_ at h; omega
    · exact at_most laid is u le z at_
  · intro o mem s
    obtain ⟨i,z⟩ := List.mem_iff_getElem?.mp mem
    rcases Nat.lt_trichotomy i k with l|rfl|g
    · exact absurd (u.zeros i k _ _ l z at_ s) nz
    · cases at_.symm.trans z; exact absurd s nz
    · exact apart laid is u g at_ z

/-- The first zero-filled section starts all of them, and all others lie before it. -/
theorem zeros_most (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {k : Nat} {first : Out} (at_ : image[k]? = some first)
    (z : zero first) (least : ∀ (n : Nat) o, n < k → image[n]? = some o → ¬zero o) :
    (∀ o ∈ image, ¬zero o → fin o ≤ first.addr.val) ∧ ∀ o ∈ image, zero o → first.addr.val ≤ o.addr.val := by
  constructor <;> intro o mem s <;> obtain ⟨i,x⟩ := List.mem_iff_getElem?.mp mem <;> rcases Nat.lt_trichotomy i k with l|rfl|g
  · exact apart laid is u l x at_
  · cases at_.symm.trans x; exact absurd z s
  · exact absurd (u.zeros k i _ _ g at_ x z) s
  · exact absurd s (least i o l x)
  · cases at_.symm.trans x; exact Nat.le_refl _
  · exact Nat.le_trans (Nat.le_add_right ..) (apart laid is u g at_ x)

/-- **The names that Bald picks** are on the right side of every section. `Split` says what `prepare_globals` picks. If the end of the data is not that of a
section, because all data is zero-filled or protected by RELRO, it has to come after what RELRO protects. -/
theorem sides (laid : LoadStage.Laid before after a start) (is : Image after image) (u : Usual image) {j : LinkObjects.Job} {e : bald_layout_linker_names.ImageEdges}
    (ends : ∃ k o, LastCode image k ∧ image[k]? = some o ∧ e.exec_end.val = fin o) (split_ : Split e image relro j)
    (rest : ¬(Stocked image relro ∧ ∃ k o, LastData image relro k ∧ image[k]? = some o ∧ e.file_backed_end.val = fin o) →
      ∀ o ∈ image, ¬zero o → o.flags.val.testBit 0 → fin o ≤ e.file_backed_end.val)
    (empty_ : (∀ p ∈ j.parts, ¬Plain p) → ∀ o ∈ image, ¬zero o) : Edges e image := by
  obtain ⟨k,c,ends,x,eq⟩ := ends
  have text : ∀ o ∈ image, code o → fin o ≤ e.exec_end.val := eq ▸ code_most laid is u ends x
  have stored : ∀ o ∈ image, ¬zero o → o.flags.val.testBit 0 → fin o ≤ e.file_backed_end.val := by
    by_cases st : Stocked image relro ∧ ∃ k o, LastData image relro k ∧ image[k]? = some o ∧ e.file_backed_end.val = fin o
    · obtain ⟨st,k,l,last,y,eq'⟩ := st
      intro o mo z _
      rw [eq']; exact (data_most laid is u st last y).1 o mo z
    · exact rest st
  have final {last : Out} (at_ : image.getLast? = some last) {n : Nat} (le : fin last ≤ n) : ∀ o ∈ image, fin o ≤ (n + 7) / 8 * 8 := fun o mo => by
    have := last_most laid is u at_ o mo
    omega
  cases split_ with
  | @data k' d st ends' y eq' bss_ rounded =>
    obtain ⟨last,m,at_,lo,-,round⟩ := rounded
    obtain ⟨low,high⟩ := data_most laid is u st ends' y
    refine ⟨text,fun o mo z w => ⟨stored o mo z w,?_⟩,fun o mo z => ⟨eq' ▸ high o mo z,?_⟩,round ▸ final at_ lo⟩ <;>
      rcases bss_ with ⟨n,b,z',nobits,least,eq₂⟩|⟨start_,behind,-⟩
    · rw [eq₂]; exact (zeros_most laid is u z' nobits least).1 o mo z
    · exact Nat.le_trans (low o mo z) behind
    · rw [eq₂]; exact (zeros_most laid is u z' nobits least).2 o mo z
    · exact start_ o mo z
  | @zeros k' b all_ y nobits least eq₂ low rounded =>
    obtain ⟨last,at_,round⟩ := rounded
    obtain ⟨before_,behind⟩ := zeros_most laid is u y nobits least
    exact ⟨text,fun o mo z w => ⟨stored o mo z w,by rw [eq₂]; exact before_ o mo z⟩,
      fun o mo z => ⟨Nat.le_trans low (behind o mo z),by rw [eq₂]; exact behind o mo z⟩,round ▸ final at_ (Nat.le_refl _)⟩
  | @none last none_ at_ same low high round =>
    exact ⟨text,fun o mo z w => ⟨stored o mo z w,by rw [same]; exact stored o mo z w⟩,fun o mo z => absurd z (empty_ none_ o mo),round ▸ final at_ low⟩

#print axioms sides
end LayoutEdges
