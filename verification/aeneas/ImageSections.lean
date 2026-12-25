import LayoutSymbolRange
import Straight
import LoopRounds

/-! Which sections `edges::image` counts to the image of an ordinary link: those with memory of their own, in their order. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace ImageSections
open bald_layout_symbol_range bald_layout_symbol_range.bald_layout_merge_types
variable {σ : Type} [Foreign σ]

/-- The section has memory of its own, and no option gave it an address outside the image. -/
def counted (s : OutputSection (σ := σ)) : Bool :=
  s.flags &&& 2#u64 != 0#u64 && s.size != 0#u64 && !(s.flags &&& 1024#u64 != 0#u64 && s.sh_type == 8#u32) && s.rank != 99#u16

/-- `pick` gives the section of each number in the order. -/
def Picks (outsecs : List (OutputSection (σ := σ))) (order : List OutputSectionId) (picked : List (OutputSection (σ := σ))) : Prop :=
  List.Forall₂ (fun (id : OutputSectionId) s => outsecs[id.val]? = some s) order picked

private theorem allocates : bald_elf_types.SHF_ALLOC = ok 2#u64 := by simp [bald_elf_types.SHF_ALLOC]; rfl
private theorem threads : bald_elf_types.SHF_TLS = ok 1024#u64 := by simp [bald_elf_types.SHF_TLS]; rfl

private theorem fetch {α : Type} {l : Slice α} {i : Std.Usize} {x : α} (h : l.val[i.val]? = some x) : l.index_usize i = ok x := by
  simp [Slice.index_usize,h]

-- Additions are checked or wrap, depending on the build.
set_option linter.unusedSimpArgs false in
private theorem round {outsecs : Slice (OutputSection (σ := σ))} {order : Slice OutputSectionId} {image : alloc.vec.Vec (OutputSection (σ := σ))}
    {i j : Std.Usize} {id : OutputSectionId} {s : OutputSection (σ := σ)} (inside : i < Slice.len order) (get : Slice.index_usize order i = ok id)
    (get' : Slice.index_usize outsecs (UScalar.cast .Usize id) = ok s) (_sum : i + 1#usize = ok j) (_wrap : Std.Usize.wrapping_add i 1#usize = j) :
    edges.image_loop.body outsecs order image i =
      (do let image' ← if counted s then alloc.vec.Vec.push image s else ok image
          ok (.cont (image',j))) := by
  simp only [edges.image_loop.body,inside,ite_true,get,bind_ok,OutputSectionId.index,get',threads,allocates,lift,
    OutputSection.is_nobits,bald_elf_types.SHT_NOBITS,edges.ELSEWHERE,_sum,_wrap,counted]
  by_cases t : s.flags &&& 1024#u64 = 0#u64 <;> by_cases a : s.flags &&& 2#u64 = 0#u64 <;> by_cases z : s.size = 0#u64 <;>
    by_cases k : s.sh_type = 8#u32 <;> by_cases r : s.rank = 99#u16 <;> simp [t,a,z,k,r]

private theorem walk (outsecs : Slice (OutputSection (σ := σ))) (order : Slice OutputSectionId) :
    ∀ (picked : List (OutputSection (σ := σ))) (i : Std.Usize) (image : alloc.vec.Vec (OutputSection (σ := σ))),
      Picks outsecs.val (order.val.drop i.val) picked → i.val ≤ order.val.length → image.val.length ≤ i.val →
      ∃ v, edges.image_loop outsecs order image i = ok v ∧ v.val = image.val ++ picked.filter counted := by
  intro picked
  induction picked with
  | nil =>
    intro i image h le _
    have e : order.val.length ≤ i.val := List.drop_eq_nil_iff.mp (List.forall₂_nil_right_iff.mp h)
    refine ⟨image,LoopRounds.last ?_,by simp⟩
    have : ¬i < Slice.len order := by simp [Slice.len]; scalar_tac
    simp only [edges.image_loop.body,this,ite_false]
  | cons s picked ih =>
    intro i image h le room
    have lt : i.val < order.val.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (by omega)] at h
      cases h
    rw [List.drop_eq_getElem_cons lt] at h
    obtain ⟨at_,rest⟩ := List.forall₂_cons.mp h
    have inside : i < Slice.len order := by simp [Slice.len]; scalar_tac
    obtain ⟨j,sum,wrap,jv⟩ := Straight.plusSize i 1#usize (by have := order.property; scalar_tac)
    have jv : j.val = i.val + 1 := by simpa using jv
    have get : Slice.index_usize order i = ok order.val[i.val] :=
      fetch (List.getElem?_eq_getElem lt)
    have cast : (UScalar.cast .Usize order.val[i.val]).val = order.val[i.val].val := by
      simp only [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le order.val[i.val].hBounds (Nat.pow_le_pow_right (by decide) (by
        rcases System.Platform.numBits_eq with e|e <;> simp [UScalarTy.numBits,e])))
    have get' : Slice.index_usize outsecs (UScalar.cast .Usize order.val[i.val]) = ok s :=
      fetch ((congrArg (outsecs.val[·]?) cast).trans at_)
    have small : image.val.length + 1 ≤ Std.Usize.max := by have := order.property; scalar_tac
    rw [← jv] at rest
    have finish (image' : alloc.vec.Vec (OutputSection (σ := σ))) (val : image'.val = image.val ++ [s].filter counted) :
        ∃ v, edges.image_loop outsecs order image' j = ok v ∧ v.val = image.val ++ (s :: picked).filter counted := by
      obtain ⟨v,go,is⟩ := ih j image' rest (by omega) (by
        rw [val,List.length_append,jv]
        have := List.length_filter_le counted [s]
        simp only [List.length_singleton] at this
        omega)
      exact ⟨v,go,by rw [is,val,List.append_assoc,← List.filter_append]; rfl⟩
    have step := round (image := image) inside get get' sum wrap
    by_cases c : counted s
    · obtain ⟨image',pushed,val⟩ := Straight.result (alloc.vec.Vec.push_spec image s (by scalar_tac))
      obtain ⟨v,go,is⟩ := finish image' (by simp [val,c])
      exact ⟨v,(LoopRounds.more (step.trans (by rw [c,ite_eq_left rfl,pushed,bind_ok]))).trans go,is⟩
    · obtain ⟨v,go,is⟩ := finish image (by simp [c])
      exact ⟨v,(LoopRounds.more (step.trans (by rw [ite_eq_right c,bind_ok]))).trans go,is⟩

/-- **The image of an ordinary link.** -/
theorem image_exact {outsecs : Slice (OutputSection (σ := σ))} {order : Slice OutputSectionId} {picked : List (OutputSection (σ := σ))}
    (picks : Picks outsecs.val order.val picked) :
    ∃ v, edges.image outsecs order = ok v ∧ v.val = picked.filter counted := by
  obtain ⟨v,go,is⟩ := walk outsecs order picked 0#usize (alloc.vec.Vec.new _) (by simpa using picks) (Nat.zero_le _) (by simp)
  exact ⟨v,go,by simpa using is⟩

/-- Without a script, a link in GNU mode takes this list. -/
theorem placed_exact [Calls σ] {outsecs : Slice (OutputSection (σ := σ))} {order : Slice OutputSectionId} {picked : List (OutputSection (σ := σ))}
    (picks : Picks outsecs.val order.val picked) :
    ∃ v, edges.placed outsecs order false none = ok v ∧ v.val = picked.filter counted := by
  obtain ⟨v,run,is⟩ := image_exact picks
  exact ⟨v,(by simp [edges.placed] : _ = edges.image outsecs order).trans run,is⟩

private theorem bit (x m : Std.U64) (k : Nat) (h : m.val = 2^k) : (x &&& m != 0#u64) = x.val.testBit k := by
  have e : (x &&& m).val = x.val &&& 2^k := by rw [UScalar.val_and,h]
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,UScalar.eq_equiv,e,Nat.and_two_pow]
  cases x.val.testBit k <;> simp

theorem counted_iff (s : OutputSection (σ := σ)) : counted s = true ↔
    s.flags.val.testBit 1 ∧ ¬(s.flags.val.testBit 10 ∧ s.sh_type.val = 8) ∧ 0 < s.size.val ∧ s.rank ≠ 99#u16 := by
  have kind : (s.sh_type == 8#u32) = true ↔ s.sh_type.val = 8 := by rw [beq_iff_eq,UScalar.eq_equiv]; rfl
  have size : (s.size != 0#u64) = true ↔ 0 < s.size.val := by rw [bne_iff_ne,ne_eq,UScalar.eq_equiv]; exact Nat.pos_iff_ne_zero.symm
  unfold counted
  rw [bit s.flags 2#u64 1 rfl,bit s.flags 1024#u64 10 rfl]
  simp only [Bool.and_eq_true,Bool.not_eq_true',size,bne_iff_ne,← Bool.not_eq_true,kind]
  tauto

/-- The same choice in another list that agrees with the picked sections, such as another translation of them. -/
theorem rows {β : Type} {R : OutputSection (σ := σ) → β → Prop} {picked : List (OutputSection (σ := σ))} {after : List β}
    (same : List.Forall₂ R picked after) : ∃ image : List β, List.Forall₂ R (picked.filter counted) image ∧ image.Sublist after ∧
      (∀ o ∈ after, (∀ s ∈ picked, R s o → counted s) → o ∈ image) ∧ ∀ o ∈ image, ∃ s ∈ picked, R s o ∧ counted s := by
  induction same with
  | nil => exact ⟨[],.nil,.slnil,by simp,by simp⟩
  | @cons s o picked after r _ ih =>
    obtain ⟨image,both,sub,all,from_⟩ := ih
    by_cases c : counted s
    · refine ⟨o :: image,by rw [List.filter_cons_of_pos c]; exact .cons r both,sub.cons_cons o,?_,?_⟩
      · intro p mem h
        rcases List.mem_cons.mp mem with rfl|mem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (all p mem fun x m => h x (List.mem_cons_of_mem _ m))
      · intro p mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact ⟨s,List.mem_cons_self,r,c⟩
        · obtain ⟨x,m,h⟩ := from_ p mem
          exact ⟨x,List.mem_cons_of_mem _ m,h⟩
    · refine ⟨image,by rw [List.filter_cons_of_neg c]; exact both,sub.cons o,?_,?_⟩
      · intro p mem h
        rcases List.mem_cons.mp mem with rfl|mem
        · exact absurd (h s List.mem_cons_self r) c
        · exact all p mem fun x m => h x (List.mem_cons_of_mem _ m)
      · intro p mem
        obtain ⟨x,m,h⟩ := from_ p mem
        exact ⟨x,List.mem_cons_of_mem _ m,h⟩

#print axioms placed_exact
#print axioms image_exact
#print axioms rows
end ImageSections
