import LayoutBinChunks
import Straight

/-! Which legacy list of constructors becomes an array. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks
open bald_layout_bin_names (FoldedSection)
namespace FoldedNames
set_option linter.unusedSimpArgs false

private theorem slices (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
  exact ⟨fun h => List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h,fun h => by rw [h]⟩

private theorem starts (s p : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 s p = ok (p.val.isPrefixOf s.val) := by
  unfold core.slice.Slice.starts_with
  have iff : p.val.isPrefixOf s.val = decide (p.val = s.val.take p.val.length) := by
    rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_iff,List.prefix_iff_eq_take]
  split
  · rw [slices,iff,Slice.from_val]
  · rename_i h
    rw [iff]
    have : ¬ p.val = s.val.take p.val.length := fun e => h (by have := congrArg List.length e; simp only [List.length_take] at this; simp only [Slice.length]; omega)
    simp [this]

/-- A name is that of the list, or goes on after it with a dot. -/
def Listed (legacy text : List Std.U8) : Prop := text = legacy ∨ (legacy ++ [46#u8]) <+: text

instance (legacy text : List Std.U8) : Decidable (Listed legacy text) := by unfold Listed; infer_instance

private theorem prefix_exact (n p : Slice Std.U8) : bald_layout_bin_names.section_prefix n p = ok (decide (Listed p.val n.val)) := by
  unfold bald_layout_bin_names.section_prefix
  rw [slices]
  by_cases same : n.val = p.val
  · simp [same,Listed]
  have dotted : Listed p.val n.val ↔ (p.val <+: n.val ∧ n.val[p.val.length]? = some 46#u8) := by
    rw [Listed,or_iff_right same]
    constructor
    · rintro ⟨t,h⟩
      rw [← h]
      exact ⟨⟨[46#u8] ++ t,by simp⟩,by simp⟩
    · rintro ⟨⟨t,h⟩,at_⟩
      rw [← h] at at_ ⊢
      cases t with
      | nil => simp at at_
      | cons b t =>
        simp at at_
        exact ⟨t,by simp [at_]⟩
  simp only [same,decide_false,bind_ok,Bool.false_eq_true,ite_false,starts]
  split
  · rename_i gt
    have lt : p.val.length < n.val.length := by
      have : (Slice.len p).val < (Slice.len n).val := gt
      simpa [Slice.length] using this
    by_cases pre : p.val <+: n.val
    · have len : (Slice.len p).val = p.val.length := by simp [Slice.length]
      have read : Slice.index_usize n (Slice.len p) = ok n.val[p.val.length] := by
        unfold Slice.index_usize
        simp only [Slice.getElem?_Usize_eq,len,List.getElem?_eq_getElem lt]
      simp [List.isPrefixOf_iff_prefix.mpr pre,read,dotted,pre,List.getElem?_eq_getElem lt]
    · have : p.val.isPrefixOf n.val = false := by
        rw [Bool.eq_false_iff]
        exact fun h => pre (List.isPrefixOf_iff_prefix.mp h)
      simp [this,dotted,pre]
  · rename_i short
    have : ¬ Listed p.val n.val := fun h => short (by
      have := (List.getElem?_eq_some_iff.mp (dotted.mp h).2).1
      show (Slice.len p).val < (Slice.len n).val
      simpa [Slice.length] using this)
    simp [this]

private theorem compared {β : Type} (key : Slice Std.U8) {n : Std.Usize} (x : Array Std.U8 n) (m : Std.Usize)
    (f : Std.I32 → Result β) (r : Result β) (a : Slice.len key = m) (b : n.val = m.val)
    (yes : key.val = x.val → f 0#i32 = r) (no : ∀ i, i ≠ 0#i32 → key.val ≠ x.val → f i = r) :
    (do let s ← lift (Array.to_slice x); let i ← core.intrinsics.slice_prefix_mismatch key s m; f i) = r := by
  have a' : key.length = m.val := by rw [← a]; simp
  have x' : (Array.to_slice x).length = m.val := by simp [b]
  obtain ⟨i,run,is⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec key (Array.to_slice x) m (by omega) (by omega))
  rw [lift,bind_ok,run,bind_ok]
  have whole : key.val.take m.val = (Array.to_slice x).val.take m.val ↔ key.val = x.val := by
    rw [List.take_of_length_le (Nat.le_of_eq a'),List.take_of_length_le (Nat.le_of_eq x')]
    simp [Array.to_slice]
  rw [whole] at is
  by_cases h : i = 0#i32
  · subst h; exact yes (is.mp rfl)
  · exact no i h fun e => h (is.mpr e)

def word (s : String) : List Std.U8 := s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩

/-- The type of a section of ordinary data that goes to `out`, which is SHT_INIT_ARRAY or SHT_FINI_ARRAY for `.ctors` and `.dtors`. -/
def folded (out input : List Std.U8) (t : Std.U32) : Std.U32 :=
  if t ≠ 1#u32 then t
  else if out = word ".init_array" ∧ Listed (word ".ctors") input then 14#u32
  else if out = word ".fini_array" ∧ Listed (word ".dtors") input then 15#u32
  else t

/-- **Only `.ctors` in `.init_array` and `.dtors` in `.fini_array` get another type, and only if they hold data.** -/
theorem folded_exact {I : Type} (input : core.ops.function.FnOnce I Unit (Slice Std.U8)) (i : I) (text key : Slice Std.U8)
    (known : input.call_once i () = ok text) (t : Std.U32) (fold : Bool) :
    FoldedSection.classify input key i t fold = ok ⟨key,if fold then folded key.val text.val t else t⟩ := by
  unfold FoldedSection.classify
  cases fold with
  | false => simp
  | true =>
    have other {w : List Std.U8} {k : Std.Usize} (h : ¬ Slice.len key = k) (e : k.val = w.length) : key.val ≠ w := fun same =>
      h (UScalar.eq_of_val_eq (by rw [e,← same]; simp))
    simp only [ite_true,folded]
    by_cases data : t = 1#u32
    · subst data
      simp only [bald_elf_types.SHT_PROGBITS,bne_self_eq_false,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false]
      split
      · rename_i long
        refine compared key _ _ _ _ long rfl (fun e => ?_) (fun i ne first_ => ?_)
        · have name_ : key.val = word ".init_array" := e.trans (by decide)
          have list_ : (Array.to_slice (Array.make 6#usize [46#u8,99#u8,116#u8,111#u8,114#u8,115#u8])).val = word ".ctors" := by decide
          simp only [known,lift,bind_ok,prefix_exact,list_,name_,true_and,bald_elf_types.SHT_INIT_ARRAY]
          by_cases h : Listed (word ".ctors") text.val
          · simp [h]
            rfl
          · have : word ".init_array" ≠ word ".fini_array" := by decide
            simp [h,this]
            rfl
        · have other_ : key.val ≠ word ".init_array" := fun e => first_ (e.trans (by decide))
          split
          · contradiction
          refine compared key _ _ _ _ long rfl (fun e => ?_) (fun i ne second => ?_)
          · have name_ : key.val = word ".fini_array" := e.trans (by decide)
            have list_ : (Array.to_slice (Array.make 6#usize [46#u8,100#u8,116#u8,111#u8,114#u8,115#u8])).val = word ".dtors" := by decide
            have : word ".fini_array" ≠ word ".init_array" := by decide
            simp only [known,lift,bind_ok,prefix_exact,list_,name_,true_and,this,false_and,ite_false,bald_elf_types.SHT_FINI_ARRAY]
            by_cases h : Listed (word ".dtors") text.val
            · simp [h]
              rfl
            · simp [h]
              rfl
          · have last_ : key.val ≠ word ".fini_array" := fun e => second (e.trans (by decide))
            split
            · contradiction
            simp [other_,last_]
      · rename_i short
        have a := other (w := word ".init_array") short (by decide)
        have b := other (w := word ".fini_array") short (by decide)
        simp [a,b]
    · have : (t != bald_elf_types.SHT_PROGBITS) = true := by simpa [bald_elf_types.SHT_PROGBITS] using data
      simp [this,data]

#print axioms folded_exact
end FoldedNames
