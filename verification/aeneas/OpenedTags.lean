import ClaimedTags
import SystemLinkOpened

/-! Bald's dynamic section names each table of relocations as a whole, so the claim's reader finds them if layout has put them into the file. -/
open Aeneas Aeneas.Std
open bald_output_dyn_tags
open DynamicTags ClaimedTags
open SystemLink (View)
open SystemLink.Stages (LoadedTables)
namespace OpenedTags

variable {s : Slice bald_layout_merge_types.OutputSection} {shared : Bool} {init fini : Option Std.U64} {l : TableLayout} {t : LoadedTables}

def hookTags : List Int := [12,13,32,33,25,27,26,28]
def poolTags : List Int := [7,8,9]
def packedTags : List Int := [36,35,37]
def pltTags : List Int := [2,20,23,3,0x6ffffef6,0x6ffffef7,0x70000000,0x70000001,0x70000003]

/-- Three tags in a row, or none of them. -/
def Three (a : List Row) (x y z : Int) (v : Nat) : Prop :=
  (a.lookup x = none ∧ a.lookup y = none ∧ a.lookup z = none) ∨ ∃ p n, a.lookup x = some p ∧ a.lookup y = some n ∧ a.lookup z = some v

theorem hooks_within (d : bald_layout_types.DynamicLayout) : Within (hooks s d init fini) hookTags := by
  unfold hooks perhaps extent; groups

def main (s : Slice bald_layout_merge_types.OutputSection) (l : TableLayout) : List Row :=
  pool s l fun a n => l.packed_size.elim [(7,a),(8,n),(9,24)] fun p => [(0x60000011,a),(0x60000012,p.val)]
def relr (s : Slice bald_layout_merge_types.OutputSection) (l : TableLayout) : List Row :=
  perhaps s l.dynamic.layout.relr_dyn_sec fun t => extent 36 35 t ++ [(37,8)]

theorem places_are : places s init fini l = hooks s l.dynamic.layout init fini ++ (main s l ++ (relr s l ++ plt s l)) := by
  unfold places relocations main relr
  simp only [Bool.false_eq_true,ite_false,List.append_assoc]

theorem main_within (packed : l.packed_size = none) : Within (main s l) poolTags := by
  unfold main pool perhaps; simp only [packed]; groups
theorem relr_within : Within (relr s l) packedTags := by
  unfold relr perhaps extent; groups
theorem plt_within : Within (plt s l) pltTags := by
  unfold plt perhaps extent; groups

theorem about_three {id : bald_layout_merge_types.OutputSectionId} {f : bald_layout_merge_types.OutputSection → List Row} {x y z : Int} {v : Nat}
    (each : ∀ t, Three (f t) x y z v) : Three (about s id f) x y z v := by
  unfold about
  cases s.val[number id]? with
  | none => exact .inl ⟨rfl,rfl,rfl⟩
  | some t => exact each t
theorem perhaps_three {id : Option bald_layout_merge_types.OutputSectionId} {f : bald_layout_merge_types.OutputSection → List Row} {x y z : Int} {v : Nat}
    (each : ∀ t, Three (f t) x y z v) : Three (perhaps s id f) x y z v := by
  cases id with
  | none => exact .inl ⟨rfl,rfl,rfl⟩
  | some id => exact about_three each

theorem main_three (packed : l.packed_size = none) : Three (main s l) 7 8 9 24 := by
  unfold main pool
  simp only [packed,Option.elim]
  split
  · split
    · exact .inl ⟨rfl,rfl,rfl⟩
    · exact .inr ⟨_,_,rfl,rfl,rfl⟩
  · exact perhaps_three fun _ => .inr ⟨_,_,rfl,rfl,rfl⟩
theorem relr_three : Three (relr s l) 36 35 37 8 := perhaps_three fun _ => .inr ⟨_,_,rfl,rfl,rfl⟩
theorem plt_three : Three (plt s l) 23 2 20 7 := perhaps_three fun _ => .inr ⟨_,_,rfl,rfl,rfl⟩

/-- **Each table of relocations has all of its tags, or none.** -/
theorem whole (h : Read s shared init fini l t) (packed : l.packed_size = none) :
    View.Whole t.view.tags 7 8 9 24 ∧ View.Whole t.view.tags 36 35 37 8 ∧ View.Whole t.view.tags 23 2 20 7 := by
  have at_ (n : Nat) (a : (n:Int) ∉ nameTags) (b : (n:Int) ∉ tableTags) (c : (n:Int) ∉ versionTags) (d : (n:Int) ∉ flagTags) :
      t.view.tags.lookup n = (hooks s l.dynamic.layout init fini ++ (main s l ++ (relr s l ++ plt s l))).lookup (n:Int) :=
    ((tag_is h n).trans (at_places a b c d)).trans (by rw [places_are])
  have x (n : Nat) (a : (n:Int) ∉ nameTags) (b : (n:Int) ∉ tableTags) (c : (n:Int) ∉ versionTags) (d : (n:Int) ∉ flagTags)
      (e : (n:Int) ∉ hookTags) (f : (n:Int) ∉ packedTags) (g : (n:Int) ∉ pltTags) : t.view.tags.lookup n = (main s l).lookup (n:Int) := by
    rw [at_ n a b c d]
    simp only [List.lookup_append,gone (hooks_within _) e,gone relr_within f,gone plt_within g,Option.none_or,Option.or_none]
  have y (n : Nat) (a : (n:Int) ∉ nameTags) (b : (n:Int) ∉ tableTags) (c : (n:Int) ∉ versionTags) (d : (n:Int) ∉ flagTags)
      (e : (n:Int) ∉ hookTags) (f : (n:Int) ∉ poolTags) (g : (n:Int) ∉ pltTags) : t.view.tags.lookup n = (relr s l).lookup (n:Int) := by
    rw [at_ n a b c d]
    simp only [List.lookup_append,gone (hooks_within _) e,gone (main_within packed) f,gone plt_within g,Option.none_or,Option.or_none]
  have z (n : Nat) (a : (n:Int) ∉ nameTags) (b : (n:Int) ∉ tableTags) (c : (n:Int) ∉ versionTags) (d : (n:Int) ∉ flagTags)
      (e : (n:Int) ∉ hookTags) (f : (n:Int) ∉ poolTags) (g : (n:Int) ∉ packedTags) : t.view.tags.lookup n = (plt s l).lookup (n:Int) := by
    rw [at_ n a b c d]
    simp only [List.lookup_append,gone (hooks_within _) e,gone (main_within packed) f,gone relr_within g,Option.none_or]
  unfold View.Whole
  refine ⟨?_,?_,?_⟩
  · rw [x 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),x 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      x 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact main_three packed
  · rw [y 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),y 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      y 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact relr_three
  · rw [z 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),z 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      z 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact plt_three

#print axioms whole
end OpenedTags
