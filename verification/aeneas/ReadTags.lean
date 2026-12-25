import ClaimedTags
import DirectoryBytes

/-! The claim's reader finds the entries that `entries` returns, if they are in the file: they end with DT_NULL, and no tag is there twice but those that may be. -/
open Aeneas Aeneas.Std
open bald_output_dyn_tags
open DynamicTags ClaimedTags
open SystemLink (View)
open SystemLink.VersionBytes (Has)
namespace ReadTags

/-- The tags of a group are some of these, in this order. -/
def Some_ (l : List Row) (all : List Int) : Prop := (l.map (·.1)).Sublist all

theorem some_append {a b : List Row} {k m : List Int} (x : Some_ a k) (y : Some_ b m) : Some_ (a ++ b) (k ++ m) := by
  unfold Some_; rw [List.map_append]; exact List.Sublist.append x y

theorem some_about {s : Slice bald_layout_merge_types.OutputSection} {id : bald_layout_merge_types.OutputSectionId} {f : bald_layout_merge_types.OutputSection → List Row}
    {k : List Int} (each : ∀ t, Some_ (f t) k) : Some_ (about s id f) k := by
  unfold about
  cases s.val[number id]? with
  | none => exact List.nil_sublist _
  | some t => exact each t

theorem some_option {α : Type} {o : Option α} {f : α → List Row} {k : List Int} (each : ∀ x, Some_ (f x) k) : Some_ (o.elim [] f) k := by
  cases o with
  | none => exact List.nil_sublist _
  | some x => exact each x

theorem some_none {k : List Int} : Some_ [] k := List.nil_sublist _
theorem some_ends {l : List Row} {a b : List Int} (h : Some_ l b) : Some_ l (a ++ b) := List.Sublist.trans h (List.sublist_append_right _ _)
theorem some_starts {l : List Row} {a b : List Int} (h : Some_ l a) : Some_ l (a ++ b) := List.Sublist.trans h (List.sublist_append_left _ _)

/-- Goes through a group. -/
local macro "groups" : tactic => `(tactic| repeat' first
  | exact some_none
  | exact List.Sublist.refl _
  | refine some_append ?_ ?_
  | refine some_about fun _ => ?_
  | refine some_option fun _ => ?_
  | split
  | dsimp only [Option.elim])

variable (s : Slice bald_layout_merge_types.OutputSection) (shared : Bool) (init fini : Option Std.U64) (l : TableLayout)

/-! All tags that each group can have, in order. -/
def tableRow : List Int := ([6,11] ++ [5,10] ++ [4] ++ [0x6ffffef5]) ++ [21] ++ [0x6ffffff9]
def hookRow : List Int := [12] ++ [13] ++ [32,33] ++ [25,27] ++ [26,28]
def relocationRow : List Int := [7,8,9] ++ ([36,35] ++ [37])
def pltRow : List Int := [2,20,23] ++ [3] ++ [0x6ffffef6,0x6ffffef7] ++ ([0x70000000,0x70000001] ++ [0x70000003])
def versionRow : List Int := [0x6ffffff0] ++ [0x6ffffffe,0x6fffffff] ++ [0x6ffffffc,0x6ffffffd]
def flagRow : List Int := [22] ++ [16] ++ ([24] ++ [30]) ++ [0x6ffffdf4] ++ [0x6ffffffb]
def nameRow : List Int := [14] ++ ([15] ++ [29]) ++ [0x7fffffff] ++ [0x6ffffefc] ++ [0x6ffffefb]

theorem tables_some : Some_ (tables s shared l) tableRow := by
  unfold tableRow
  unfold tables symbols debug relative perhaps; groups
theorem hooks_some : Some_ (hooks s l.dynamic.layout init fini) hookRow := by
  unfold hookRow
  unfold hooks perhaps extent; groups
theorem relocations_some (packed : l.packed_size = none) : Some_ (relocations s l false) relocationRow := by
  unfold relocationRow
  unfold relocations pool perhaps extent
  simp only [packed,Bool.false_eq_true,ite_false]
  groups
theorem plt_some : Some_ (plt s l) pltRow := by
  unfold pltRow
  unfold plt perhaps extent; groups
theorem versions_some : Some_ (versions s l.dynamic) versionRow := by
  unfold versionRow
  unfold versions perhaps; groups
theorem flags_some : Some_ (flags l.dynamic) flagRow := by
  unfold flagRow
  unfold flags
  dsimp only
  refine some_append (some_append (some_append (some_append ?_ ?_) ?_) ?_) ?_
  · groups
  · groups
  · split
    · refine some_starts ?_; groups
    · refine some_ends ?_; groups
  · groups
  · groups

def alone (n : Int) : Bool := n != 1 && n != 0x7ffffffd

theorem names_some (m : bald_layout_types.DynamicMetadata) (few : m.filter_offs.val.length ≤ 1) :
    ((names m).filter fun p => alone p.1).map (·.1) |>.Sublist nameRow := by
  unfold nameRow
  have none_ {α : Type} (l : List α) (a : Int) (f : α → Nat) (no : alone a = false) : (l.map fun x => ((a,f x) : Row)).filter (fun p => alone p.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p mem
    obtain ⟨x,-,rfl⟩ := List.mem_map.1 mem
    simp [no]
  have opt {α : Type} (o : Option α) (a : Int) (f : α → Nat) : Some_ ((o.elim [] fun x => [((a,f x) : Row)]).filter fun p => alone p.1) [a] :=
    List.Sublist.trans (List.filter_sublist.map _) (show Some_ (o.elim [] fun x => [((a,f x) : Row)]) [a] by groups)
  unfold names
  simp only [List.filter_append,none_ _ 1 _ rfl,none_ _ 0x7ffffffd _ rfl,List.nil_append,List.append_nil]
  refine some_append (some_append (some_append (some_append ?_ ?_) ?_) ?_) ?_
  · exact opt _ _ _
  · cases m.legacy_rpath with
    | true => exact some_starts (opt _ _ _)
    | false => exact some_ends (opt _ _ _)
  · refine List.Sublist.trans (List.filter_sublist.map _) ?_
    match h : m.filter_offs.val, few with
    | [], _ => exact List.nil_sublist _
    | [x], _ => exact List.Sublist.refl _
  · exact opt _ _ _
  · exact opt _ _ _

/-- No tag is there twice, but those for libraries and auxiliary filters. -/
theorem once (packed : l.packed_size = none) (few : l.dynamic.metadata.filter_offs.val.length ≤ 1) :
    (((tags s shared false init fini l).map seen).filter (fun t => t.1 != 1 && t.1 != 0x7ffffffd) |>.map (·.1)).Nodup := by
  have less {a : List Row} {k : List Int} (h : Some_ a k) : Some_ (a.filter fun p => alone p.1) k := List.Sublist.trans (List.filter_sublist.map _) h
  obtain ⟨all,sub,nodup⟩ : ∃ all : List Int, (((tags s shared false init fini l).filter fun p => alone p.1).map (·.1)).Sublist all ∧ (all.map Int.toNat).Nodup := by
    refine ⟨nameRow ++ (tableRow ++ ((hookRow ++ relocationRow ++ pltRow) ++ (versionRow ++ flagRow))),?_,by decide +kernel⟩
    rw [parts_]
    unfold places
    simp only [List.filter_append]
    exact some_append (names_some l.dynamic.metadata few) (some_append (less (tables_some s shared l)) (some_append (some_append (some_append (less (hooks_some s init fini l))
      (less (relocations_some s l packed))) (less (plt_some s l))) (some_append (less (versions_some s l)) (less (flags_some l)))))
  have same : ((tags s shared false init fini l).map seen).filter (fun t => t.1 != 1 && t.1 != 0x7ffffffd) = ((tags s shared false init fini l).filter fun p => alone p.1).map seen := by
    have agree : ∀ p ∈ tags s shared false init fini l, ((fun t : Nat × Nat => t.1 != 1 && t.1 != 0x7ffffffd) ∘ seen) p = alone p.1 := by
      intro p row
      have pos := positive s shared init fini l p row
      have one := same_tag pos 1
      have two := same_tag pos 0x7ffffffd
      unfold alone
      simp only [Function.comp,bne,one,two]
      rfl
    generalize tags s shared false init fini l = all at agree
    rw [List.filter_map,List.filter_congr agree]
  rw [same,List.map_map]
  have fewer := sub.map Int.toNat
  rw [List.map_map] at fewer
  exact nodup.sublist fewer

/-- What `listed` proves about the entries gives the loader's list. -/
theorem read_tags {b : ByteArray} {file : Relr.Mapping.Segment} {v : alloc.vec.Vec bald_elf_abi.Dyn} (packed : l.packed_size = none)
    (few : l.dynamic.metadata.filter_offs.val.length ≤ 1) {k : Nat} (listed : rows v = tags s shared false init fini l ++ (0,0) :: List.replicate k (0,0))
    (size : file.filesz = 16*v.val.length) (has : Has b file.offset ((rows v).flatMap fun p => DirectoryBytes.bytes (seen p))) :
    View.directory .x86 b file = .ok ((tags s shared false init fini l).map seen) := by
  have long : v.val.length = (tags s shared false init fini l).length+1+k := by
    have := congrArg List.length listed
    simp only [rows,List.length_map,List.length_append,List.length_cons,List.length_replicate] at this
    omega
  have mapped : ((rows v).flatMap fun p => DirectoryBytes.bytes (seen p)) =
      ((tags s shared false init fini l).map seen ++ (0,0) :: List.replicate k (0,0)).flatMap DirectoryBytes.bytes := by
    rw [← List.flatMap_map,listed,List.map_append,List.map_cons,List.map_replicate]; rfl
  rw [mapped] at has
  refine DirectoryBytes.directory_read (k := k) (by rw [size,long,List.length_map]) has (fun p mem => ?_) (fun p mem zero => ?_) (once s shared init fini l packed few)
  · obtain ⟨r,row,rfl⟩ := List.mem_map.1 mem
    have inside : r ∈ rows v := by rw [listed]; exact List.mem_append_left _ row
    obtain ⟨d,-,rfl⟩ := List.mem_map.1 inside
    unfold seen; dsimp only
    constructor <;> scalar_tac
  · obtain ⟨r,row,rfl⟩ := List.mem_map.1 mem
    have pos := positive s shared init fini l r row
    have : ∀ n ∈ nameTags ++ tableTags ++ placeTags ++ versionTags ++ flagTags, 0 < n := by decide
    have := this _ (every s shared init fini l r row)
    unfold seen at zero; dsimp only at zero
    omega

#print axioms once
#print axioms read_tags
end ReadTags
