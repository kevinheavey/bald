import DynamicTags
import TablesStage
import SystemLinkVersionBytes

/-! From the entries of the dynamic section to the conditions of `TablesClaim` about it: the names of libraries, the paths and the other names, when to bind
functions, the flags, and that a loader knows every tag. The strings and what the command line asks for come from other stages. -/
open Aeneas Aeneas.Std
open bald_output_dyn_tags
open bald_layout_types (DynInfo DynamicMetadata)
open DynamicTags
open SystemLink.Stages (LoadedTables Wanted Rows foreign)
namespace ClaimedTags

/-- An entry as a loader reads it. -/
def seen (p : Row) : Nat × Nat := (p.1.toNat,p.2)

/-! # Which tags a group of entries has -/

def Within (l : List Row) (known : List Int) : Prop := ∀ p ∈ l, p.1 ∈ known

theorem within_append {a b : List Row} {k : List Int} (x : Within a k) (y : Within b k) : Within (a ++ b) k :=
  fun p m => (List.mem_append.1 m).elim (x p) (y p)

theorem within_about {s : Slice bald_layout_merge_types.OutputSection} {id : bald_layout_merge_types.OutputSectionId} {f : bald_layout_merge_types.OutputSection → List Row}
    {k : List Int} (each : ∀ t, Within (f t) k) : Within (about s id f) k := by
  intro p m
  unfold about at m
  cases h : s.val[number id]? with
  | none => simp [h] at m
  | some t => exact each t p (by simpa [h] using m)

theorem within_option {α : Type} {o : Option α} {f : α → List Row} {k : List Int} (each : ∀ x, Within (f x) k) : Within (o.elim [] f) k := by
  cases o with
  | none => simp [Within]
  | some x => exact each x

theorem within_none {k : List Int} : Within [] k := by simp [Within]

theorem within_cons {a : Int} {v : Nat} {l : List Row} {k : List Int} (is : a ∈ k) (rest : Within l k) : Within ((a,v) :: l) k :=
  fun p m => (List.mem_cons.1 m).elim (fun h => h ▸ is) (rest p)

theorem within_map {α : Type} {l : List α} {a : Int} {f : α → Nat} {k : List Int} (is : a ∈ k) : Within (l.map fun x => (a,f x)) k := by
  intro p m
  obtain ⟨x,-,rfl⟩ := List.mem_map.1 m
  exact is

/-- Goes through a group. -/
local macro "groups" : tactic => `(tactic| repeat' first
  | exact within_none
  | exact within_map (by decide)
  | refine within_append ?_ ?_
  | refine within_cons (by decide) ?_
  | refine within_about fun _ => ?_
  | refine within_option fun _ => ?_
  | split
  | dsimp only [Option.elim])

def nameTags : List Int := [1,14,15,29,0x7fffffff,0x7ffffffd,0x6ffffefc,0x6ffffefb]
def tableTags : List Int := [6,11,5,10,4,0x6ffffef5,21,0x6ffffff9]
def placeTags : List Int := [12,13,32,33,25,27,26,28,7,8,9,0x60000011,0x60000012,36,35,37,2,20,23,3,0x6ffffef6,0x6ffffef7,0x70000000,0x70000001,0x70000003]
def versionTags : List Int := [0x6ffffff0,0x6ffffffe,0x6fffffff,0x6ffffffc,0x6ffffffd]
def flagTags : List Int := [22,16,24,30,0x6ffffdf4,0x6ffffffb]

variable (s : Slice bald_layout_merge_types.OutputSection) (shared : Bool) (init fini : Option Std.U64) (l : TableLayout)

/-- The tables of symbols and strings, the debugger's entry and the number of simple relocations. -/
def tables : List Row := symbols s l.dynamic ++ debug s l.dynamic shared ++ relative l
/-- What other stages place. -/
def places : List Row := hooks s l.dynamic.layout init fini ++ relocations s l false ++ plt s l

theorem names_within (m : DynamicMetadata) : Within (names m) nameTags := by
  unfold names; groups
theorem tables_within : Within (tables s shared l) tableTags := by
  unfold tables symbols debug relative perhaps; groups
theorem places_within : Within (places s init fini l) placeTags := by
  unfold places hooks relocations pool plt perhaps extent
  simp only [Bool.false_eq_true,ite_false]
  groups
theorem versions_within : Within (versions s l.dynamic) versionTags := by
  unfold versions perhaps; groups
theorem flags_within : Within (flags l.dynamic) flagTags := by
  unfold flags; groups

theorem parts_ : tags s shared false init fini l =
    names l.dynamic.metadata ++ (tables s shared l ++ (places s init fini l ++ (versions s l.dynamic ++ flags l.dynamic))) := by
  simp only [tags,tables,places,List.append_assoc]

theorem gone {a : List Row} {k : List Int} (h : Within a k) {n : Int} (no : n ∉ k) : a.lookup n = none := by
  rw [List.lookup_eq_none_iff]
  intro p mem
  exact bne_iff_ne.2 fun same => no (by rw [show n = p.1 from same]; exact h p mem)

theorem unlisted {a : List Row} {k : List Int} (h : Within a k) {n : Int} (no : n ∉ k) : a.filter (·.1 == n) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p mem same
  exact no (by rw [← show p.1 = n by simpa using same]; exact h p mem)

theorem every : Within (tags s shared false init fini l) (nameTags ++ tableTags ++ placeTags ++ versionTags ++ flagTags) := by
  rw [parts_]
  intro p mem
  simp only [List.mem_append] at mem ⊢
  rcases mem with m | m | m | m | m
  · exact .inl (.inl (.inl (.inl (names_within _ p m))))
  · exact .inl (.inl (.inl (.inr (tables_within s shared l p m))))
  · exact .inl (.inl (.inr (places_within s init fini l p m)))
  · exact .inl (.inr (versions_within s l p m))
  · exact .inr (flags_within l p m)

/-- No tag is negative. -/
theorem positive : ∀ p ∈ tags s shared false init fini l, 0 ≤ p.1 := by
  intro p mem
  have : ∀ n ∈ nameTags ++ tableTags ++ placeTags ++ versionTags ++ flagTags, (0:Int) ≤ n := by decide
  exact this _ (every s shared init fini l p mem)

theorem same_tag {p : Row} (pos : 0 ≤ p.1) (n : Nat) : ((seen p).1 == n) = (p.1 == (n:Int)) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  unfold seen; dsimp only; omega

theorem seen_lookup : ∀ {a : List Row}, (∀ p ∈ a, 0 ≤ p.1) → ∀ n : Nat, (a.map seen).lookup n = a.lookup (n:Int)
  | [], _, _ => rfl
  | p :: a, pos, n => by
    have here := same_tag (pos p List.mem_cons_self) n
    have rest := seen_lookup (fun q m => pos q (List.mem_cons_of_mem _ m)) n
    obtain ⟨x,v⟩ := p
    rw [List.map_cons]
    simp only [seen] at here ⊢
    rw [List.lookup_cons,List.lookup_cons]
    have flip1 : (n == x.toNat) = (x.toNat == n) := by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact eq_comm
    have flip2 : ((n:Int) == x) = (x == (n:Int)) := by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact eq_comm
    rw [flip1,flip2,here,rest]

theorem seen_filter {a : List Row} (pos : ∀ p ∈ a, 0 ≤ p.1) (n : Nat) : (a.map seen).filter (·.1 == n) = (a.filter (·.1 == (n:Int))).map seen := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun p mem => same_tag (pos p mem) n

/-! # What the earlier stages have to say -/

/-- DT_FLAGS, which `--disable-new-dtags` leaves out unless the file has static TLS. -/
def shown (d : DynInfo) : Nat := if d.metadata.legacy_rpath = true ∧ d.layout.dt_flags.val &&& 16 = 0 then 0 else d.layout.dt_flags.val

/-- Layout's record is about what the claim asks for. `read` finds the string at a place. -/
structure Tells (w : Wanted) (read : Nat → Option (List Nat)) : Prop where
  needed : l.dynamic.metadata.needed_off.val.map (fun x => read (offset x)) = w.needed.map some
  soname : l.dynamic.metadata.soname_off.toList.map (fun x => read (offset x)) = w.soname.toList.map some
  paths : l.dynamic.metadata.runpath_off.toList.map (fun x => (read (offset x),!l.dynamic.metadata.legacy_rpath)) = w.paths.toList.map fun p => (some p.1,p.2)
  /-- Filters and auditors. -/
  texts : ∀ (n : Nat) (text : List Nat), (n,text) ∈ w.texts → ∃ x, ((n:Int),x) ∈ names l.dynamic.metadata ∧ read x = some text
  only_ : ∀ p ∈ names l.dynamic.metadata, p.1 ∈ [0x7fffffff,0x7ffffffd,0x6ffffefc,0x6ffffefb] → ∃ text, (p.1.toNat,text) ∈ w.texts
  now : w.now = (decide (l.dynamic.layout.dt_flags.val &&& 8 ≠ 0) || l.dynamic.layout.dt_flags_1.val &&& 1 == 1)
  /-- A loader looks in a program first anyway. -/
  symbolic : w.shared = true → w.symbolic = decide (l.dynamic.layout.dt_flags.val &&& 2 ≠ 0)
  origin : l.dynamic.layout.dt_flags.val &&& 1 = 1 → w.origin = true
  flags1 : ∀ k ∈ (if w.shared then [0x8,0x20,0x40] else []) ++ [0x2,0x4,0x10,0x80,0x100,0x400,0x800,0x1000000],
    (l.dynamic.layout.dt_flags_1.val &&& k == k) = (w.flags1 &&& k == k)
  pie : w.shared = false → (l.dynamic.layout.dt_flags_1.val &&& 0x08000000 != 0) = w.pie
  settings : ∀ n ∈ foreign, (places s init fini l).lookup (n:Int) = w.settings.lookup n
  relative_ : l.relacount.val ≤ w.relative
  lone : l.dynamic.layout.gnu_flags_1.val = if w.lone then 1 else 0

/-! # The entries that a loader finds -/

variable {s shared init fini l}

theorem at_flags {n : Int} (a : n ∉ nameTags) (b : n ∉ tableTags) (c : n ∉ placeTags) (d : n ∉ versionTags) :
    (tags s shared false init fini l).lookup n = (flags l.dynamic).lookup n := by
  rw [parts_]
  simp only [List.lookup_append,gone (names_within _) a,gone (tables_within s shared l) b,gone (places_within s init fini l) c,gone (versions_within s l) d,Option.none_or]

theorem at_places {n : Int} (a : n ∉ nameTags) (b : n ∉ tableTags) (d : n ∉ versionTags) (e : n ∉ flagTags) :
    (tags s shared false init fini l).lookup n = (places s init fini l).lookup n := by
  rw [parts_]
  simp only [List.lookup_append,gone (names_within _) a,gone (tables_within s shared l) b,gone (versions_within s l) d,gone (flags_within l) e,Option.none_or,Option.or_none]

theorem at_tables {n : Int} (a : n ∉ nameTags) (c : n ∉ placeTags) (d : n ∉ versionTags) (e : n ∉ flagTags) :
    (tags s shared false init fini l).lookup n = (tables s shared l).lookup n := by
  rw [parts_]
  simp only [List.lookup_append,gone (names_within _) a,gone (places_within s init fini l) c,gone (versions_within s l) d,gone (flags_within l) e,Option.none_or,Option.or_none]

theorem of_names {n : Int} (b : n ∉ tableTags) (c : n ∉ placeTags) (d : n ∉ versionTags) (e : n ∉ flagTags) :
    (tags s shared false init fini l).filter (·.1 == n) = (names l.dynamic.metadata).filter (·.1 == n) := by
  rw [parts_]
  simp only [List.filter_append,unlisted (tables_within s shared l) b,unlisted (places_within s init fini l) c,unlisted (versions_within s l) d,
    unlisted (flags_within l) e,List.append_nil]

theorem flag_values (d : DynInfo) : (flags d).lookup 16 = (if d.layout.dt_flags.val &&& 2 ≠ 0 then some 0 else none) ∧
    ((flags d).lookup 24).isSome = decide ((d.metadata.legacy_rpath = true ∧ d.layout.dt_flags.val &&& 16 = 0) ∧ d.layout.dt_flags.val &&& 8 ≠ 0) ∧
    ((flags d).lookup 30).getD 0 = shown d ∧ ((flags d).lookup 0x6ffffffb).getD 0 = d.layout.dt_flags_1.val ∧
    ((flags d).lookup 0x6ffffdf4).getD 0 = d.layout.gnu_flags_1.val := by
  unfold flags shown
  generalize d.layout.dt_flags.val = f
  generalize d.layout.dt_flags_1.val = f1
  generalize d.layout.gnu_flags_1.val = g
  by_cases c : d.metadata.legacy_rpath = true ∧ f &&& 16 = 0
  · simp only [eq_true c,ite_true,true_and]
    by_cases a : f &&& 4 = 0 <;> by_cases b : f &&& 2 = 0 <;> by_cases e : f &&& 8 = 0 <;> by_cases h1 : f1 = 0 <;> by_cases h2 : g = 0 <;> simp [a,b,e,h1,h2,List.lookup]
  · simp only [eq_false c,ite_false,false_and]
    by_cases a : f &&& 4 = 0 <;> by_cases b : f &&& 2 = 0 <;> by_cases e : f = 0 <;> by_cases h1 : f1 = 0 <;> by_cases h2 : g = 0 <;> simp_all [List.lookup]

theorem named_values (m : DynamicMetadata) : (names m).filter (·.1 == 1) = m.needed_off.val.map (fun x => (1,offset x)) ∧
    (names m).filter (·.1 == 14) = m.soname_off.toList.map (fun x => (14,offset x)) ∧
    (names m).filter (·.1 == 15) = (if m.legacy_rpath then m.runpath_off.toList.map (fun x => (15,offset x)) else []) ∧
    (names m).filter (·.1 == 29) = (if m.legacy_rpath then [] else m.runpath_off.toList.map (fun x => (29,offset x))) := by
  have every {α : Type} (l : List α) (a n : Int) (f : α → Nat) : (l.map fun x => ((a,f x) : Row)).filter (·.1 == n) = if a = n then l.map (fun x => (a,f x)) else [] := by
    by_cases same : a = n
    · rw [ite_eq_left same,List.filter_eq_self]
      intro p mem
      obtain ⟨x,-,rfl⟩ := List.mem_map.1 mem
      simpa using same
    · rw [ite_eq_right same,List.filter_eq_nil_iff]
      intro p mem
      obtain ⟨x,-,rfl⟩ := List.mem_map.1 mem
      simpa using same
  have one {α : Type} (o : Option α) (a n : Int) (f : α → Nat) : (o.elim [] (fun x => [((a,f x) : Row)])).filter (·.1 == n) = if a = n then o.toList.map (fun x => (a,f x)) else [] := by
    have : o.elim [] (fun x => [((a,f x) : Row)]) = o.toList.map fun x => (a,f x) := by cases o <;> rfl
    rw [this]; exact every _ a n f
  unfold names
  refine ⟨?_,?_,?_,?_⟩ <;> cases m.legacy_rpath <;> simp [List.filter_append,every,one]

/-! # The conditions -/

/-- What `listed` proves about the section, as the loader's list. -/
def Read (s : Slice bald_layout_merge_types.OutputSection) (shared : Bool) (init fini : Option Std.U64) (l : TableLayout) (t : LoadedTables) : Prop :=
  t.view.tags = (tags s shared false init fini l).map seen

theorem tag_is {t : LoadedTables} (h : Read s shared init fini l t) (n : Nat) : t.view.tags.lookup n = (tags s shared false init fini l).lookup (n:Int) := by
  rw [h]; exact seen_lookup (positive s shared init fini l) n

theorem strings_are {t : LoadedTables} (h : Read s shared init fini l t) (n : Nat) :
    t.strings n = ((tags s shared false init fini l).filter (·.1 == (n:Int))).map fun p => t.view.string t.bytes p.2 := by
  unfold LoadedTables.strings
  rw [h,seen_filter (positive s shared init fini l) n,List.map_map]; rfl

theorem tags_right {t : LoadedTables} (h : Read s shared init fini l t) (packed : l.packed_size = none) {w : Wanted} (q : Rows) (tells : Tells s init fini l w (t.view.string t.bytes)) :
    ∀ part ∈ ["needed libraries","own name","search paths","other names","binding time","search order","flags","places of other tables","known tags"],
      (part,true) ∈ w.parts q t := by
  obtain ⟨n1,n14,n15,n29⟩ := named_values l.dynamic.metadata
  obtain ⟨f16,f24,f30,f1,fg⟩ := flag_values l.dynamic
  have t16 := (tag_is h 16).trans (at_flags (by decide) (by decide) (by decide) (by decide))
  have t24 := (tag_is h 24).trans (at_flags (by decide) (by decide) (by decide) (by decide))
  have t30 := (tag_is h 30).trans (at_flags (by decide) (by decide) (by decide) (by decide))
  have t1 := (tag_is h 0x6ffffffb).trans (at_flags (by decide) (by decide) (by decide) (by decide))
  have tg := (tag_is h 0x6ffffdf4).trans (at_flags (by decide) (by decide) (by decide) (by decide))
  have flags_ : t.flags = shown l.dynamic := by unfold LoadedTables.flags LoadedTables.tag; rw [t30]; exact f30
  have more_ : t.more = l.dynamic.layout.dt_flags_1.val := by unfold LoadedTables.more LoadedTables.tag; rw [t1]; exact f1
  have needed : ("needed libraries",true) ∈ w.parts q t := by
    refine List.mem_of_getElem? (i := 9) ?_
    refine congrArg (fun b => some ("needed libraries",b)) ?_
    rw [strings_are h,show ((1:Nat):Int) = 1 from rfl,of_names (by decide) (by decide) (by decide) (by decide),n1,List.map_map,beq_iff_eq]
    exact tells.needed
  have soname : ("own name",true) ∈ w.parts q t := by
    refine List.mem_of_getElem? (i := 10) ?_
    refine congrArg (fun b => some ("own name",b)) ?_
    rw [strings_are h,show ((14:Nat):Int) = 14 from rfl,of_names (by decide) (by decide) (by decide) (by decide),n14,List.map_map,beq_iff_eq]
    exact tells.soname
  have paths : ("search paths",true) ∈ w.parts q t := by
    refine List.mem_of_getElem? (i := 11) ?_
    refine congrArg (fun b => some ("search paths",b)) ?_
    rw [strings_are h,strings_are h,show ((15:Nat):Int) = 15 from rfl,show ((29:Nat):Int) = 29 from rfl,
      of_names (by decide) (by decide) (by decide) (by decide),of_names (by decide) (by decide) (by decide) (by decide),n15,n29]
    have said := tells.paths
    cases r_ : l.dynamic.metadata.runpath_off with
    | none =>
      rw [r_] at said
      cases w_ : w.paths with
      | none => cases l.dynamic.metadata.legacy_rpath <;> simp
      | some p => rw [w_] at said; simp at said
    | some x =>
      rw [r_] at said
      cases w_ : w.paths with
      | none => rw [w_] at said; simp at said
      | some p =>
        rw [w_] at said
        obtain ⟨a,b⟩ : t.view.string t.bytes (offset x) = some p.1 ∧ (!l.dynamic.metadata.legacy_rpath) = p.2 := by simpa using said
        cases legacy : l.dynamic.metadata.legacy_rpath <;> rw [legacy] at b <;> simp [← b,a]
  have texts : ("other names",true) ∈ w.parts q t := by
    refine List.mem_of_getElem? (i := 12) ?_
    refine congrArg (fun b => some ("other names",b)) ?_
    rw [List.all_eq_true]
    rintro ⟨n,text⟩ mem
    obtain ⟨x,row,read⟩ := tells.texts n text mem
    rw [List.contains_iff_mem,strings_are h]
    refine List.mem_map.2 ⟨((n:Int),x),List.mem_filter.2 ⟨?_,by simp⟩,read⟩
    rw [parts_]; exact List.mem_append_left _ row
  have now : ("binding time",true) ∈ w.parts q t := by
    refine List.mem_of_getElem? (i := 13) ?_
    refine congrArg (fun b => some ("binding time",b)) ?_
    rw [beq_iff_eq,tells.now]
    unfold SystemLink.View.eager
    rw [t24,t30,t1]
    erw [f24,f30,f1]
    unfold shown
    have eight : ∀ n : Nat, (n &&& 8 == 8) = decide (n &&& 8 ≠ 0) := by
      intro n
      have : n &&& 8 = 0 ∨ n &&& 8 = 8 := by
        have := Nat.and_two_pow n 3
        rw [show 2^3 = 8 from rfl] at this
        cases b : n.testBit 3 <;> simp [this,b]
      rcases this with z | z <;> simp [z]
    by_cases c : l.dynamic.metadata.legacy_rpath = true ∧ l.dynamic.layout.dt_flags.val &&& 16 = 0
    · simp only [c,and_self,true_and,ite_true]; simp
    · simp only [c,false_and,ite_false,decide_false,Bool.false_or,eight]
  have order : ("search order",true) ∈ w.parts q t := by
    have same (library : w.shared = true) : ((t.tag 16).isSome || t.flags &&& 2 != 0) = w.symbolic := by
      rw [tells.symbolic library,flags_]
      unfold LoadedTables.tag
      rw [t16]
      erw [f16]
      unfold shown
      by_cases b : l.dynamic.layout.dt_flags.val &&& 2 = 0
      · by_cases c : l.dynamic.metadata.legacy_rpath = true ∧ l.dynamic.layout.dt_flags.val &&& 16 = 0 <;> simp [b,c]
      · simp [b]
    refine List.mem_of_getElem? (i := 14) ?_
    refine congrArg (fun b => some ("search order",b)) ?_
    cases library : w.shared with
    | false => rfl
    | true => simp [same library]
  have bits : ("flags",true) ∈ w.parts q t := by
    refine List.mem_of_getElem? (i := 15) ?_
    refine congrArg (fun b => some ("flags",b)) ?_
    rw [flags_,more_]
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.or_eq_true]
    refine ⟨⟨?_,tells.flags1⟩,?_⟩
    · by_cases one : l.dynamic.layout.dt_flags.val &&& 1 = 1
      · exact .inr (tells.origin one)
      · refine .inl ?_
        unfold shown
        split
        · rfl
        · simpa using one
    cases shared_ : w.shared with
    | true => exact .inl rfl
    | false => exact .inr (tells.pie shared_)
  have settings : ("places of other tables",true) ∈ w.parts q t := by
    refine List.mem_of_getElem? (i := 16) ?_
    refine congrArg (fun b => some ("places of other tables",b)) ?_
    rw [Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
    constructor
    · intro n mem
      rw [beq_iff_eq]
      refine Eq.trans ?_ (tells.settings n mem)
      refine (tag_is h n).trans ?_
      have : ∀ n ∈ foreign, (n:Int) ∉ nameTags ∧ (n:Int) ∉ tableTags ∧ (n:Int) ∉ versionTags ∧ (n:Int) ∉ flagTags := by decide
      obtain ⟨a,b,c,d⟩ := this n mem
      exact at_places a b c d
    · intro n mem
      rcases (by simpa using mem : n = 0x6ffffff9 ∨ n = 0x6ffffffa) with rfl | rfl
      · rw [show t.tag 0x6ffffff9 = _ from (tag_is h _).trans (at_tables (by decide) (by decide) (by decide) (by decide))]
        have first : Within (symbols s l.dynamic ++ debug s l.dynamic shared) [6,11,5,10,4,0x6ffffef5,21] := by
          unfold symbols debug perhaps; groups
        unfold tables
        rw [List.lookup_append,gone first (by decide),Option.none_or]
        unfold relative
        split
        · simpa [List.lookup] using tells.relative_
        · rfl
      · rw [show t.tag 0x6ffffffa = _ from (tag_is h _).trans (at_tables (by decide) (by decide) (by decide) (by decide)),gone (tables_within s shared l) (by decide)]; rfl
  have known_ : ("known tags",true) ∈ w.parts q t := by
    refine List.mem_of_getElem? (i := 17) ?_
    refine congrArg (fun b => some ("known tags",b)) ?_
    rw [Bool.and_eq_true,List.all_eq_true]
    constructor
    · unfold LoadedTables.tag
      rw [tg,beq_iff_eq]
      exact fg.trans tells.lone
    · intro x mem
      have mem : x ∈ (tags s shared false init fini l).map seen := by rw [← h]; exact mem
      obtain ⟨p,row,rfl⟩ : ∃ p ∈ tags s shared false init fini l, seen p = x := List.mem_map.1 mem
      have pos := positive s shared init fini l p row
      show ((decide (p.1.toNat ≤ 37) && !([17,18,19] : List Nat).contains p.1.toNat) || w.texts.any (·.1 == p.1.toNat) || SystemLink.Stages.ordinary.contains p.1.toNat) = true
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
      rcases known s shared init fini l packed p row with m | ⟨-,le,no⟩ | m | ⟨m,-⟩
      · have in_ := names_within _ p m
        by_cases rest : p.1 ∈ [0x7fffffff,0x7ffffffd,0x6ffffefc,0x6ffffefb]
        · obtain ⟨text,listed⟩ := tells.only_ p m rest
          exact .inl (.inr (List.any_eq_true.2 ⟨_,listed,by simp⟩))
        · have : ∀ n ∈ nameTags, n ∉ [0x7fffffff,0x7ffffffd,0x6ffffefc,0x6ffffefb] → n.toNat ≤ 37 ∧ [17,18,19].contains n.toNat = false := by decide
          exact .inl (.inl (this _ in_ rest))
      · refine .inl (.inl ⟨by omega,?_⟩)
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
        simp; omega
      · have : ∀ n ∈ DynamicTags.ordinary, SystemLink.Stages.ordinary.contains n.toNat = true := by decide
        exact .inr (this _ m)
      · rw [m]; exact .inr (by decide)
  intro part mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The tags of the strings. -/
theorem strings_at {t : LoadedTables} (h : Read s shared init fini l t) {part : bald_layout_merge_types.OutputSection}
    (there : s.val[number l.dynamic.layout.dynstr_sec]? = some part) (loaded : part.flags.val &&& 2 ≠ 0) :
    t.tag 5 = some part.addr.val ∧ t.tag 10 = some (List.length (alloc.vec.Vec.val l.dynamic.metadata.dynstr)) := by
  have before_ : Within (about s l.dynamic.layout.dynsym_sec fun t => if t.flags.val &&& 2 ≠ 0 then [(6,t.addr.val),(11,24)] else []) [6,11] := by groups
  have here : (about s l.dynamic.layout.dynstr_sec fun t => if t.flags.val &&& 2 ≠ 0 then [(5,t.addr.val),(10,List.length (alloc.vec.Vec.val l.dynamic.metadata.dynstr))] else []) =
      [(5,part.addr.val),(10,List.length (alloc.vec.Vec.val l.dynamic.metadata.dynstr))] := by rw [about_found there,ite_eq_left loaded]
  constructor
  all_goals
    refine (tag_is h _).trans ((at_tables (by decide) (by decide) (by decide) (by decide)).trans ?_)
    unfold tables symbols
    simp only [List.append_assoc]
    rw [List.lookup_append,gone before_ (by decide),Option.none_or,here]
    rfl

/-- The condition "strings": the table is in memory as a whole, and its last name ends. -/
theorem strings_right {t : LoadedTables} (h : Read s shared init fini l t) {part : bald_layout_merge_types.OutputSection}
    (there : s.val[number l.dynamic.layout.dynstr_sec]? = some part) (loaded : part.flags.val &&& 2 ≠ 0) {p : Nat}
    (mapped : t.view.offset t.bytes part.addr.val (List.length (alloc.vec.Vec.val l.dynamic.metadata.dynstr)) = some p)
    (has : SystemLink.VersionBytes.Has t.bytes p ((alloc.vec.Vec.val l.dynamic.metadata.dynstr).map UScalar.val))
    (ends : (alloc.vec.Vec.val l.dynamic.metadata.dynstr).getLast? = some 0#u8) (w : Wanted) (q : Rows) : ("strings",true) ∈ w.parts q t := by
  obtain ⟨t5,t10⟩ := strings_at h there loaded
  generalize alloc.vec.Vec.val l.dynamic.metadata.dynstr = text at *
  have some_ : 0 < text.length := List.length_pos_iff.2 (by rintro rfl; simp at ends)
  refine List.mem_of_getElem? (i := 8) ?_
  refine congrArg (fun b => some ("strings",b)) ?_
  rw [t5,t10]
  dsimp only
  rw [mapped,Option.any_some,Bool.and_eq_true]
  refine ⟨by simpa using Nat.ne_of_gt some_,?_⟩
  have last := has (text.length-1) 0 (by rw [List.getElem?_map,← List.getLast?_eq_getElem?,ends]; rfl)
  rw [show p+text.length-1 = p+(text.length-1) by omega,last]; rfl

#print axioms tags_right
#print axioms strings_right
end ClaimedTags
