import RunForward
import ReadTags
import DynamicTagsCases
import OpenedTags

/-! The dynamic section of a library, from what layout records to what a loader reads in the file. The command is
`ld.bfd -shared -soname m -rpath /x -z now -z origin -Bsymbolic` with the libraries `a` and `b`. Section `n` is at 100n. -/
open Aeneas Aeneas.Std Result ControlFlow RunForward
open bald_output_dyn_tags DynamicTags ClaimedTags
open SystemLink (View)
open SystemLink.Stages (LoadedTables Wanted Rows)
open Relr Relr.Elf
namespace DynamicTagsExample
open DynamicTagsCases (vec sections metadata layout)

def text : List Std.U8 := [0#u8, 97#u8,0#u8, 98#u8,0#u8, 109#u8,0#u8, 47#u8,120#u8,0#u8]
def library : TableLayout where
  dynamic := { metadata := { metadata with dynstr := vec text, needed_off := vec [1#u32,3#u32], soname_off := some 5#u32, runpath_off := some 7#u32 },
               layout := { layout with dt_flags := 11#u64, dt_flags_1 := 129#u64 } }
  got_addr := 0#u64
  relacount := 3#u64
  packed_size := none
  relocation_range := none
  mark_plt := false
  variant_cc := none

/-- The tags and their values. -/
def expected : List (Nat × Nat) := [(1,1),(1,3),(14,5),(29,7), (6,100),(11,24),(5,200),(10,10),(0x6ffffef5,300), (0x6ffffff9,3), (12,77),(13,78),(25,700),(27,70),
  (7,400),(8,40),(9,24), (2,50),(20,7),(23,500),(3,600), (0x6ffffff0,800),(0x6ffffffe,900),(0x6fffffff,1), (16,0),(30,11),(0x6ffffffb,129)]

theorem tags_ : (tags sections true false (some 77#u64) (some 78#u64) library).map seen = expected := by
  decide +kernel

theorem made : ∃ v, entries .X86_64 sections true false (some 77#u64) (some 78#u64) library = ok (.Ok v) := by
  forward [library,sections,metadata,layout,vec,text,bald_args_elf_formats.DT_AARCH64_MEMTAG,bald_elf_types.DF_TEXTREL,bald_elf_types.DF_SYMBOLIC,bald_elf_types.DF_BIND_NOW,bald_elf_types.DF_STATIC_TLS]

theorem plain : Plain library := ⟨rfl,rfl,rfl,rfl,rfl,Slice.from_val _ _⟩

/-- Bald's entries: these tags, and three empty ones that fill the section. -/
theorem written : ∃ v, entries .X86_64 sections true false (some 77#u64) (some 78#u64) library = ok (.Ok v) ∧ v.val.length = 30 ∧
    rows v = tags sections true false (some 77#u64) (some 78#u64) library ++ (0,0) :: List.replicate 2 (0,0) := by
  obtain ⟨v,run⟩ := made
  obtain ⟨k,is,long⟩ := listed sections true false (some 77#u64) (some 78#u64) library plain (by simp only [library,layout]; scalar_tac) _ run v rfl
  have long : v.val.length = 30 := long
  have count := congrArg List.length is
  have some_ : (tags sections true false (some 77#u64) (some 78#u64) library).length = 27 := by
    rw [← List.length_map (f := seen),tags_]; rfl
  simp only [rows,List.length_map,List.length_append,List.length_cons,List.length_replicate,some_,long] at count
  obtain rfl : k = 2 := by omega
  exact ⟨v,run,long,is⟩

/-- The flags (DT_FLAGS_1) are an entry that every loader knows. -/
theorem all_known : ∃ flags ∈ tags sections true false (some 77#u64) (some 78#u64) library, seen flags = (0x6ffffffb,129) ∧
    (flags ∈ names library.dynamic.metadata ∨ Fine library.dynamic flags) := by
  have there : ((0x6ffffffb,129) : Nat × Nat) ∈ (tags sections true false (some 77#u64) (some 78#u64) library).map seen := by rw [tags_]; decide +kernel
  obtain ⟨r,row,is⟩ := List.mem_map.mp there
  exact ⟨r,row,is,known sections true (some 77#u64) (some 78#u64) library rfl r row⟩

/-- The file has the names, and then the section. -/
def data : List Nat := (text.map UScalar.val ++ List.replicate 6 0) ++ ((expected ++ (0,0) :: List.replicate 2 (0,0)).flatMap DirectoryBytes.bytes) ++ []
def file : ByteArray := ⟨(data.map UInt8.ofNat).toArray⟩
def load : Mapping.Segment := ⟨1,0,200,496,496⟩
def dynamic : Mapping.Segment := ⟨2,16,216,480,480⟩

theorem holds_data : SystemLink.VersionBytes.Has file 0 data := by
  have small : ∀ x ∈ data, x < 256 := by decide +kernel
  intro i v at_
  have less := small v (List.mem_of_getElem? at_)
  rw [Nat.zero_add]
  have lt : i < data.length := (List.getElem?_eq_some_iff.mp at_).1
  have is := (List.getElem?_eq_some_iff.mp at_).2
  unfold Elf.bytes
  rw [dite_eq_left (by simpa [file,ByteArray.size] using lt)]
  have get : file.get i (by simpa [file,ByteArray.size] using lt) = UInt8.ofNat data[i] := by simp [file,ByteArray.get]
  rw [get,is]
  simp
  omega

/-- **What a loader reads in the file** are the tags, up to the first empty one. -/
theorem read : View.directory .x86 file dynamic = .ok expected := by
  obtain ⟨v,_,long,is⟩ := written
  rw [← tags_]
  refine ReadTags.read_tags (l := library) (s := sections) (shared := true) (init := some 77#u64) (fini := some 78#u64) (v := v) rfl (by simp [library,metadata,vec]) is (by rw [long]; rfl) ?_
  have : ((rows v).flatMap fun p => DirectoryBytes.bytes (seen p)) = (expected ++ (0,0) :: List.replicate 2 (0,0)).flatMap DirectoryBytes.bytes := by
    rw [← tags_,← List.flatMap_map,is,List.map_append,List.map_cons,List.map_replicate]; rfl
  rw [this]
  exact holds_data.part

def loaded : LoadedTables where
  bytes := file
  view := { machine := .x86, kind := 3, start := 0, segments := [load,dynamic], access := [], physical := [], tags := expected, interp := none, entries := [], sites := {},
            versions := [], optional := [], own := [] }

/-- What the command asks for. -/
def asked : Wanted := { (default : Wanted) with
  needed := [[97],[98]], soname := some [109], paths := some ([47,120],true), shared := true, now := true, origin := true, symbolic := true, flags1 := 128, relative := 3
  settings := [(2,50),(3,600),(7,400),(8,40),(9,24),(12,77),(13,78),(20,7),(23,500),(25,700),(27,70)] }

theorem told : Tells sections (some 77#u64) (some 78#u64) library asked (loaded.view.string loaded.bytes) where
  needed := by decide +kernel
  soname := by decide +kernel
  paths := by decide +kernel
  texts := fun _ _ mem => by cases mem
  only_ := by simp [names,library,metadata,vec]
  now := by decide +kernel
  symbolic := by decide +kernel
  origin := by decide +kernel
  flags1 := by decide +kernel
  pie := nofun
  settings := by decide +kernel
  relative_ := by decide +kernel
  lone := by decide +kernel

/-- **The conditions of the claim hold for this library.** -/
theorem right (q : SystemLink.Stages.Rows) : (∀ part ∈ ["needed libraries","own name","search paths","other names","binding time","search order","flags","places of other tables","known tags"],
    (part,true) ∈ asked.parts q loaded) ∧ ("strings",true) ∈ asked.parts q loaded := by
  have found : Read sections true (some 77#u64) (some 78#u64) library loaded := tags_.symm
  refine ⟨tags_right found rfl q told,?_⟩
  refine strings_right found (part := DynamicTagsCases.place 2) rfl (by decide +kernel) (p := 0) (by decide +kernel) ?_ (by decide +kernel) asked q
  have first : data = [] ++ text.map UScalar.val ++ data.drop 10 := by decide +kernel
  have all := holds_data
  rw [first] at all
  exact all.part

/-- The file has relocations and a PLT, but no packed relocations. -/
theorem tables_whole : View.Whole expected 7 8 9 24 ∧ View.Whole expected 36 35 37 8 ∧ View.Whole expected 23 2 20 7 :=
  OpenedTags.whole (t := loaded) (l := library) (s := sections) (shared := true) (init := some 77#u64) (fini := some 78#u64) tags_.symm rfl

#print axioms written
#print axioms all_known
#print axioms read
#print axioms told
#print axioms right
#print axioms tables_whole
end DynamicTagsExample
