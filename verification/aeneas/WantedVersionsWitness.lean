import SymbolVersionsWitness
import WantedVersions

/-! A file for the link of `SymbolVersionsWitness`, so that the assumptions of `WantedVersions.read_right` can hold together: strings, then `.gnu.version_r`. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open PartialLoop (Gives)
open SymbolVersions (Asks symbolsOf required)
open ProvidedVersions (Provided)
open SymbolVersionsWitness
open LoadedVersions (letters)
open SystemLink (View)
open SystemLink.Stages (Wanted)
open SystemLink.VersionBytes (Has)
open Relr Relr.Mapping
open Relr.Dynamic (Writer.needs)
namespace WantedVersionsWitness

theorem file_of (x y : List Nat) (small : ∀ c ∈ x ++ y, c < 256) : ∃ b : ByteArray, b.size = x.length + y.length ∧ Has b 0 x ∧ Has b x.length y := by
  refine ⟨⟨((x ++ y).map UInt8.ofNat).toArray⟩,by simp [ByteArray.size],?_⟩
  have at_ : ∀ i v, (x ++ y)[i]? = some v → Elf.bytes ⟨((x ++ y).map UInt8.ofNat).toArray⟩ i = v := by
    intro i v h
    have lt := (List.getElem?_eq_some_iff.1 h).1
    have v_ := small v (List.mem_of_getElem? h)
    rw [Elf.bytes,dite_eq_left (by simpa [ByteArray.size] using lt)]
    change ((((x ++ y).map UInt8.ofNat).toArray)[i]'_).toNat = v
    rw [List.getElem?_eq_getElem lt] at h
    simp only [List.getElem_toArray,List.getElem_map,Option.some.inj h]
    simpa using Nat.mod_eq_of_lt v_
  refine ⟨fun i v h => ?_,fun i v h => at_ _ v ?_⟩
  · rw [Nat.zero_add]
    exact at_ i v (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h)
  · rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact h

theorem requirements_small : ∀ l, ∀ c ∈ Relr.Dynamic.Writer.requirements l, c < 256
  | [], c, h => by cases h
  | a :: l, c, h => by
    simp only [Relr.Dynamic.Writer.requirements,List.mem_append] at h
    have := fun w n => Relr.validOctets w n c
    have := requirements_small l c
    tauto

theorem needs_small : ∀ l, ∀ c ∈ Writer.needs l, c < 256
  | [], c, h => by cases h
  | a :: l, c, h => by
    simp only [Writer.needs,List.mem_append] at h
    have := fun w n => Relr.validOctets w n c
    have := requirements_small a.auxes c
    have := needs_small l c
    tauto

/-- One request for `x` with the version `V1` of the library `c`. -/
def wanted : Wanted :=
  ⟨[],[],[⟨[120],some ([99],[86,49]),false,0,false⟩],[],[],[],[[99]],none,none,[],false,false,false,false,false,0,false,[],0⟩

theorem asks (a : bald_input_types.DsoId × Slice Std.U8) : Asks libraries.val (symbolsOf libraries resolution ⟨[]⟩ inputs) inputs a ↔ a = (0#u32,version) := by
  constructor
  · rintro (⟨g,mem,here⟩ | ⟨o,mem,-⟩)
    · rcases (by simpa [inputs,anyInputs] using mem : g = 0#u32 ∨ g = 1#u32) with rfl | rfl
      · obtain ⟨one,two⟩ := SymbolVersions.one_version here given
        exact Prod.ext one two
      · obtain ⟨⟨source,h,-⟩,-⟩ := here
        cases h
    · cases mem
  · rintro rfl
    exact .inl ⟨0#u32,by simp [inputs],given⟩

theorem unmarked : SymbolVersions.marks inputs = [] := rfl

theorem is_c {v : List Nat × List Nat} {a : bald_input_types.DsoId × Slice Std.U8} (h : a = (0#u32,version)) : WantedVersions.Is libraries.val v a ↔ v = ([99],[86,49]) := by
  subst h
  constructor
  · rintro ⟨l,at_,rfl⟩
    obtain rfl : library = l := by simpa [libraries] using at_
    simp [letters,library,version,bytes]
  · rintro rfl
    exact ⟨library,by simp [libraries],by simp [letters,library,version,bytes]⟩

theorem needs : WantedVersions.Needs wanted libraries.val (symbolsOf libraries resolution ⟨[]⟩ inputs) inputs where
  listed a l h at_ := by
    obtain rfl := (asks a).1 h
    obtain rfl : library = l := by simpa [libraries] using at_
    simp [wanted,letters,library,bytes]
  used v := by
    constructor
    · intro h
      exact ⟨_,(asks _).2 rfl,(is_c rfl).2 (by simpa [wanted] using h)⟩
    · rintro ⟨a,h,v_⟩
      rw [(is_c ((asks a).1 h)).1 v_]
      simp [wanted]
  firm v h := ⟨(0#u32,version),.inl ⟨0#u32,by simp [inputs],given,rfl⟩,(is_c rfl).2 (by simpa [wanted] using h)⟩
  features v := by
    constructor
    · intro h; cases h
    · rintro ⟨a,⟨h,-⟩,-⟩
      rw [unmarked] at h; cases h
  apart d d' l l' h h' _ := by
    have := (List.getElem?_eq_some_iff.1 h).1
    have := (List.getElem?_eq_some_iff.1 h').1
    simp [libraries] at *
    exact UScalar.eq_of_val_eq (by omega)
  glibc _ a b h _ h' _ := by rw [(asks a).1 h,(asks b).1 h']

theorem v_solid : LoadedVersions.Solid version := by
  change 0#u8 ∉ version.val
  simp [version,bytes]

theorem c_solid : LoadedVersions.Solid library.soname.slice := by
  change 0#u8 ∉ library.soname.slice.val
  simp [library,bytes]

/-- Bald's tables for this link, one behind the other in a file: both conditions hold for what the reader finds. -/
theorem holds (par : bald_par.Par) : Gives (versions.build_requirements par table libraries resolution ⟨[]⟩ inputs) fun r => ∀ out, r.1 = .Ok out →
    (∀ v ∈ out.needed.val, v.auxes.val.length < 2^16) → r.2.val.length + (Writer.needs (out.needed.val.map LoadedVersions.need)).length < 2^32 →
    ∃ (b : ByteArray) (ss : List Mapping.Segment) (tags : List (Nat × Nat)) (versions : _) (optional : _) (mine : _), View.names Elf.number b ss tags = .ok (versions,optional,mine) ∧
      versions ≠ [] ∧ (∀ (i : Nat) (n : Std.U16), out.symbols.val[i]? = some n → n.val % 0x8000 ≤ 1 ∨ (versions.lookup (n.val % 0x8000)).isSome ∨ (mine.lookup (n.val % 0x8000)).isSome) ∧
      ∀ (t : SystemLink.Stages.LoadedTables) (q : SystemLink.Stages.Rows), t.view.versions = versions → t.view.optional = optional → t.view.own = mine →
        ("needed versions",true) ∈ wanted.parts q t ∧ ("defined versions",true) ∈ wanted.parts q t := by
  refine Gives.imp (required par table libraries resolution ⟨[]⟩ inputs (by simp [inputs,anyInputs])) fun r good out eq few small => ?_
  obtain ⟨grown,is⟩ := good out eq
  obtain ⟨n,-,-,finds,-⟩ := is.provided 0 _ _ _ rfl given
  have some_ : out.needed.val ≠ [] := by obtain ⟨need,h,-⟩ := finds; exact List.ne_nil_of_mem h
  have more : (Writer.needs (out.needed.val.map LoadedVersions.need)).length ≠ 0 := by
    cases h : out.needed.val with
    | nil => exact absurd h some_
    | cons a l => simp [Writer.needs,SystemLink.VersionBytes.octets_length]
  have rows : r.2.val.length ≠ 0 := by
    obtain ⟨more,eq⟩ := grown
    rw [← eq]; simp [table]
  generalize data_ : Writer.needs (out.needed.val.map LoadedVersions.need) = data at small more
  obtain ⟨b,size,one,two⟩ := file_of (r.2.val.map UScalar.val) data (by
    intro c h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x,-,rfl⟩ := List.mem_map.1 h; scalar_tac
    · exact needs_small _ c (data_ ▸ h))
  rw [List.length_map] at size two
  let ss : List Mapping.Segment := [⟨1,0,0,b.size,b.size⟩]
  have layout : layoutOk ss b.size = true := by
    simp [ss,layoutOk,well,limit]; omega
  have map_ : ∀ p n, 0 < n → p + n ≤ b.size → mapRange ss b.size p n = some p := by
    intro p n pos le
    have hit_ : hit p ⟨1,0,0,b.size,b.size⟩ = true := by simp [hit,limit]; omega
    simp [ss,mapRange,hit_,well,translate,limit]; omega
  have none_ : DefinedVersions.Defined (σ := World) none version ⟨[]⟩ false r.2.val ⟨.from [] (by simp),.from [] (by simp),.from [] (by simp),⟨[]⟩⟩ :=
    ⟨by simp,by simp,by simp,by simp,by simp,fun _ => rfl,by simp [MapLooks.look],by simp⟩
  have nobody : ∀ text, ¬DefinedVersions.Named (σ := World) none ⟨[]⟩ false text := by simp [DefinedVersions.Named]
  obtain ⟨versions,optional,mine,run,loaded,owned,both⟩ := WantedVersions.read_right (first := 0) (strings := 0)
    (tags := [(5,0),(0x6ffffffe,r.2.val.length),(0x6fffffff,out.needed.val.length)]) is
    (fun l h => (by simpa [libraries] using h : l = library) ▸ c_solid) (by intro a h; rw [(asks a).1 h]; exact v_solid) few none_ List.prefix_rfl (by simp) v_solid
    (fun text h => absurd h (nobody text)) (by simp) (.refl _) layout rfl (map_ 0 1 (by decide) (by omega)) one
    (by
      unfold WantedVersions.At
      rw [ite_eq_right (by simpa using some_),data_]
      exact ⟨_,_,rfl,rfl,map_ _ _ (by omega) (by omega),two⟩)
    (by simp [WantedVersions.At])
  refine ⟨b,ss,_,versions,optional,mine,run,fun none_ => ?_,fun i n at_ => ?_,fun t q one two three => both wanted q t one two three needs fun x => ?_⟩
  · have := loaded.found n _ _ library v_solid finds (by simp [libraries])
    rw [none_] at this; cases this
  · exact (WantedVersions.numbers_recorded is none_ loaded owned (by intro a h; rw [(asks a).1 h]; exact v_solid) (fun text h => absurd h (nobody text)) (by simp) at_).imp id
      (.imp And.right And.left)
  · constructor
    · intro h; cases h
    · rintro ⟨text,h,-⟩; exact absurd h (nobody text)

#print axioms holds
end WantedVersionsWitness
