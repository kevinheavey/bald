import LoadedVersions
import TablesStage

/-! The conditions "needed versions" and "defined versions" of `TablesClaim`: the loader reads exactly the versions that the link needs and defines. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId)
open LoaderNames (closed)
open NumberedVersions (Says)
open SymbolVersions (Finds Versioned Asks Strict marks heeded)
open ProvidedVersions (Provided)
open GlibcFeatures (Glibc)
open DefinedVersions (Defined Named)
open OwnVersions (Belongs Reads)
open LoadedVersions (letters Solid)
open SystemLink.Stages (Wanted Rows LoadedTables)
open Std (HashSet)
namespace WantedVersions
variable {σ : Type} [Foreign σ] [Calls σ]

theorem letters_inj {a b : Slice Std.U8} (h : letters a = letters b) : a = b :=
  Slice.ext _ _ (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) h)

/-- A version of a library, by their names. -/
def Is (dsos : List (bald_dynamic.SharedObject (σ := σ))) (v : List Nat × List Nat) (a : DsoId × Slice Std.U8) : Prop :=
  ∃ library, dsos[a.1.val]? = some library ∧ v = (letters library.soname.slice,letters a.2)

/-- Something needs the version for sure: only a weak reference of an LLD link does not. -/
def Firm (dsos : List (bald_dynamic.SharedObject (σ := σ))) (s : symbols.Symbols (σ := σ)) (inputs : versions.RequirementInputs) (a : DsoId × Slice Std.U8) : Prop :=
  (∃ g ∈ inputs.dynsyms.val, Provided s g a.1 a.2 ∧ LinkedVersions.firm s.lld s.resolution.globals.val g = true) ∨
    ∃ o ∈ inputs.aliases.versions.val, heeded dsos inputs.lld o = some a

/-- The version marks a feature that the file uses, for a glibc that it needs. -/
def Marks (dsos : List (bald_dynamic.SharedObject (σ := σ))) (s : symbols.Symbols (σ := σ)) (inputs : versions.RequirementInputs) (a : DsoId × Slice Std.U8) : Prop :=
  a.2.val.map (·.val) ∈ marks inputs ∧ ∃ w, Asks dsos s inputs (a.1,w) ∧ Glibc id dsos (a.1,w)

/-- The versions in `Wanted` are those that Bald's symbols and copied variables have. -/
structure Needs (w : Wanted) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (s : symbols.Symbols (σ := σ)) (inputs : versions.RequirementInputs) : Prop where
  listed : ∀ a library, Asks dsos s inputs a → dsos[a.1.val]? = some library → letters library.soname.slice ∈ w.needed
  used : ∀ v, v ∈ w.copies.filterMap (·.version) ++ w.requests.filterMap (·.version) ↔ ∃ a, Asks dsos s inputs a ∧ Is dsos v a
  firm : ∀ v, v ∈ w.copies.filterMap (·.version) ++ (w.requests.filter (!·.optional)).filterMap (·.version) → ∃ a, Firm dsos s inputs a ∧ Is dsos v a
  features : ∀ v, v ∈ w.features ↔ ∃ a, Marks dsos s inputs a ∧ Is dsos v a
  /-- No two libraries have the same name, and GNU ld has one glibc. -/
  apart : ∀ (d d' : DsoId) l l', dsos[d.val]? = some l → dsos[d'.val]? = some l' → letters l.soname.slice = letters l'.soname.slice → d = d'
  glibc : inputs.lld = false → ∀ a b, Asks dsos s inputs a → Glibc id dsos a → Asks dsos s inputs b → Glibc id dsos b → a.1 = b.1

/-- What `LoadedVersions.needs_loaded` says about the versions that the loader reads, and those that it only warns about. -/
structure Loaded (dsos : List (bald_dynamic.SharedObject (σ := σ))) (s : symbols.Symbols (σ := σ)) (inputs : versions.RequirementInputs) (table : List Std.U8)
    (out : versions.Requirements) (versions : List (Nat × List Nat × List Nat)) (optional : List Nat) : Prop where
  found : ∀ n d v library, Solid v → Finds table dsos out.needed.val n d v → dsos[d.val]? = some library →
    versions.lookup n.val = some (letters library.soname.slice,letters v)
  only_ : ∀ p ∈ versions, ∃ (n : Std.U16) (d : DsoId) (v : Slice Std.U8) (library : bald_dynamic.SharedObject (σ := σ)),
    p = (n.val,letters library.soname.slice,letters v) ∧ Finds table dsos out.needed.val n d v ∧ dsos[d.val]? = some library ∧
      (Asks dsos s inputs (d,v) ∨ v.val.map (·.val) ∈ marks inputs ∧ ∃ w, Asks dsos s inputs (d,w) ∧ Glibc id dsos (d,w))
  weak : ∀ n : Std.U16, n.val ∈ optional → ¬Strict out.needed.val n

/-- One text at a place of the table. -/
theorem one_text {rest : List Std.U8} {a b : Slice Std.U8} (one : closed a <+: rest) (two : closed b <+: rest) (pa : Solid a) (pb : Solid b) : a = b := by
  have until_ : ∀ {s : Slice Std.U8}, closed s <+: rest → Solid s → s.val = rest.takeWhile (· ≠ 0#u8) := by
    intro s ⟨more,eq⟩ plain
    have all_ : ∀ c ∈ s.val, decide (c ≠ 0#u8) = true := fun c mem => decide_eq_true fun h => plain (h ▸ mem)
    rw [← eq,closed,List.append_assoc,List.takeWhile_append_of_pos all_]
    simp
  exact Slice.ext _ _ ((until_ one pa).trans (until_ two pb).symm)

theorem lookup_mem {α : Type} : ∀ {l : List (Nat × α)} {n : Nat} {x : α}, l.lookup n = some x → (n,x) ∈ l
  | [], _, _, h => by cases h
  | (m,y) :: l, n, x, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i same
      obtain rfl := Option.some.inj h
      rw [show n = m by simpa using same]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- Every version that the symbols ask for has a number, and a firm one no weak record. -/
theorem numbered {table : List Std.U8} {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {s : symbols.Symbols (σ := σ)} {inputs : versions.RequirementInputs}
    {out : versions.Requirements} (is : Versioned table dsos s inputs out) {a : DsoId × Slice Std.U8} :
    (Asks dsos.val s inputs a → ∃ n, Finds table dsos.val out.needed.val n a.1 a.2) ∧
      (Firm dsos.val s inputs a → ∃ n, Finds table dsos.val out.needed.val n a.1 a.2 ∧ Strict out.needed.val n) := by
  have copied : ∀ o ∈ inputs.aliases.versions.val, heeded dsos.val inputs.lld o = some a → ∃ n, Finds table dsos.val out.needed.val n a.1 a.2 ∧ Strict out.needed.val n := by
    intro o mem here
    obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
    obtain ⟨n,-,right⟩ := is.copied i o at_ (.inr (by rw [here]; rfl))
    rw [here] at right
    exact ⟨n,right.2⟩
  constructor
  · rintro (⟨g,mem,here⟩ | ⟨o,mem,here⟩)
    · obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
      obtain ⟨n,-,-,finds,-⟩ := is.provided i g a.1 a.2 at_ here
      exact ⟨n,finds⟩
    · obtain ⟨n,finds,-⟩ := copied o mem here
      exact ⟨n,finds⟩
  · rintro (⟨g,mem,here,firm_⟩ | ⟨o,mem,here⟩)
    · obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
      obtain ⟨n,-,-,finds,strict⟩ := is.provided i g a.1 a.2 at_ here
      exact ⟨n,finds,strict firm_⟩
    · exact copied o mem here

/-- The condition "needed versions". -/
theorem needed_right {table : List Std.U8} {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {s : symbols.Symbols (σ := σ)} {inputs : versions.RequirementInputs}
    {out : versions.Requirements} (is : Versioned table dsos s inputs out) {w : Wanted} (r : Rows) {t : LoadedTables} (needs : Needs w dsos.val s inputs)
    (loaded : Loaded dsos.val s inputs table out t.view.versions t.view.optional) (libraries : ∀ library ∈ dsos.val, Solid library.soname.slice)
    (solid : ∀ a, Asks dsos.val s inputs a → Solid a.2) : ("needed versions",true) ∈ w.parts r t := by
  have marked : ∀ v : Slice Std.U8, v.val.map (·.val) ∈ marks inputs → Solid v := by
    intro v mem zero
    have : 0 ∈ v.val.map (·.val) := List.mem_map.2 ⟨_,zero,rfl⟩
    unfold marks at mem
    rcases List.mem_append.1 mem with mem | mem <;> split at mem <;> simp only [List.mem_singleton,List.not_mem_nil] at mem <;>
      (rw [mem] at this; revert this; decide)
  have wanted : ∀ a, Asks dsos.val s inputs a ∨ Marks dsos.val s inputs a → ∀ v, Is dsos.val v a →
      v ∈ w.features ++ w.copies.filterMap (·.version) ++ w.requests.filterMap (·.version) := by
    intro a why v v_
    rw [List.append_assoc]
    rcases why with h | h
    · exact List.mem_append_right _ ((needs.used v).2 ⟨a,h,v_⟩)
    · exact List.mem_append_left _ ((needs.features v).2 ⟨a,h,v_⟩)
  have feature : ∀ v ∈ w.features, ∃ a n, Is dsos.val v a ∧ Solid a.2 ∧ Finds table dsos.val out.needed.val n a.1 a.2 ∧ Strict out.needed.val n := by
    intro v mem
    obtain ⟨a,⟨mark,x,asks,glibc⟩,v_⟩ := (needs.features v).1 mem
    obtain ⟨d,u,n,text,same,finds,strict,x',asks',glibc'⟩ := is.marked _ mark a.1 x asks glibc
    have d_ : d = a.1 := by
      cases lld : inputs.lld with
      | true => exact same lld
      | false => exact needs.glibc lld (d,x') (a.1,x) asks' glibc' asks glibc
    obtain rfl : u = a.2 := letters_inj text
    subst d_
    exact ⟨a,n,v_,marked _ mark,finds,strict⟩
  have there : ∀ v ∈ w.features ++ w.copies.filterMap (·.version) ++ w.requests.filterMap (·.version), ∃ a n, Is dsos.val v a ∧ Solid a.2 ∧
      Finds table dsos.val out.needed.val n a.1 a.2 := by
    intro v mem
    rw [List.append_assoc] at mem
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨a,n,v_,plain,finds,-⟩ := feature v mem
      exact ⟨a,n,v_,plain,finds⟩
    · obtain ⟨a,asks,v_⟩ := (needs.used v).1 mem
      obtain ⟨n,finds⟩ := (numbered is).1 asks
      exact ⟨a,n,v_,solid a asks,finds⟩
  -- A record with these names has this owner.
  obtain ⟨who,once,own⟩ := is.owner
  have theirs : ∀ n (a : DsoId × Slice Std.U8) library, Solid a.2 → dsos.val[a.1.val]? = some library → Finds table dsos.val out.needed.val n a.1 a.2 →
      who n = some a := by
    rintro n a library plain at_ ⟨need,hn,q,hq,rfl,tells,library1,at_1,name_⟩
    obtain rfl := Option.some.inj (at_.symm.trans at_1)
    obtain ⟨b,who_,tells3,⟨library3,at_3,name3⟩,why⟩ := own need hn q hq
    have text_ := one_text tells3.2 tells.2 (why.elim (solid b) (marked b.2)) plain
    have names := one_text name3 name_ (libraries _ (List.mem_of_getElem? at_3)) (libraries _ (List.mem_of_getElem? at_))
    rw [who_]
    exact congrArg some (Prod.ext (needs.apart _ _ _ _ at_3 at_ (congrArg letters names)) text_)
  refine List.mem_of_getElem? (i := 6) ?_
  change some ("needed versions",_) = some ("needed versions",true)
  refine congrArg (fun b => some ("needed versions",b)) ?_
  simp only [Bool.and_eq_true,List.all_eq_true,HashSet.contains_ofList,List.contains_iff_mem,List.any_eq_true,beq_iff_eq,HashSet.mem_toList,HashSet.mem_ofList]
  refine ⟨⟨fun p mem => ?_,fun v mem => ?_⟩,fun p mem => ?_⟩
  · obtain ⟨n,d,v,library,rfl,-,at_,why⟩ := loaded.only_ p mem
    have v_ : Is dsos.val (letters library.soname.slice,letters v) (d,v) := ⟨library,at_,rfl⟩
    refine ⟨wanted (d,v) (why.imp_right id) _ v_,?_⟩
    rcases why with h | ⟨-,x,h,-⟩
    · exact needs.listed _ _ h at_
    · exact needs.listed _ _ h at_
  · obtain ⟨a,n,⟨library,at_,rfl⟩,plain,finds⟩ := there v mem
    exact ⟨_,lookup_mem (loaded.found n a.1 a.2 library plain finds at_),rfl⟩
  · obtain ⟨n,d,v,library,rfl,finds,at_,why⟩ := loaded.only_ p mem
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro both
    obtain ⟨weak,mem⟩ := Bool.and_eq_true_iff.1 both
    have weak := loaded.weak n (by simpa using weak)
    simp only [List.contains_iff_mem,List.append_assoc] at mem
    obtain ⟨a,n',⟨library',at_',eq⟩,plain',finds',strict⟩ : ∃ a n, Is dsos.val (letters library.soname.slice,letters v) a ∧ Solid a.2 ∧
        Finds table dsos.val out.needed.val n a.1 a.2 ∧ Strict out.needed.val n := by
      rcases List.mem_append.1 mem with mem | mem
      · exact feature _ mem
      · obtain ⟨a,firm_,v_⟩ := needs.firm _ mem
        obtain ⟨n,finds,strict⟩ := (numbered is).2 firm_
        exact ⟨a,n,v_,solid a (firm_.imp (fun ⟨g,mem,here,_⟩ => ⟨g,mem,here⟩) id),finds,strict⟩
    obtain ⟨names,text⟩ := Prod.mk.inj eq
    have a_ : a = (d,v) := Prod.ext (needs.apart _ _ _ _ at_' at_ names.symm) (letters_inj text).symm
    have mine := theirs n (d,v) library (why.elim (solid _) fun h => marked v h.1) at_ finds
    have same := once _ _ _ mine (a_ ▸ theirs n' a library' plain' at_' finds')
    exact weak (same ▸ strict)

section
variable {script : Option (bald_version_script.VersionScript (σ := σ))} {base : Slice Std.U8} {explicit : DefinedVersions.Versions} {undeclared : Bool}

/-- The versions in `Wanted` are those that the script defines, and in some links those that only `.symver` names. -/
def Owns (w : Wanted) (script : Option (bald_version_script.VersionScript (σ := σ))) (explicit : DefinedVersions.Versions) (undeclared : Bool) : Prop :=
  ∀ x, x ∈ w.versions ↔ ∃ text, Named script explicit undeclared text ∧ x = letters text

omit [Calls σ] in
/-- Each version has a record. A map has one entry for a key. -/
theorem recorded {table : List Std.U8} {out : versions.Definitions} (is : Defined script base explicit undeclared table out)
    (keys : (explicit.entries.map (·.1)).Nodup) {text : Slice Std.U8} (named : Named script explicit undeclared text) :
    ∃ v, Belongs out.records.val table v text := by
  rcases named with ⟨s,n,some_,mem,name_⟩ | ⟨yes,p,mem,full,rfl⟩
  · obtain ⟨long,each⟩ := is.nodes s some_
    obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
    have lt := (List.getElem?_eq_some_iff.1 at_).1
    have here := each i n _ at_ (List.getElem?_eq_getElem (by omega))
    rw [name_] at here
    exact ⟨_,here⟩
  · obtain ⟨g,x,default⟩ := p
    obtain ⟨v,look_⟩ := Option.isSome_iff_exists.1 (is.all yes g x default mem full)
    obtain ⟨x',default',mem',bound_⟩ := is.explicit_ g v look_
    obtain ⟨rfl,-⟩ := Prod.mk.inj (Prod.mk.inj (List.inj_on_of_nodup_map keys mem' mem rfl)).2
    rw [DefinedVersions.Bound,ite_eq_right full] at bound_
    obtain ⟨n,belongs,-⟩ := bound_
    exact ⟨n,belongs⟩

omit [Calls σ] in
/-- The condition "defined versions". -/
theorem defined_right {table : List Std.U8} {out : versions.Definitions} (is : Defined script base explicit undeclared table out)
    (keys : (explicit.entries.map (·.1)).Nodup) {w : Wanted} (r : Rows) {t : LoadedTables} (owns : Owns w script explicit undeclared)
    (solid : ∀ text, Named script explicit undeclared text → Solid text) (loaded : LoadedVersions.Owned t.view.own out.records.val table)
    (only_ : ∀ p ∈ t.view.own, ∃ text, Named script explicit undeclared text ∧ p.2 = letters text) : ("defined versions",true) ∈ w.parts r t := by
  refine List.mem_of_getElem? (i := 7) ?_
  change some ("defined versions",_) = some ("defined versions",true)
  refine congrArg (fun b => some ("defined versions",b)) ?_
  simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,List.contains_iff_mem]
  refine ⟨fun x mem => ?_,fun p mem => (owns _).2 (only_ p mem)⟩
  obtain ⟨text,named,rfl⟩ := (owns x).1 mem
  obtain ⟨v,belongs⟩ := recorded is keys named
  exact ⟨_,lookup_mem (loaded.1 v text (solid _ named) belongs),rfl⟩
end

open SystemLink (View)
open SystemLink.VersionBytes (Has)
open Relr Relr.Mapping
open Relr.Dynamic (Writer.needs Writer.defs)

theorem goes_on {α β : Type} {x : SystemLink.Result α} {a : α} (h : x = .ok a) (f : α → SystemLink.Result β) : (x >>= f) = f a := by rw [h]; rfl

/-- Where a file has a table: the tag of its address, that of its number of records, and the bytes. A file without records has neither tag. -/
def At (b : ByteArray) (ss : List Mapping.Segment) (tags : List (Nat × Nat)) (place number count : Nat) (data : List Nat) : Prop :=
  if count = 0 then tags.lookup place = none ∧ tags.lookup number = none
  else ∃ first off, tags.lookup place = some first ∧ tags.lookup number = some count ∧ mapRange ss b.size first data.length = some off ∧ Has b off data

/-- The versions that the claim's reader finds in a file with these tables and strings. Both conditions of `TablesClaim` follow. -/
theorem read_right {b : ByteArray} {ss : List Mapping.Segment} {tags : List (Nat × Nat)} {table own_table : List Std.U8} {first strings : Nat}
    {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {s : symbols.Symbols (σ := σ)} {inputs : versions.RequirementInputs} {out : versions.Requirements}
    (is : Versioned table dsos s inputs out) (libraries : ∀ library ∈ dsos.val, Solid library.soname.slice)
    (solid : ∀ a, Asks dsos.val s inputs a → Solid a.2) (count : ∀ v ∈ out.needed.val, v.auxes.val.length < 2^16)
    {script : Option (bald_version_script.VersionScript (σ := σ))} {base : Slice Std.U8} {explicit : DefinedVersions.Versions} {undeclared : Bool}
    {defined : versions.Definitions} (own : Defined script base explicit undeclared own_table defined) (grown : own_table <+: table)
    (keys : (explicit.entries.map (·.1)).Nodup) (plain : Solid base) (named : ∀ text, Named script explicit undeclared text → Solid text)
    (parents : ∀ v ∈ defined.records.val, v.parent_name_offsets.val.length + 1 < 2^16) {records : List bald_layout_types.VerDef}
    (marked : MarkedVersions.Marked defined.records.val records)
    (layout : layoutOk ss b.size = true) (at_ : tags.lookup 5 = some first) (mapped : mapRange ss b.size first 1 = some strings)
    (placed : Has b strings (table.map UScalar.val))
    (needs_ : At b ss tags 0x6ffffffe 0x6fffffff out.needed.val.length (Writer.needs (out.needed.val.map LoadedVersions.need)))
    (defs_ : At b ss tags 0x6ffffffc 0x6ffffffd records.length (Writer.defs (records.map LoadedVersions.definition))) :
    ∃ versions optional mine, View.names Elf.number b ss tags = .ok (versions,optional,mine) ∧ Loaded dsos.val s inputs table out versions optional ∧
      LoadedVersions.Owned mine defined.records.val own_table ∧
      ∀ (w : Wanted) (r : Rows) (t : LoadedTables), t.view.versions = versions → t.view.optional = optional → t.view.own = mine →
        Needs w dsos.val s inputs → Owns w script explicit undeclared → ("needed versions",true) ∈ w.parts r t ∧ ("defined versions",true) ∈ w.parts r t := by
  have same : defined.records.val.length = records.length := marked.length_eq
  have own_placed : Has b strings (own_table.map UScalar.val) := by
    obtain ⟨more,rfl⟩ := grown
    intro i v h
    refine placed i v ?_
    rw [List.map_append,List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  obtain ⟨versions,optional,run,loaded⟩ : ∃ versions optional,
      (tags.lookup 0x6ffffffe = none ∧ tags.lookup 0x6fffffff = none ∧ versions = [] ∧ optional = [] ∨
        ∃ p n, tags.lookup 0x6ffffffe = some p ∧ tags.lookup 0x6fffffff = some n ∧ View.needs Elf.number b ss strings p n = .ok (versions,optional)) ∧ Loaded dsos.val s inputs table out versions optional := by
    unfold At at needs_
    split at needs_
    · rename_i none_
      have none_ := List.length_eq_zero_iff.1 none_
      refine ⟨[],[],.inl ⟨needs_.1,needs_.2,rfl,rfl⟩,?_,by simp,by simp⟩
      rintro n d v library - ⟨need,mem,-⟩
      rw [none_] at mem; cases mem
    · obtain ⟨p,off,one,two,room,bytes⟩ := needs_
      obtain ⟨versions,optional,run,found,-,only_,weak⟩ := LoadedVersions.needs_loaded is placed libraries solid count layout room bytes
      exact ⟨versions,optional,.inr ⟨_,_,one,two,run⟩,found,only_,weak⟩
  obtain ⟨mine,run',owned,only_⟩ : ∃ mine,
      (tags.lookup 0x6ffffffc = none ∧ tags.lookup 0x6ffffffd = none ∧ mine = [] ∨
        ∃ p n, tags.lookup 0x6ffffffc = some p ∧ tags.lookup 0x6ffffffd = some n ∧ View.defs Elf.number b ss strings p n = .ok mine) ∧ LoadedVersions.Owned mine defined.records.val own_table ∧
        ∀ p ∈ mine, ∃ text, Named script explicit undeclared text ∧ p.2 = letters text := by
    unfold At at defs_
    split at defs_
    · rename_i none_
      refine ⟨[],.inl ⟨defs_.1,defs_.2,rfl⟩,⟨?_,fun _ _ => rfl⟩,by simp⟩
      rintro v text - ⟨i,d,h,-⟩
      have := (List.getElem?_eq_some_iff.1 h).1
      omega
    · obtain ⟨p,off,one,two,room,bytes⟩ := defs_
      obtain ⟨mine,run,found,none_,only_⟩ := LoadedVersions.own_loaded own marked own_placed plain named parents layout room bytes
      exact ⟨mine,.inr ⟨_,_,one,two,run⟩,⟨found,none_⟩,only_⟩
  refine ⟨versions,optional,mine,?_,loaded,owned,?_⟩
  · unfold View.names
    rcases run with ⟨one,two,rfl,rfl⟩ | ⟨p,n,one,two,run⟩ <;> rcases run' with ⟨three,four,rfl⟩ | ⟨p',n',three,four,run'⟩
    · simp only [one,two,three,four]; rfl
    · simp only [one,two,three,four,at_,mapped]; exact goes_on run' _
    · simp only [one,two,three,four,at_,mapped]; exact goes_on run _
    · simp only [one,two,three,four,at_,mapped]; exact (goes_on run _).trans (goes_on run' _)
  · rintro w r t rfl rfl rfl needs owns
    exact ⟨needed_right is r needs loaded libraries solid,defined_right own keys r owns named owned only_⟩

section
variable {script : Option (bald_version_script.VersionScript (σ := σ))} {base : Slice Std.U8} {explicit : DefinedVersions.Versions} {undeclared : Bool}

omit [Calls σ] in
/-- The number of a node is that of the file, or belongs to a version. -/
theorem node_belongs {table : List Std.U8} {out : versions.Definitions} (is : Defined script base explicit undeclared table out) :
    ∀ (i : Nat) v, out.node_versions.val[i]? = some v → v = 1#u16 ∨ ∃ text, Named script explicit undeclared text ∧ Belongs out.records.val table v text := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro v at_
    cases script_ : script with
    | none => rw [is.bare script_] at at_; cases at_
    | some s =>
      obtain ⟨long,each⟩ := is.nodes s script_
      have lt := (List.getElem?_eq_some_iff.1 at_).1
      have at_n := List.getElem?_eq_getElem (show i < s.nodes.val.length by omega)
      have stands := each i _ v at_n at_
      cases name_ : DefinedVersions.nameOf s.nodes.val[i] with
      | some text =>
        rw [name_] at stands
        exact .inr ⟨text,.inl ⟨s,_,rfl,List.mem_of_getElem? at_n,name_⟩,stands⟩
      | none =>
        rw [name_] at stands
        change v = _ at stands
        cases d_ : s.default_node with
        | none => rw [d_] at stands; exact .inl stands
        | some d =>
          rw [d_] at stands
          simp only [Option.bind_some] at stands
          cases w_ : (out.node_versions.val.take i)[d.val]? with
          | none => rw [w_] at stands; exact .inl stands
          | some w =>
            rw [w_] at stands
            obtain rfl : v = w := stands
            rw [List.getElem?_take] at w_
            split at w_
            · rename_i less
              have := ih d.val less v w_
              rwa [script_] at this
            · cases w_

/-- Each number in the table of the symbols is 0 or 1, or has a record: that of a library's version or of one of the file's own. Only a symbol that the file defines has the latter. A mark for hidden versions
is no part of the number, and a number with a library's version has none: glibc would ignore it and ask for the version. -/
theorem numbers_recorded {table own_table : List Std.U8} {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {s : symbols.Symbols (σ := σ)} {inputs : versions.RequirementInputs}
    {out : versions.Requirements} (is : Versioned table dsos s inputs out) (own : Defined script base explicit undeclared own_table s.definitions)
    {versions : List (Nat × List Nat × List Nat)} {optional : List Nat} {mine : List (Nat × List Nat)} (loaded : Loaded dsos.val s inputs table out versions optional)
    (owned : LoadedVersions.Owned mine s.definitions.records.val own_table) (solid : ∀ a, Asks dsos.val s inputs a → Solid a.2)
    (plain : ∀ text, Named script explicit undeclared text → Solid text) (ties : ∀ p ∈ explicit.entries, 0#u8 ∉ p.2.1.val) {i : Nat} {n : Std.U16} (at_ : out.symbols.val[i]? = some n) :
    n.val % 0x8000 ≤ 1 ∨ n.val < 0x8000 ∧ (versions.lookup (n.val % 0x8000)).isSome ∨
      (mine.lookup (n.val % 0x8000)).isSome ∧ ∃ j g, i = j+1 ∧ inputs.dynsyms.val[j]? = some g ∧ ProvidedVersions.Defines s g := by
  have some_ : ¬SymbolVersions.Bare inputs out := fun bare => by rw [is.bare bare] at at_; cases at_
  have library : ∀ d v, Solid v → Finds table dsos.val out.needed.val n d v → n.val < 0x8000 ∧ (versions.lookup (n.val % 0x8000)).isSome := by
    rintro d v solid_ finds
    have found := loaded.found n d v
    obtain ⟨need,hn,q,hq,same,tells,l,at_l,name_⟩ := finds
    have small := (is.single need hn q hq).2.1
    refine ⟨by rw [← same]; exact small,?_⟩
    rw [show n.val % 0x8000 = n.val by rw [← same]; omega,found l solid_ ⟨need,hn,q,hq,same,tells,l,at_l,name_⟩ at_l]; rfl
  have belongs : ∀ v text, Solid text → Belongs s.definitions.records.val own_table v text →
      ∀ default : Bool, n = (if default then v else v ||| 32768#u16) → (mine.lookup (n.val % 0x8000)).isSome := by
    intro v text named here default n_
    have found := owned.1 v text named here
    obtain ⟨k,d,at_d,-,num,-⟩ := here
    have := (List.getElem?_eq_some_iff.1 at_d).1
    have := own.few
    have low : n.val % 0x8000 = v.val := by
      rw [n_]
      cases default with
      | true => simp only [ite_true]; omega
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [LoadedVersions.hidden_val v (by omega)]; omega
    rw [low,found]; rfl
  obtain ⟨first,long⟩ := is.rows some_
  cases i with
  | zero =>
    obtain rfl := Option.some.inj (at_.symm.trans first)
    exact .inl (by decide)
  | succ i =>
    have lt := (List.getElem?_eq_some_iff.1 at_).1
    by_cases inside : i < inputs.dynsyms.val.length
    · have at_g := List.getElem?_eq_getElem inside
      generalize inputs.dynsyms.val[i] = g at at_g
      by_cases given : ∃ d v, Provided s g d v
      · obtain ⟨d,v,here⟩ := given
        obtain ⟨m,at_m,-,finds,-⟩ := is.provided i g d v at_g here
        obtain rfl := Option.some.inj (at_.symm.trans at_m)
        exact .inr (.inl (library d v (solid (d,v) (.inl ⟨g,List.mem_of_getElem? at_g,here⟩)) finds))
      · have n_ := Option.some.inj (at_.symm.trans (is.own i g at_g (fun d v h => given ⟨d,v,h⟩) some_))
        split at n_
        · rw [n_]; exact .inl (by decide)
        unfold ProvidedVersions.ownNumber at n_
        split at n_
        swap
        · rw [n_]; exact .inl (by decide)
        rename_i home
        have home := ProvidedVersions.defines home
        unfold ProvidedVersions.mapped at n_
        cases look_ : MapLooks.look s.definitions.explicit_versions g with
        | some v =>
          rw [look_] at n_
          obtain rfl : n = v := n_
          obtain ⟨text,default,mem,bound_⟩ := own.explicit_ g n look_
          unfold DefinedVersions.Bound at bound_
          split at bound_
          · rw [bound_.2]; exact .inl (by decide)
          · obtain ⟨m,here,n_⟩ := bound_
            have solid_ : Solid (alloc.vec.Vec.deref text) := by
              have := ties _ mem
              unfold Solid alloc.vec.Vec.deref
              rwa [Slice.from_val]
            exact .inr (.inr ⟨belongs m _ solid_ here default n_,i,g,rfl,at_g,home⟩)
        | none =>
          rw [look_] at n_
          simp only [Option.getD_none] at n_
          cases node_ : ((s.nodes.nodes.val[g.val]?).filter (· ≠ core.num.U32.MAX)).bind fun n => s.definitions.node_versions.val[n.val]? with
          | none => rw [node_] at n_; rw [n_]; exact .inl (by decide)
          | some v =>
            rw [node_] at n_
            obtain rfl : n = v := n_
            obtain ⟨k,-,at_k⟩ := Option.bind_eq_some_iff.1 node_
            rcases node_belongs own _ _ at_k with one | ⟨text,named,here⟩
            · rw [one]; exact .inl (by decide)
            · exact .inr (.inr ⟨belongs n text (plain _ named) here true rfl,i,g,rfl,at_g,home⟩)
    · obtain ⟨k,rfl⟩ : ∃ k, i = inputs.dynsyms.val.length + k := ⟨i - inputs.dynsyms.val.length,by omega⟩
      have at_o := List.getElem?_eq_getElem (show k < inputs.aliases.versions.val.length by omega)
      generalize inputs.aliases.versions.val[k] = o at at_o
      obtain ⟨m,at_m,right⟩ := is.copied k o at_o (.inl some_)
      rw [show 1 + inputs.dynsyms.val.length + k = inputs.dynsyms.val.length + k + 1 by omega] at at_m
      obtain rfl := Option.some.inj (at_.symm.trans at_m)
      cases asked_ : heeded dsos.val inputs.lld o with
      | none => rw [asked_] at right; rw [show n = 1#u16 from right]; exact .inl (by decide)
      | some a =>
        rw [asked_] at right
        exact .inr (.inl (library a.1 a.2 (solid a (.inr ⟨o,List.mem_of_getElem? at_o,asked_⟩)) right.2.1))
end

#print axioms numbers_recorded
#print axioms needed_right
#print axioms defined_right
#print axioms read_right
end WantedVersions
