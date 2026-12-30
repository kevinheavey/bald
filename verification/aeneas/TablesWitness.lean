import WantedVersionsWitness
import SymbolNumbers

/-! Examples for the theorems about strings, numbers and the file's own versions. Any version tables of a link stand in some file, so a reader finds what `LoadedVersions` says. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId)
open PartialLoop (Gives)
open LoadedVersions (letters Solid Owned)
open LoaderNames (closed)
open SymbolVersions (Asks Versioned required symbolsOf)
open DefinedVersions (Defined Named)
open SystemLink.VersionBytes (Has)
open Relr Relr.Mapping
open Relr.Dynamic (Writer.needs Writer.defs)
open SymbolVersionsWitness (World version library libraries table imported exported resolution given)
open WantedVersionsWitness (file_of needs_small v_solid c_solid)
namespace TablesWitness

/-- A file that is one segment with the two parts. -/
theorem placed (x y : List Nat) (small : ∀ c ∈ x ++ y, c < 256) (short : x.length + y.length < 2^32) (some_ : y.length ≠ 0) :
    ∃ (b : ByteArray) (ss : List Mapping.Segment), layoutOk ss b.size = true ∧ Has b 0 x ∧ Has b x.length y ∧ mapRange ss b.size x.length y.length = some x.length := by
  obtain ⟨b,size,one,two⟩ := file_of x y small
  refine ⟨b,[⟨1,0,0,b.size,b.size⟩],by simp [layoutOk,well,limit]; omega,one,two,?_⟩
  have hit_ : hit x.length ⟨1,0,0,b.size,b.size⟩ = true := by simp [hit,limit]; omega
  simp [mapRange,hit_,well,translate,limit]; omega

section
variable {σ : Type} [Foreign σ] [Calls σ]

theorem bytes_small {l : List Std.U8} {y : List Nat} (small : ∀ c ∈ y, c < 256) : ∀ c ∈ l.map UScalar.val ++ y, c < 256 := by
  intro c h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x,-,rfl⟩ := List.mem_map.1 h; scalar_tac
  · exact small c h

/-- Some file has the versions that a link needs. -/
theorem needed_read {table : List Std.U8} {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {s : symbols.Symbols (σ := σ)} {inputs : versions.RequirementInputs}
    {out : versions.Requirements} (is : Versioned table dsos s inputs out) (libraries : ∀ library ∈ dsos.val, Solid library.soname.slice)
    (solid : ∀ a, Asks dsos.val s inputs a → Solid a.2) (count : ∀ v ∈ out.needed.val, v.auxes.val.length < 2^16) (some_ : out.needed.val ≠ [])
    (short : table.length + (Writer.needs (out.needed.val.map LoadedVersions.need)).length < 2^32) :
    ∃ versions optional, WantedVersions.Loaded dsos.val s inputs table out versions optional := by
  obtain ⟨b,ss,layout,one,two,map_⟩ := placed (table.map UScalar.val) (Writer.needs (out.needed.val.map LoadedVersions.need)) (bytes_small (needs_small _))
    (by rwa [List.length_map]) (by
      cases h : out.needed.val with
      | nil => exact absurd h some_
      | cons a l => simp [Writer.needs,SystemLink.VersionBytes.octets_length])
  obtain ⟨versions,optional,-,found,-,only_,weak⟩ := LoadedVersions.needs_loaded is one libraries solid count layout map_ two
  exact ⟨versions,optional,found,only_,weak⟩

theorem names_small : ∀ l, ∀ c ∈ Relr.Dynamic.Writer.names l, c < 256
  | [], c, h => by cases h
  | a :: l, c, h => by
    simp only [Relr.Dynamic.Writer.names,List.mem_append] at h
    have := fun w n => validOctets w n c
    have := names_small l c
    tauto

theorem defs_small : ∀ l, ∀ c ∈ Writer.defs l, c < 256
  | [], c, h => by cases h
  | a :: l, c, h => by
    simp only [Writer.defs,List.mem_append] at h
    have := fun w n => validOctets w n c
    have := names_small (a.name :: a.parents) c
    have := defs_small l c
    tauto

omit [Calls σ] in
/-- Some file has the versions that a link defines. -/
theorem defined_read {table : List Std.U8} {script : Option (bald_version_script.VersionScript (σ := σ))} {base : Slice Std.U8} {explicit : DefinedVersions.Versions}
    {undeclared : Bool} {out : versions.Definitions} (is : Defined script base explicit undeclared table out) (plain : Solid base)
    (solid : ∀ text, Named script explicit undeclared text → Solid text) (some_ : out.records.val ≠ [])
    (count : ∀ v ∈ out.records.val, v.parent_name_offsets.val.length + 1 < 2^16)
    (short : table.length + (Writer.defs (out.records.val.map LoadedVersions.definition)).length < 2^32) : ∃ own, Owned own out.records.val table := by
  obtain ⟨b,ss,layout,one,two,map_⟩ := placed (table.map UScalar.val) (Writer.defs (out.records.val.map LoadedVersions.definition)) (bytes_small (defs_small _))
    (by rwa [List.length_map]) (by
      cases h : out.records.val with
      | nil => exact absurd h some_
      | cons a l => simp [Writer.defs,SystemLink.VersionBytes.octets_length])
  obtain ⟨own,-,found,none_,-⟩ := LoadedVersions.own_loaded is (.refl _) one plain solid count layout map_ two
  exact ⟨own,found,none_⟩

end

/-- The link of `SymbolVersionsWitness` with another name for a copied variable, which has the same version. -/
def inputs : versions.RequirementInputs :=
  { SymbolVersionsWitness.inputs with aliases := { SymbolVersionsWitness.inputs.aliases with versions := .from [some (0#u32,version)] (by simp; scalar_tac) } }

/-- The reader finds `V1` of `c` under the numbers of the first symbol and of the other name, and nothing under that of the second symbol. -/
theorem numbers_read (par : bald_par.Par) : Gives (versions.build_requirements par table libraries resolution ⟨[]⟩ inputs) fun r => ∀ out, r.1 = .Ok out →
    (∀ v ∈ out.needed.val, v.auxes.val.length < 2^16) → r.2.val.length + (Writer.needs (out.needed.val.map LoadedVersions.need)).length < 2^32 →
    ∃ read : List (Nat × List Nat × List Nat), ∃ a b c, out.symbols.val[1]? = some a ∧ out.symbols.val[2]? = some b ∧ out.symbols.val[3]? = some c ∧
      read.lookup a.val = some ([99],[86,49]) ∧ read.lookup b.val = none ∧ read.lookup c.val = some ([99],[86,49]) := by
  refine Gives.imp (required par table libraries resolution ⟨[]⟩ inputs (by simp [inputs,SymbolVersionsWitness.inputs,SymbolVersionsWitness.anyInputs]))
    fun r good out eq few small => ?_
  obtain ⟨-,is⟩ := good out eq
  have here : ProvidedVersions.Provided (symbolsOf libraries resolution ⟨[]⟩ inputs) 0#u32 0#u32 version := given
  obtain ⟨n,-,-,finds,-⟩ := is.provided 0 _ _ _ rfl here
  have some_ : out.needed.val ≠ [] := by obtain ⟨need,h,-⟩ := finds; exact List.ne_nil_of_mem h
  have solid : ∀ a, Asks libraries.val (symbolsOf libraries resolution ⟨[]⟩ inputs) inputs a → Solid a.2 := by
    rintro a (⟨g,mem,there⟩ | ⟨o,mem,heed⟩)
    · rw [(WantedVersionsWitness.asks a).1 (.inl ⟨g,mem,there⟩)]; exact v_solid
    · obtain rfl : o = some (0#u32,version) := by simpa [inputs] using mem
      obtain rfl : (0#u32,version) = a := Option.some.inj heed
      exact v_solid
  obtain ⟨read,optional,loaded⟩ := needed_read is (fun l h => (by simpa [libraries] using h : l = library) ▸ c_solid) solid few some_ small
  have text_ : (letters library.soname.slice,letters version) = ([99],[86,49]) := by
    simp [letters,library,version,SymbolVersionsWitness.bytes]
  have own : Defined (σ := World) none version ⟨[]⟩ false r.2.val ⟨.from [] (by simp),.from [] (by simp),.from [] (by simp),⟨[]⟩⟩ :=
    ⟨by simp,by simp,by simp,by simp,by simp,fun _ => rfl,by simp [MapLooks.look],by simp⟩
  obtain ⟨a,at_a,-,read_a⟩ := SymbolNumbers.provided is loaded (i := 0) rfl here v_solid (library := library) (by simp [libraries])
  obtain ⟨b,at_b,-,read_b⟩ := SymbolNumbers.own_ is loaded own rfl (fun bare => some_ bare.1) (i := 1) rfl fun d v ⟨⟨source,h,_⟩,_⟩ => by cases h
  obtain ⟨c,at_c,-,read_c⟩ := SymbolNumbers.copied is loaded (i := 0) (o := some (0#u32,version)) (by simp [inputs]) rfl v_solid (library := library) (by simp [libraries])
  exact ⟨read,a,b,c,at_a,at_b,by simpa [inputs,SymbolVersionsWitness.inputs] using at_c,by rw [read_a,text_],read_b,by rw [read_c,text_]⟩

/-! A version script with the node `V1`, and `x@V1` for the symbol 0. -/
def anyScript : bald_version_script.VersionScript (σ := World) := by blank
def anyNode : bald_version_script.VersionNode (σ := World) := by blank
def node : bald_version_script.VersionNode (σ := World) := { anyNode with «name» := some (⟨version⟩ : alloc.vec.Vec Std.U8) }
def script : bald_version_script.VersionScript (σ := World) := { anyScript with nodes := (.from [node] (by simp; scalar_tac) : alloc.vec.Vec _) }
def explicit : DefinedVersions.Versions := ⟨[(0#u32,(⟨version⟩,false))]⟩

theorem name_ : DefinedVersions.nameOf node = some version := rfl

theorem names_solid : ∀ text, Named (some script) explicit true text → Solid text := by
  rintro text (⟨s,n,s_,mem,h⟩ | ⟨-,p,mem,-,rfl⟩)
  · obtain rfl := Option.some.inj s_
    obtain rfl : n = node := by simpa [script] using mem
    rw [name_] at h
    exact Option.some.inj h ▸ v_solid
  · obtain rfl : p = (0#u32,(⟨version⟩,false)) := by simpa [explicit] using mem
    exact v_solid

/-- The reader finds `V1` under the number of the node, and hidden under that of `x@V1`. -/
theorem definitions_read : Gives (versions.build_definitions (σ := World) table (some script) version (.from [] (by simp)) explicit true) fun r => ∀ out, r.1 = .Ok out →
    (∀ v ∈ out.records.val, v.parent_name_offsets.val.length + 1 < 2^16) → r.2.val.length + (Writer.defs (out.records.val.map LoadedVersions.definition)).length < 2^32 →
    ∃ own v w, out.node_versions.val[0]? = some v ∧ MapLooks.look out.explicit_versions 0#u32 = some w ∧
      LoadedVersions.tag own v.val = some ([86,49],false) ∧ LoadedVersions.tag own w.val = some ([86,49],true) := by
  refine Gives.imp (DefinedVersions.definitions_right table (some script) version version rfl (.from [] (by simp)) explicit true) fun r good out eq few small => ?_
  obtain ⟨-,-,is⟩ := good out eq
  have at_n : script.nodes.val[0]? = some node := by simp [script]
  obtain ⟨v,at_v⟩ : ∃ v, out.node_versions.val[0]? = some v := by
    have := (is.nodes script rfl).1
    exact ⟨_,List.getElem?_eq_getElem (by rw [this]; simp [script])⟩
  obtain ⟨w,at_w⟩ := Option.isSome_iff_exists.1 (is.all rfl 0#u32 ⟨version⟩ false (by simp [explicit]) (by change version.val ≠ []; simp [version,SymbolVersionsWitness.bytes]))
  have some_ : out.records.val ≠ [] := by
    have stands := (is.nodes script rfl).2 0 node v at_n at_v
    rw [name_] at stands
    obtain ⟨k,d,at_d,-⟩ := stands
    intro none_; rw [none_] at at_d; cases at_d
  obtain ⟨own,owned⟩ := defined_read is v_solid names_solid some_ few small
  have text_ : letters version = [86,49] := by simp [letters,version,SymbolVersionsWitness.bytes]
  obtain ⟨text,default,mem,tag_⟩ := LoadedVersions.explicit_tag is owned (by simp only [explicit,List.mem_singleton]; rintro p rfl; exact v_solid) at_w
  obtain ⟨rfl,rfl⟩ : text = ⟨version⟩ ∧ default = false := by simpa [explicit] using mem
  exact ⟨own,v,w,at_v,at_w,by rw [LoadedVersions.node_tag is owned rfl at_n at_v name_ v_solid,text_],tag_.trans (congrArg (fun t => some (t,true)) text_)⟩

/-! Two texts after the NUL at the start. -/
def texts : Slice String := .from ["ab","c"] (by simp; scalar_tac)
def codes (t : String) : List Std.U8 := t.toByteArray.data.toList.map fun b => ⟨b.toBitVec⟩
def spelled (t : String) : Slice Std.U8 := if h : (codes t).length ≤ Std.Usize.max then .from (codes t) h else .from [] (by simp)

theorem short (t : String) (h : (codes t).length ≤ 4) : alloc.string.String.as_bytes t = ok (spelled t) ∧ (closed (spelled t)).length = (codes t).length + 1 := by
  have fits : (codes t).length ≤ Std.Usize.max := by scalar_tac
  constructor
  · unfold alloc.string.String.as_bytes alloc.string.String.Insts.CoreBorrowBorrowStr.borrow spelled
    simp only [dite_eq_left fits]
    exact dite_eq_left fits
  · unfold spelled closed
    rw [dite_eq_left fits]
    simp

theorem ab : (codes "ab").length = 2 := by decide +kernel
theorem c : (codes "c").length = 1 := by decide +kernel

theorem texts_read : ∃ offsets table', base.append_each table texts = ok (offsets,table') ∧
    List.Forall₂ (fun t at_ => closed (spelled t) <+: table'.val.drop at_.val) texts.val offsets.val := by
  obtain ⟨offsets,table',run,-,each⟩ := LoaderNames.each_readable table texts spelled (by
    intro t mem
    rcases (by simpa [texts] using mem : t = "ab" ∨ t = "c") with rfl | rfl
    · exact (short _ (by rw [ab]; decide)).1
    · exact (short _ (by rw [c]; decide)).1) (by
    have := (short "ab" (by rw [ab]; decide)).2
    have := (short "c" (by rw [c]; decide)).2
    rw [ab] at *; rw [c] at *
    simp only [texts,table,Slice.from_val,alloc.vec.Vec.from_val,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_cons,List.length_nil]
    scalar_tac)
  exact ⟨offsets,table',run,each⟩

def lengths : core.iter.traits.collect.IntoIterator (List Std.Usize) Std.Usize (List Std.Usize) where
  iteratorInst := { next := fun xs => ok (xs.head?,xs.tail) }
  into_iter := fun xs => ok xs

theorem sized : ∃ r, base.grown lengths 3#usize [2#usize,1#usize] = ok r ∧ (r.map (·.val)).isSome := by
  obtain ⟨r,run,is⟩ := LoaderNames.grown_exact lengths [2#usize,1#usize] _ rfl [2#usize,1#usize] (.cons rfl (.cons rfl (.nil (t := []) rfl))) 3#usize
  refine ⟨r,run,?_⟩
  rw [is,ite_eq_left (by simp [LoaderNames.size]; scalar_tac)]; rfl

#print axioms numbers_read
#print axioms definitions_read
#print axioms texts_read
#print axioms sized
end TablesWitness
