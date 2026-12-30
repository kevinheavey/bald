import RecordedVersions
import WantedVersionsWitness

/-! The symbols of the file in `WantedVersionsWitness`, so that the assumptions of `RecordedVersions.recorded` can hold together: strings, `.gnu.version_r`, `.dynsym` and
`.gnu.version`. The first symbol is `x` with the version `V1` of the library `c`, and the file defines the second one. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open PartialLoop (Gives)
open SymbolVersions (required)
open SymbolVersionsWitness
open WantedVersionsWitness (wanted asks needs unmarked v_solid c_solid needs_small file_of)
open LoadedVersions (letters)
open SystemLink (View)
open SystemLink.Stages (LoadedTables)
open SystemLink.SymbolRows (Row)
open SystemLink.VersionBytes (Has)
open Relr Relr.Mapping
open Relr.Dynamic (Writer.needs)
namespace RecordedVersionsWitness

def rows : List Row := [⟨0,0,0,0,0,0⟩,⟨0,16,0,0,0,0⟩,⟨0,16,0,1,8,8⟩]

theorem octets_small : ∀ l : List Nat, ∀ c ∈ Relr.Dynamic.Writer.symbols l, c < 256 := by
  intro l c mem
  induction l with
  | nil => cases mem
  | cons a l ih => exact (List.mem_append.1 mem).elim (validOctets _ _ c) ih

theorem rows_small : ∀ c ∈ rows.flatMap Row.bytes, c < 256 := by decide

theorem symbols_length (l : List Nat) : (Relr.Dynamic.Writer.symbols l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (octets 2 a ++ Relr.Dynamic.Writer.symbols l).length = _
    rw [List.length_append,SystemLink.VersionBytes.octets_length,ih,List.length_cons]; omega

/-- The theorem holds for this file. -/
theorem numbers_stand (par : bald_par.Par) : Gives (versions.build_requirements par table libraries resolution ⟨[]⟩ inputs) fun r => ∀ out, r.1 = .Ok out →
    (∀ v ∈ out.needed.val, v.auxes.val.length < 2^16) → r.2.val.length + (Writer.needs (out.needed.val.map LoadedVersions.need)).length + 78 < 2^32 →
    ∃ t : LoadedTables, t.view.versions ≠ [] ∧ (t.tag 0x6ffffff0).isSome ∧ ("records of versions",true) ∈ wanted.parts ⟨[],[],[1],3⟩ t := by
  refine Gives.imp (required par table libraries resolution ⟨[]⟩ inputs (by simp [inputs,anyInputs])) fun r good out eq few small => ?_
  obtain ⟨grown,is⟩ := good out eq
  obtain ⟨n,-,-,finds,-⟩ := is.provided 0 _ _ _ rfl given
  have finds_ := finds
  obtain ⟨need,mem_need,_,_,_,_,l,at_l,named_⟩ := finds
  obtain rfl : library = l := by simpa [libraries] using at_l
  have some_ : out.needed.val ≠ [] := List.ne_nil_of_mem mem_need
  have more : (Writer.needs (out.needed.val.map LoadedVersions.need)).length ≠ 0 := by
    cases h : out.needed.val with
    | nil => exact absurd h some_
    | cons a l => simp [Writer.needs,SystemLink.VersionBytes.octets_length]
  have strings_some : r.2.val.length ≠ 0 := by
    obtain ⟨more,eq⟩ := grown
    rw [← eq]; simp [table]
  have three : out.symbols.val.length = 3 := by
    rw [(is.rows fun bare => some_ bare.1).2]; simp [inputs,anyInputs]
  have sized := SystemLink.VersionBytes.needs_length (out.needed.val.map LoadedVersions.need)
  have counted : (out.needed.val.map LoadedVersions.need).length = out.needed.val.length := List.length_map ..
  generalize data_ : Writer.needs (out.needed.val.map LoadedVersions.need) = data at small more sized
  have nums := symbols_length (out.symbols.val.map (·.val))
  rw [List.length_map,three] at nums
  have rows_ : (rows.flatMap Row.bytes).length = 72 := SystemLink.SymbolRows.rows_length rows
  obtain ⟨b,size,one,rest⟩ := file_of (r.2.val.map UScalar.val) (data ++ rows.flatMap Row.bytes ++ Relr.Dynamic.Writer.symbols (out.symbols.val.map (·.val))) (by
    intro c h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x,-,rfl⟩ := List.mem_map.1 h; scalar_tac
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact needs_small _ c (data_ ▸ h)
        · exact rows_small c h
      · exact octets_small _ c h)
  have two : Has b r.2.val.length data := by
    have := Has.part (x := []) (y := data) (z := rows.flatMap Row.bytes ++ Relr.Dynamic.Writer.symbols (out.symbols.val.map (·.val)))
      (by simpa only [List.nil_append,List.append_assoc] using rest)
    simpa using this
  have three_ := rest.part
  have four : Has b (r.2.val.length + (data ++ rows.flatMap Row.bytes).length) (Relr.Dynamic.Writer.symbols (out.symbols.val.map (·.val))) := by
    have := Has.part (z := []) (by simpa only [List.append_nil] using rest)
    simpa using this
  rw [List.length_map] at size three_
  simp only [List.length_append,nums,rows_] at size four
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
  have solid : ∀ a, SymbolVersions.Asks libraries.val (SymbolVersions.symbolsOf libraries resolution ⟨[]⟩ inputs) inputs a → LoadedVersions.Solid a.2 := by
    intro a h; rw [(asks a).1 h]; exact v_solid
  let tags : List (Nat × Nat) := [(5,0),(1,need.soname_off.val),(0x6ffffffe,r.2.val.length),(0x6fffffff,out.needed.val.length),(6,r.2.val.length+data.length),
    (0x6ffffff0,r.2.val.length+(data.length+72))]
  have at_needs : WantedVersions.At b ss tags 0x6ffffffe 0x6fffffff out.needed.val.length data := by
    unfold WantedVersions.At
    rw [ite_eq_right (by simpa using some_)]
    exact ⟨_,_,rfl,rfl,map_ _ _ (by omega) (by omega),two⟩
  obtain ⟨versions,optional,mine,-,loaded,owned,both⟩ := WantedVersions.read_right (first := 0) (strings := 0) (tags := tags) is
    (fun l h => (by simpa [libraries] using h : l = library) ▸ c_solid) solid few none_ List.prefix_rfl (by simp) v_solid
    (fun text h => absurd h (nobody text)) (by simp) (.refl _) layout rfl (map_ 0 1 (by decide) (by omega)) one (by rw [data_]; exact at_needs)
    (by simp [WantedVersions.At,tags])
  let t : LoadedTables := ⟨b,⟨.x86,3,0,ss,[],[],tags,none,[],{},versions,optional,mine⟩⟩
  have string_ (p : Nat) : t.view.string t.bytes p = some (View.text b (0+p)) := by
    change ((mapRange ss b.size 0 1).bind fun base => some (View.text b (base+p))) = _
    rw [map_ 0 1 (by decide) (by omega)]; rfl
  have c_ : View.text b (0+need.soname_off.val) = [99] := by
    rw [LoadedVersions.said one named_ c_solid]; simp [letters,library,bytes]
  have needed := (both wanted ⟨[],[],[1],3⟩ t rfl rfl rfl needs fun x => ⟨fun h => (by cases h),fun ⟨text,h,_⟩ => absurd h (nobody text)⟩).1
  refine ⟨t,fun none_ => ?_,rfl,?_⟩
  · have := loaded.found n _ _ library v_solid finds_ (by simp [libraries])
    rw [show versions = [] from none_] at this; cases this
  refine RecordedVersions.recorded (records := []) is none_ loaded owned solid (fun text h => absurd h (nobody text)) (by simp) (rows := rows) (names := t.view.string t.bytes)
    ⟨rfl,layout,⟨_,_,rfl,map_ _ _ (by decide) (by simp [rows]; omega),three_⟩,fun _ _ => rfl,.inr ⟨by simp [three,rows],_,_,rfl,map_ _ _ (by omega) (by omega),four⟩⟩ rfl
    (by simp [rows,Row.Small]) (fun r _ => by rw [string_]; rfl) ?_ (by simp [rows]) (by rw [data_,counted]; exact at_needs) (by simp [SystemLink.VersionBytes.Table,t,tags])
    few (by simp) (by omega) (by decide) (by simp [wanted,SystemLink.Stages.Wanted.limits]) needed ?_ ?_
  · intro j g row at_g defines at_row
    match j with
    | 0 =>
      obtain rfl : 0#u32 = g := by simpa [inputs,anyInputs] using at_g
      exact absurd defines.1 (by rw [show ProvidedVersions.chosen _ _ = some 1#u32 from rfl]; simp)
    | 1 =>
      obtain rfl : (⟨0,16,0,1,8,8⟩ : Row) = row := by simpa [rows] using at_row
      decide
    | j+2 => simp [rows] at at_row
  · refine List.mem_of_getElem? (i := 9) (congrArg (fun b => some ("needed libraries",b)) ?_)
    rw [show t.strings 1 = [t.view.string t.bytes need.soname_off.val] from rfl,string_,c_]; rfl
  · exact List.mem_of_getElem? (i := 16) (congrArg (fun b => some ("places of other tables",b)) rfl)

#print axioms numbers_stand
end RecordedVersionsWitness
