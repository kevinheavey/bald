import ShortCoverProofs
import ShortServeProofs
import ShortRowProofs
import ShortEntryProofs
import ShortConditionProofs

/-! The layout that a file has if the detailed description holds: the addresses of the sections, records, constants and names. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {common : Nat × Nat → Option Name}

/-- Both descriptions read the same sections, and the detailed one gives COMMON storage sections of its own, one for each name. -/
structure Parts (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) : Prop where
  small : x.size ≤ c.link.source.files.size
  parted : ∀ f < x.size, SameParts x[f]! c.link.source.files[f]!
  others : ∀ f < c.link.source.files.size, x.size ≤ f → c.link.source.files[f]!.path = "<common>"
  lost : ∀ f < x.size, ∀ n, c.link.source.dropped[f]!.contains n = dropped x f n
  plain : ∀ q : Nat × Nat, q.1 < x.size → common q = none
  own : ∀ i < c.program.atoms.size, common (from_ c i) = none → (from_ c i).1 < x.size ∧ (from_ c i).2 < x[(from_ c i).1]!.sections.size ∧
    Contents x[(from_ c i).1]! (from_ c i).2 (c.data i) ∧ Titled x[(from_ c i).1]! (from_ c i).2 c.program.atoms[i]!.data ∧
    (x.at_ (from_ c i)).loaded = true ∧ dropped x (from_ c i).1 (from_ c i).2 = false
  storage : ∀ i < c.program.atoms.size, ∀ n, common (from_ c i) = some n → c.program.atoms[i]!.data.name = ".bss" ∧ Storage (c.data i) (commonSize x n)
  bare : ∀ i < c.program.atoms.size, ∀ n, common (from_ c i) = some n → (c.data i).relocs = #[]
  distinct : ∀ p q n, common p = some n → common q = some n → p = q
  unmerged : ∀ q n, common q = some n → Case.mergeable (origin_ c q) = false

/-- Both read the same objects, also their symbols. -/
structure Sources (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) : Prop extends Parts x c common where
  objects : ∀ f < x.size, SameObject x[f]! c.link.source.files[f]!

instance {x : Inputs} {c : Case} {common : Nat × Nat → Option Name} : Coe (Sources x c common) (Parts x c common) := ⟨Sources.toParts⟩

/-- One section, as both read it. -/
theorem Parts.at_ (src : Parts x c common) {q : Nat × Nat} (h1 : q.1 < x.size) (h2 : q.2 < x[q.1]!.sections.size) :
    SameSection x[q.1]!.bytes q.2 (x.at_ q) (origin_ c q) :=
  (src.parted q.1 h1).sections.2 q.2 _ (by show _ = some x[q.1]!.sections[q.2]!; rw [getElem!_pos x[q.1]!.sections q.2 h2]; exact Array.getElem?_eq_getElem h2)

theorem Parts.merges (src : Parts x c common) {q : Nat × Nat} (h1 : q.1 < x.size) (h2 : q.2 < x[q.1]!.sections.size) (h3 : (x.at_ q).loaded = true) :
    (x.at_ q).merges = Case.mergeable (origin_ c q) := by
  unfold Section.merges Case.mergeable
  rw [(src.at_ h1 h2).flags h3]

theorem ascii_letters (n : String) : SystemLink.letters n = ascii n := rfl

/-- Constants for linkers to merge are read alike. -/
theorem Parts.constants (src : Parts x c common) (flat : c.flat = true) {q : Nat × Nat} (h1 : q.1 < x.size) (h2 : q.2 < x[q.1]!.sections.size)
    (h3 : (x.at_ q).loaded = true) (merges : (x.at_ q).merges = true) : Parted x[q.1]! q.2 (origin_ c q) := by
  have same := src.at_ h1 h2
  have there : x[q.1]!.sections[q.2]? = some (x.at_ q) := by show _ = some x[q.1]!.sections[q.2]!; rw [getElem!_pos x[q.1]!.sections q.2 h2]; exact Array.getElem?_eq_getElem h2
  have inside : q.1 < c.link.source.files.size := Nat.lt_of_lt_of_le h1 src.small
  have count := (src.parted q.1 h1).sections.1
  have mine := (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp flat c.link.source.files[q.1]! (by rw [getElem!_pos _ q.1 inside]; exact Array.getElem_mem inside))
    (origin_ c q) (by show c.link.source.files[q.1]!.sections[q.2]! ∈ _; rw [getElem!_pos c.link.source.files[q.1]!.sections q.2 (by omega)]; exact Array.getElem_mem (by omega)))).2
  rw [same.loaded,h3,show Case.mergeable (origin_ c q) = true by rw [← src.merges h1 h2 h3]; exact merges] at mine
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Bool.not_eq_true'] at mine
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bits,real⟩,stored⟩,stride⟩,relocs⟩,size⟩,named⟩,n1⟩,n2⟩,n3⟩,n4⟩ := mine
  have name : (x.at_ q).name = ascii (origin_ c q).name := same.name.symm
  have back : (x.at_ q).backwards = false := by
    rw [Bool.eq_false_iff]
    intro yes
    unfold Section.backwards at yes
    rw [name] at yes
    simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at yes
    rw [show ".ctors"++"." = ".ctors." by decide,show ".dtors"++"." = ".dtors." by decide] at yes
    rcases yes with (e | e) | (e | e)
    · exact n1 (ascii_inj e)
    · rw [prefix_ascii (p := ".ctors.") e] at n3; cases n3
    · exact n2 (ascii_inj e)
    · rw [prefix_ascii (p := ".dtors.") e] at n4; cases n4
  have clear : ∀ m, m &&& 0x405 = m → (x.at_ q).flags &&& m = 0 := by
    intro m e
    rw [← same.flags h3,← e,Nat.and_comm m,← Nat.and_assoc,bits,Nat.zero_and]
  have kind : (x.at_ q).kind ≠ 0 := by rw [← same.kind]; exact real
  refine ⟨contents_same (src.parted q.1 h1) there h3 kind back,merges,stride,?_,?_,?_,?_,?_,back⟩
  · have := (src.parted q.1 h1).relocs q.2 _ there h3
    rw [this,show c.link.source.files[q.1]!.sections[q.2]!.relocs = #[] from Array.isEmpty_iff.mp relocs]
    rfl
  · show (x.at_ q).frames = false
    unfold Section.frames
    rw [name,Bool.eq_false_iff]
    intro yes
    unfold SystemLink.Frames.named at named
    rw [ascii_inj (a := (origin_ c q).name) (b := ".eh_frame") (beq_iff_eq.mp yes)] at named
    cases named
  · show ((x.at_ q).kind == 8) = false
    rw [← same.kind]
    simpa using stored
  · show ((x.at_ q).flags &&& 1 != 0) = false
    rw [clear 1 (by decide)]; rfl
  · show ((x.at_ q).flags &&& 4 != 0) = false
    rw [clear 4 (by decide)]; rfl

/-! ## The layout -/

/-- The number of a section in the detailed description. -/
def numbered (c : Case) (q : Nat × Nat) : Option Nat := (List.range c.program.atoms.size).find? fun i => from_ c i == q

/-- The place of byte `j` of a section with constants, and whether it is left out. -/
def constantAt (c : Case) (q : Nat × Nat) (j : Nat) : Nat :=
  let start := Case.entryStart (origin_ c q) j
  (entryAt c q start).getD 0+(j-start)

def constantOut (c : Case) (q : Nat × Nat) (j : Nat) : Bool :=
  let d := origin_ c q
  let start := Case.entryStart d j
  !(entryAt c q start).any (c.keeps d start)

/-- The unwind record with byte `j` of section `i`. -/
def recordWith (c : Case) (i j : Nat) : Option SystemLink.Frames.Record :=
  (recordsOf c i).bind fun rs => rs.toList.find? fun r => decide (r.start ≤ j) && decide (j < r.start+r.size)

noncomputable def recordAt (c : Case) (i j : Nat) : Nat :=
  match recordWith c i j with
  | some r => (placeOf c i r.start).getD 0+(j-r.start)
  | none => j

noncomputable def recordOut (c : Case) (i j : Nat) : Bool :=
  match recordWith c i j with
  | some r => !((placeOf c i r.start).any fun a => (c.number a 4).any fun n => decide (j-r.start < 4+n))
  | none => true

/-- All sections of the inputs. -/
def allSections (x : Inputs) : List (Nat × Nat) := (List.range x.size).flatMap fun o => (List.range x[o]!.sections.size).map fun s => (o,s)

theorem mem_all {q : Nat × Nat} : q ∈ allSections x ↔ q.1 < x.size ∧ q.2 < x[q.1]!.sections.size := by
  obtain ⟨o,s⟩ := q
  simp [allSections]

theorem nodup_all : (allSections x).Nodup := by
  unfold allSections
  refine List.pairwise_flatMap.mpr ⟨fun o _ => ?_,?_⟩
  · exact List.pairwise_map.mpr (List.nodup_range.imp fun ne e => ne (congrArg Prod.snd e))
  · refine List.nodup_range.imp fun ne p mp q mq e => ?_
    simp only [List.mem_map] at mp mq
    obtain ⟨_,_,rfl⟩ := mp
    obtain ⟨_,_,rfl⟩ := mq
    exact ne (congrArg Prod.fst e)

/-- The sections with an address, those with constants and those with unwind records. -/
def keptIn (x : Inputs) (c : Case) : List (Nat × Nat) := (allSections x).filter fun q =>
  (x.at_ q).loaded && !dropped x q.1 q.2 && ((c.places.base[q]?).isSome || (x.at_ q).merges || (x.at_ q).frames)

theorem mem_kept {q : Nat × Nat} : q ∈ keptIn x c ↔ q.1 < x.size ∧ q.2 < x[q.1]!.sections.size ∧ (x.at_ q).loaded = true ∧ dropped x q.1 q.2 = false ∧
    ((c.places.base[q]?).isSome = true ∨ (x.at_ q).merges = true ∨ (x.at_ q).frames = true) := by
  unfold keptIn
  rw [List.mem_filter,mem_all]
  simp [and_assoc,or_assoc]

/-- The string of a name, if it has one. -/
noncomputable def spelled (m : Name) : Option String := open Classical in if h : ∃ n, ascii n = m then some h.choose else none

theorem spelled_ascii (n : String) : spelled (ascii n) = some n := by
  unfold spelled
  have h : ∃ m, ascii m = ascii n := ⟨n,rfl⟩
  rw [dite_eq_left h]
  exact congrArg some (ascii_inj h.choose_spec)

/-- The parts of the table with this name, and where it starts. -/
def partsOf (c : Case) (n : String) : List (Nat × Nat) :=
  (if n = ".init" ∨ n = ".fini" then c.parts (fun d => d.name == n) else c.parts (fun d => SystemLink.outputName d.name == n)).getD []

def startOf (c : Case) (n : String) : Nat :=
  if n = ".init" ∨ n = ".fini" then ((partsOf c n).head?.map (·.2)).getD 0 else
    (c.places.edge[if n = ".preinit_array" then "__preinit_array_start" else if n = ".init_array" then "__init_array_start" else
      if n = ".fini_array" then "__fini_array_start" else "__start_"++n]?).getD 0

/-- Where the offsets in the block of thread-local variables count from in this section. -/
def countOf (c : Case) (q : Nat × Nat) : Option Nat :=
  (numbered c q).bind fun i => ((c.starts ((c.places.base[q]?).getD 0) q.1 (c.data i)).getD []).headD none

/-- The layout without replacements of code and without addresses for indirect functions. -/
noncomputable def plainLayout (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) : Layout where
  kept := keptIn x c
  place := fun o s j =>
    if (x.at_ (o,s)).merges then if j < (origin_ c (o,s)).data.size then constantAt c (o,s) j else constantAt c (o,s) (j-1)+1 else
      match c.places.base[(o,s)]? with
      | some b => b+j
      | none => match numbered c (o,s) with
        | some i => recordAt c i j
        | none => j
  omits := fun o s j =>
    if (x.at_ (o,s)).merges then if j < (origin_ c (o,s)).data.size then constantOut c (o,s) j else constantOut c (o,s) (j-1) else
      match c.places.base[(o,s)]? with
      | some _ => false
      | none => match numbered c (o,s) with
        | some i => recordOut c i j
        | none => false
  commons := c.present.filterMap fun p => common (from_ c p.1)
  common := fun n => ((c.present.find? fun p => common (from_ c p.1) == some n).map (·.2)).getD 0
  names := fun m => (spelled m).bind fun n => (c.places.edge[n]?).filter fun a => !c.nowhere n a
  row := fun m => ((spelled m).map fun n => (partsOf c n).map fun p => from_ c p.1).getD []
  first := fun m => ((spelled m).map (startOf c)).getD 0
  choices := listOf c
  stub := fun _ => none
  gap := fun o s => c.block.2-if (x.at_ (o,s)).code then (countOf c (o,s)).getD c.block.2 else c.block.1
  changed := fun _ _ _ => none

/-- An indirect function at `f` has this second address. -/
def StubOf (c : Case) (f a : Nat) : Prop :=
  (∃ file i g n off, file < c.link.source.files.size ∧ i < c.link.source.files[file]!.symbols.size ∧ c.plan.kind (c.link.key file i) = 10 ∧
    c.place (c.link.key file i) = .inside g n off ∧ c.home (g,n) off = some f ∧ c.places.spot[((g,n),off)]? = some a) ∧
  Called c f a

noncomputable def layoutOf (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) (changed : Nat → Nat → Nat → Option Nat) : Layout :=
  { plainLayout x c common with
    changed := changed
    stub := fun f => open Classical in if h : ∃ a, StubOf c f a then some h.choose else none }

variable {changed : Nat → Nat → Nat → Option Nat}

theorem jumps_same {m : Memory} {a : Nat} {w : Word} : (layoutOf x c common changed).Jumps x m a w ↔ (plainLayout x c common).Jumps x m a w := Iff.rfl

/-! ## Which sections there are -/

theorem atom_once (ok : c.complete = true) {i j : Nat} (li : i < c.program.atoms.size) (lj : j < c.program.atoms.size) (e : from_ c i = from_ c j) : i = j := by
  unfold Case.complete at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨out,all⟩ := one_each ok.1.1
  have a := all (from_ c i,i) (List.mem_map.mpr ⟨i,List.mem_range.mpr li,rfl⟩)
  have b := all (from_ c j,j) (List.mem_map.mpr ⟨j,List.mem_range.mpr lj,rfl⟩)
  dsimp only at a b
  rw [e,b] at a
  exact (Option.some.inj a).symm

theorem numbered_some {q : Nat × Nat} {i : Nat} (at_ : numbered c q = some i) : i < c.program.atoms.size ∧ from_ c i = q :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some at_),by simpa using List.find?_some at_⟩

theorem numbered_of (ok : c.complete = true) {i : Nat} (li : i < c.program.atoms.size) : numbered c (from_ c i) = some i := by
  cases e : numbered c (from_ c i) with
  | none =>
    have := List.find?_eq_none.mp e i (List.mem_range.mpr li)
    simp at this
  | some j =>
    obtain ⟨lj,same⟩ := numbered_some e
    rw [atom_once ok lj li same]

/-- Each address in the detailed description is for a section of the program. -/
theorem base_atom (ok : c.complete = true) (listed : c.listed = true) {q : Nat × Nat} {b : Nat} (at_ : c.places.base[q]? = some b) :
    ∃ i < c.program.atoms.size, from_ c i = q ∧ (i,b) ∈ c.present := by
  let all := c.present.map fun p => from_ c p.1
  have nodup : all.Nodup := by
    refine List.pairwise_map.mpr (present_nodup.imp_of_mem fun {p r} mp mr lt e => ?_)
    have := atom_once ok (mem_present.mp mp).1 (mem_present.mp mr).1 e
    omega
  have inside : ∀ k ∈ all, k ∈ c.places.base.keys := by
    intro k mem
    obtain ⟨⟨i,a⟩,mp,rfl⟩ := List.mem_map.mp mem
    rw [Std.HashMap.mem_keys,Std.HashMap.mem_iff_isSome_getElem?]
    rw [show from_ c i = _ from rfl,(mem_present.mp mp).2]
    rfl
  have size : all.length = c.places.base.keys.length := by
    rw [List.length_map,Std.HashMap.length_keys]
    exact beq_iff_eq.mp listed
  have there : q ∈ all := by
    apply Classical.byContradiction
    intro no
    have := List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨no,nodup⟩) (l₂ := c.places.base.keys) (by
      intro k mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [Std.HashMap.mem_keys,Std.HashMap.mem_iff_isSome_getElem?,at_]; rfl
      · exact inside k mem)
    rw [List.length_cons] at this
    omega
  obtain ⟨⟨i,a⟩,mp,rfl⟩ := List.mem_map.mp there
  have := (mem_present.mp mp).2
  rw [show c.places.base[from_ c i]? = _ from this] at at_
  cases at_
  exact ⟨i,(mem_present.mp mp).1,rfl,mp⟩

theorem sections_atom {q : Nat × Nat} (known : c.program.sections.contains q = true) : ∃ i < c.program.atoms.size, from_ c i = q := by
  unfold Selection.sections at known
  rw [Std.HashSet.ofArray_eq_ofList,Std.HashSet.contains_ofList,List.contains_iff_mem,Array.mem_toList_iff] at known
  obtain ⟨a,mem,rfl⟩ := Array.mem_map.mp known
  obtain ⟨i,lt,rfl⟩ := Array.getElem_of_mem mem
  exact ⟨i,lt,by unfold from_; rw [getElem!_pos _ i lt]⟩

theorem spot_atom (ok : c.complete = true) {q : Nat × Nat} {s a : Nat} (at_ : c.places.spot[(q,s)]? = some a) : ∃ i < c.program.atoms.size, from_ c i = q := by
  unfold Case.complete at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  exact sections_atom (List.all_eq_true.mp ok.1.2 _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr at_))

theorem entry_atom (ok : c.complete = true) (listed : c.listed = true) {q : Nat × Nat} {s a : Nat} (at_ : entryAt c q s = some a) :
    ∃ i < c.program.atoms.size, from_ c i = q := by
  unfold entryAt at at_
  cases e : c.places.spot[(q,s)]? with
  | some b => exact spot_atom ok e
  | none =>
    rw [e,Option.none_or] at at_
    obtain ⟨b,base,_⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨i,li,same,_⟩ := base_atom ok listed base
    exact ⟨i,li,same⟩

/-- Its facts for a section that the detailed description has. -/
theorem Parts.here (src : Parts x c common) {i : Nat} (li : i < c.program.atoms.size) {q : Nat × Nat} (e : from_ c i = q) (none_ : common q = none) :
    q.1 < x.size ∧ q.2 < x[q.1]!.sections.size ∧ (x.at_ q).loaded = true ∧ dropped x q.1 q.2 = false := by
  subst e
  obtain ⟨a,b,_,_,d,f⟩ := src.own i li none_
  exact ⟨a,b,d,f⟩

/-! ## The layout has the addresses of the detailed description -/

theorem place_whole {q : Nat × Nat} (merges : (x.at_ q).merges = false) {b : Nat} (at_ : c.places.base[q]? = some b) (j : Nat) :
    (layoutOf x c common changed).place q.1 q.2 j = b+j ∧ (layoutOf x c common changed).omits q.1 q.2 j = false := by
  simp only [layoutOf,plainLayout]
  rw [merges,at_]
  exact ⟨rfl,rfl⟩

theorem place_constant {q : Nat × Nat} (merges : (x.at_ q).merges = true) (j : Nat) :
    (layoutOf x c common changed).place q.1 q.2 j = (if j < (origin_ c q).data.size then constantAt c q j else constantAt c q (j-1)+1) ∧
    (layoutOf x c common changed).omits q.1 q.2 j = (if j < (origin_ c q).data.size then constantOut c q j else constantOut c q (j-1)) := by
  simp only [layoutOf,plainLayout]
  rw [merges]
  exact ⟨rfl,rfl⟩

theorem place_record {q : Nat × Nat} (merges : (x.at_ q).merges = false) (none_ : c.places.base[q]? = none) {i : Nat} (at_ : numbered c q = some i) (j : Nat) :
    (layoutOf x c common changed).place q.1 q.2 j = recordAt c i j ∧ (layoutOf x c common changed).omits q.1 q.2 j = recordOut c i j := by
  simp only [layoutOf,plainLayout]
  rw [merges,none_,at_]
  exact ⟨rfl,rfl⟩

theorem common_at (src : Parts x c common) (ok : c.complete = true) (listed : c.listed = true) {q : Nat × Nat} {n : Name} (own : common q = some n) {b : Nat}
    (at_ : c.places.base[q]? = some b) : (layoutOf x c common changed).common n = b ∧ n ∈ (layoutOf x c common changed).commons := by
  obtain ⟨i,li,rfl,mem⟩ := base_atom ok listed at_
  refine ⟨?_,List.mem_filterMap.mpr ⟨_,mem,own⟩⟩
  show ((c.present.find? fun p => common (from_ c p.1) == some n).map (·.2)).getD 0 = b
  cases e : c.present.find? fun p => common (from_ c p.1) == some n with
  | none => exact absurd (beq_iff_eq.mpr own) (by simpa using List.find?_eq_none.mp e _ mem)
  | some p =>
    have same := src.distinct (from_ c p.1) _ n (by simpa using List.find?_some e) own
    have there : c.places.base[from_ c p.1]? = some p.2 := (mem_present.mp (List.mem_of_find?_eq_some e)).2
    rw [same,at_] at there
    exact (Option.some.inj there).symm

theorem names_at (n : String) : (layoutOf x c common changed).names (ascii n) = (c.places.edge[n]?).filter fun a => !c.nowhere n a := by
  show ((spelled (ascii n)).bind _) = _
  rw [spelled_ascii]
  rfl

open Classical in
theorem stub_at (ok : c.entries = true) {file i g n off f : Nat} (hf : file < c.link.source.files.size) (hi : i < c.link.source.files[file]!.symbols.size)
    (ten : c.plan.kind (c.link.key file i) = 10) (place : c.place (c.link.key file i) = .inside g n off) (home : c.home (g,n) off = some f) :
    StubAt (layoutOf x c common changed) c f c.places.spot[((g,n),off)]? := by
  obtain ⟨out,all⟩ := one_each ok
  have listed : ∀ {file i g n off : Nat}, file < c.link.source.files.size → i < c.link.source.files[file]!.symbols.size → c.plan.kind (c.link.key file i) = 10 →
      c.place (c.link.key file i) = .inside g n off → c.home (g,n) off = some f → out[f]? = some c.places.spot[((g,n),off)]? := by
    intro file i g n off hf hi ten place home
    refine all (f,c.places.spot[((g,n),off)]?) (List.mem_flatMap.mpr ⟨file,List.mem_range.mpr hf,List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩⟩)
    dsimp only
    rw [ten,place]
    simp [home]
  have mine := listed hf hi ten place home
  have same : ∀ {a}, StubOf c f a → c.places.spot[((g,n),off)]? = some a := by
    rintro a ⟨⟨_,_,_,_,_,hf,hi,ten,place,home,at_⟩,_⟩
    have := listed hf hi ten place home
    rw [mine,at_] at this
    exact Option.some.inj this
  constructor
  · intro a at_ jumps
    have there : ∃ a, StubOf c f a := ⟨a,⟨_,_,_,_,_,hf,hi,ten,place,home,at_⟩,jumps⟩
    show (if h : ∃ a, StubOf c f a then some h.choose else none) = some a
    rw [dite_eq_left there]
    have := same there.choose_spec
    rw [at_] at this
    exact this.symm
  · intro none_
    show (if h : ∃ a, StubOf c f a then some h.choose else none) = none
    rw [dite_eq_right]
    rintro ⟨a,h⟩
    rw [same h] at none_
    cases none_

open Classical in
theorem stubs (h : Alone c β) (alone : ∀ s, c.foreign s = true → (layoutOf x c common changed).Quiet x s) (f : Nat) :
    ∀ a ∈ ((layoutOf x c common changed).shift β).stub f, ((layoutOf x c common changed).shift β).Jumps x (running c β).memory a (.chosen f) := by
  intro a mem
  change (if β ≤ f then ((layoutOf x c common changed).stub (f-β)).map (β+·) else none) = some a at mem
  split at mem
  · rename_i le
    obtain ⟨b,got,rfl⟩ := Option.map_eq_some_iff.mp mem
    change (if h : ∃ a, StubOf c (f-β) a then some h.choose else none) = some b at got
    split at got
    · rename_i there
      cases got
      obtain ⟨k,seen,g,n,off,calls,ten,place,home⟩ := there.choose_spec.2
      have := (h.leaps calls place home ten alone).2
      rwa [show β+(f-β) = f by omega] at this
    · cases got
  · cases mem

theorem mem_keptOf (src : Parts x c common) {q : Nat × Nat} (own : common q = none) {i : Nat} (li : i < c.program.atoms.size) (e : from_ c i = q)
    (why : (c.places.base[q]?).isSome = true ∨ (x.at_ q).merges = true ∨ (x.at_ q).frames = true) : q ∈ (layoutOf x c common changed).kept := by
  obtain ⟨a,b,d,f⟩ := src.here li e own
  exact mem_kept.mpr ⟨a,b,d,f,why⟩

/-- The addresses are those of the detailed description. -/
theorem addressed (src : Parts x c common) (flat : c.flat = true) (ok : c.complete = true) (listed : c.listed = true) (entries : c.entries = true) (bounds : Bounded c) :
    Addressed x (layoutOf x c common changed) c common where
  whole := by
    intro q own merges b at_ i
    obtain ⟨j,lj,e,_⟩ := base_atom ok listed at_
    obtain ⟨h1,h2,h3,_⟩ := src.here lj e own
    exact (place_whole (by rw [src.merges h1 h2 h3]; exact merges) at_ i).1
  entry := by
    intro q own merges i lt a at_
    obtain ⟨j,lj,e⟩ := entry_atom ok listed at_
    obtain ⟨h1,h2,h3,_⟩ := src.here lj e own
    have merges' : (x.at_ q).merges = true := by rw [src.merges h1 h2 h3]; exact merges
    have p := src.constants flat h1 h2 h3 merges'
    have size : (origin_ c q).data.size = (origin_ c q).size := p.size.trans p.same.size.symm
    have here := (place_constant (c := c) (common := common) (changed := changed) merges' i).1
    rw [ite_eq_left (by omega)] at here
    refine ⟨by rw [here]; unfold constantAt; dsimp only; rw [at_]; rfl,fun last => ?_⟩
    rw [(place_constant merges' (i+1)).1,ite_eq_right (by omega),here]
    rfl
  storage := fun q n own => ⟨src.unmerged q n own,fun b at_ => (common_at src ok listed own at_).1⟩
  here := by
    intro q b at_
    cases own : common q with
    | none =>
      obtain ⟨i,li,e,_⟩ := base_atom ok listed at_
      obtain ⟨h1,h2,h3,_⟩ := src.here li e own
      exact ⟨mem_keptOf src own li e (.inl (by rw [at_]; rfl)),fun merges i => (place_whole (by rw [src.merges h1 h2 h3]; exact merges) at_ i).2⟩
    | some n => exact (common_at src ok listed own at_).2
  there := by
    intro q own merges i lt a eq
    unfold Case.equal at eq
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨⟨_,at_⟩,keeps⟩ := eq
    replace at_ : entryAt c q (Case.entryStart (origin_ c q) i) = _ := at_
    obtain ⟨j,lj,e⟩ := entry_atom ok listed at_
    obtain ⟨h1,h2,h3,_⟩ := src.here lj e own
    have merges' : (x.at_ q).merges = true := by rw [src.merges h1 h2 h3]; exact merges
    have p := src.constants flat h1 h2 h3 merges'
    have size : (origin_ c q).data.size = (origin_ c q).size := p.size.trans p.same.size.symm
    have here := (place_constant (c := c) (common := common) (changed := changed) merges' i).2
    rw [ite_eq_left (by omega)] at here
    have no : constantOut c q i = false := by
      unfold constantOut
      dsimp only
      rw [at_]
      simpa using keeps
    refine ⟨mem_keptOf src own lj e (.inr (.inl merges')),here.trans no,fun last => ?_⟩
    rw [(place_constant merges' (i+1)).2,ite_eq_right (by omega)]
    exact no
  names := names_at
  bounds := bounds
  merges := by
    intro q own ⟨s,a,at_⟩
    obtain ⟨i,li,e⟩ := entry_atom ok listed at_
    obtain ⟨h1,h2,h3,_⟩ := src.here li e own
    exact src.merges h1 h2 h3
  stub := fun file i g n off f hf hi ten place home => stub_at entries hf hi ten place home

end Short
