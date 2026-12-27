import DriverResolvedStrongHomes

/-! Ordinary GNU selection against a reached set of translated walks and
finish. Every nonlocal use of a covered name has the strong provider's
numbered global, including after a GNU boundary overwrite. -/
namespace DriverResolvedStrong
open BindFinish
open BaldStage (Binding Parsed Match)
open SystemLink SystemLink.Meaning SystemLink.Stages
open bald_resolve_walk (Inputs Contents)
open Relr.Elf.Objects (FileInfo Symbol)
open DriverResolvedHome (labels label)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [bald_output_apply_types.Foreign α]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Nat → Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {m : Match} {us : List (Parsed α)} {raw : List ByteArray}
  {b : Binding α} {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}
  {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {k : Key} {f j : Nat} {paths : List String}

/-- A property of the selected files, before looking at either global
table. Check the section against COMDAT loss and SHF_EXCLUDE. -/
structure Sole (c : Choosing) (n : String) (f j : Nat) : Prop where
  strong : DriverStrongHome.Strong c.files n f j
  unique : ∀ a i, DriverStrongHome.Strong c.files n a i → a = f ∧ i = j
  section_ : ∀ sec, c.files[f]!.symbols[j]!.location = .inside sec →
    c.files[f]!.sections[sec]!.flags &&& 0x80000000 = 0 ∧ ∀ g ∈ c.files[f]!.comdats, sec ∉ g.members
  ordinary : c.files[f]!.path ≠ "<common>"

/-- Derive survival at the actual occurrence, without a premise about
the output of group selection. Other sections may be in groups. -/
theorem Sole.kept {n} (single : Sole c n f j) (search : (request o).choose xs = .ok c) :
    ∃ lost, c.dropped[f]? = some lost ∧ c.files[f]!.loses lost c.files[f]!.symbols[j]! = false := by
  obtain ⟨_,h,_⟩ := Request.choose_chooses search
  have file : c.files[f]? = some c.files[f]! := by simp [single.strong.file]
  rw [← Array.getElem?_toList,h.history.files,List.getElem?_map] at file
  obtain ⟨⟨a,b,lost⟩,pos,eq⟩ := Option.map_eq_some_iff.mp file
  change b = c.files[f]! at eq
  subst b
  refine ⟨lost,?_,?_⟩
  · rw [← Array.getElem?_toList,h.history.dropped,List.getElem?_map,pos]; rfl
  obtain ⟨e,mem,atFile⟩ := List.mem_filterMap.mp (List.mem_of_getElem? pos)
  cases e with
  | shared => cases atFile
  | object x y d =>
    cases atFile
    obtain ⟨before,after,split⟩ := List.append_of_mem mem
    have groups := (h.history.groups _ _ _ _ _ split).2
    unfold ObjectFile.loses
    split
    · rename_i sec loc
      obtain ⟨flags,alone⟩ := single.section_ _ loc
      have no : sec ∉ lost := by
        intro bad
        obtain ⟨l,g,r,eq,member,_⟩ := (groups _).mp bad
        exact alone g (by rw [eq]; simp) member
      simp [flags,no]
    · rfl

#print axioms Sole.kept

/-- Each use, not just the definition itself, resolves through the actual
file table. The reported source is indexed by file occurrence and symbol. -/
def Covered (infos : Nat → FileInfo) (us : List (Parsed α)) (b : Binding α)
    (n : List Nat) (f j : Nat) : Prop :=
  ∀ a < us.length, ∀ (i : Nat) y, (infos a).symbols[i]? = some y → y.binding ≠ 0 → y.name = n →
    ∃ x, b.of us a i = some x ∧ x ∈ b.globals ∧ Spells x n ∧ x.rank.val = 3 ∧ AtSource n f j x.def

/-- No winner, homes or old LinkPlan.oracle result in the hypotheses. -/
theorem agree (opts : Ordinary o) (search : (request o).choose xs = .ok c)
    (selection : Chosen.choose o xs named = .ok p)
    (order : paths = (c.files.map (·.path)).toList)
    (r : Run spell inputs on infos route read shown raw us m b c.files)
    (global : p.link.isGlobal k = true) (single : Sole c (p.link.name k) f j) :
    p.link.source.globals[k]!.owner =
      (if p.link.name k ∈ Resolved.assignedNames then .layout true else .regular f j) ∧
    p.link.source.globals[k]!.weak = false ∧
    Covered infos us b (CoreLink.letters (p.link.name k)) f j ∧
    (b.Own (CoreLink.letters (p.link.name k)) ↔ p.link.name k ∈ Resolved.assignedNames) ∧
    (homes (labels paths) us b)[p.link.name k]? = some (Chosen.home p k) := by
  obtain ⟨s,drop,survives⟩ := single.kept search
  have plain := (r.direct 0 (by decide)).plain (r.occurs 0 (by decide))
  obtain ⟨owner,weak,file,_⟩ := selectedOwner opts search selection global plain single.strong drop survives single.unique
  have d := r.direct 0 (by decide)
  have lt := single.strong.file
  obtain ⟨z,row,one,defn,_,sp,loc,val⟩ := d.rows.provider single.strong
  have exact_ : CoreLink.letters (p.link.name k) = z.name := by
    rw [sp,CoreLink.letters_exact ((r.occurs 0 (by decide)).bytes _ _ _ (d.size ▸ lt) row)]
  have sole := single.unique
  rw [sp] at sole
  obtain ⟨own,home⟩ := r.home (ls := labels paths) lt row one defn sole
  rw [← sp] at own home
  rw [exact_]
  refine ⟨owner,weak,?_,own,home.trans ?_⟩
  · intro a ha i y use nonlocal_ nm
    rw [← d.length,← d.rows.size] at ha
    obtain ⟨x,hit,mem,spells,rank,source⟩ := r.cover lt row one defn sole ha use nonlocal_ nm
    exact ⟨x,hit,mem,spells,by rw [rank]; rfl,source⟩
  · obtain ⟨suffix,paths_⟩ := selectedPaths opts search selection
    rw [← order] at paths_
    have label_ := label paths_ (f := f) (by simpa [order] using lt)
    have same : p.link.source.files[f]! = c.files[f]! := by simp [getElem!_def,file]
    by_cases three : p.link.name k ∈ Resolved.assignedNames
    · simp [Chosen.home,Chosen.homeIn,Linkage.place,global,owner,three]
    · simp [Chosen.home,Chosen.homeIn,Linkage.place,Linkage.definition,global,owner,three,
        same,loc,val,single.ordinary,label_,Chosen.called]

/-- Retain the other report fields, especially the section and storage
sets used to compute relocation demand. Replace homes from Binding alone. -/
def report (paths : List String) (us : List (Parsed α)) (b : Binding α) (other : Chosen) : Chosen :=
  {other with homes := homes (labels paths) us b}

theorem definitions {β : Type} (batch : List β) (path : β → String) (bytes : β → ByteArray)
    (parsed : β → Parsed α) (opts : Ordinary o) (search : (request o).choose xs = .ok c)
    (selection : Chosen.choose o xs named = .ok p)
    (order : batch.map path = (c.files.map (·.path)).toList)
    (r : Run spell inputs on infos route read shown (batch.map bytes) (batch.map parsed) m b c.files)
    (other : Chosen) (providers : ∀ k ∈ other.used p, ∃ f j, Sole c (p.link.name k) f j) :
    let result := report (batch.map path) (batch.map parsed) b other
    result.used p = other.used p ∧ result.moved p = [] ∧
    (result.conditions p)[2]? = some ("definitions",true) := by
  intro result
  have used : result.used p = other.used p := rfl
  have moved : result.moved p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k mem
    rw [used] at mem
    obtain ⟨f,j,sole⟩ := providers k mem
    have ok := (agree opts search selection order r (List.mem_filter.mp mem).2 sole).2.2.2.2
    unfold Chosen.home at ok
    simp [result,report,ok]
  exact ⟨used,moved,by simp [Chosen.conditions,moved]⟩

#print axioms agree
#print axioms definitions
end DriverResolvedStrong
