import WasmInOrder

/-! A link of objects alone, in the terms of `WasmReplay.Setting`. Bald gives its names no numbers, so here they get some. -/
open WasmLink WasmLink.Meaning CoreLink
namespace WasmReplay.CommandLine

/-- All names of these files that others can see, and those that options ask for. -/
def names (files : List ObjectFile) (needs : List String) : List String := ((files.flatMap fun f => (seenOf f).map (·.name)) ++ needs).dedup

/-- The files in the order of the command, and no archive member. -/
def setting (files : List ObjectFile) (needs : List String) : Setting where
  w := {
    objects := files.length
    rows := fun f => (seenOf (files.getD f default)).map fun s =>
      ⟨(names files needs).idxOf s.name,isDefinition s,Symbol.weak s,!(groupsOf (files.getD f default) s).isEmpty⟩
    member := fun _ => none
    definitions := fun _ => []
    provider := fun _ => none
    eager := files.length
    positions := []
    libraries := []
    roots := needs.map (names files needs).idxOf }
  names := (names files needs).length
  spell := fun i => (names files needs).getD i ""
  file := fun f => files.getD f default
  member := fun _ => default
  place := id

variable {files : List ObjectFile} {needs : List String}

theorem numbered {z : String} (h : z ∈ names files needs) : (names files needs).idxOf z < (names files needs).length ∧ (names files needs).getD ((names files needs).idxOf z) "" = z := by
  have lt := List.idxOf_lt_length_iff.mpr h
  exact ⟨lt,by rw [List.getD_eq_getElem _ _ lt,List.getElem_idxOf]⟩

theorem mentioned {f : Nat} {s : Symbol} (lt : f < files.length) (m : s ∈ seenOf (files.getD f default)) : s.name ∈ names files needs := by
  refine List.mem_dedup.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨files.getD f default,?_,List.mem_map_of_mem m⟩))
  rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem lt

theorem asked {z : String} (m : z ∈ needs) : z ∈ names files needs := List.mem_dedup.mpr (List.mem_append_right _ m)

/-- **It is a setting for the proofs about the order,** if the files are as compilers make them. -/
theorem good (once : ∀ f ∈ files, ((seenOf f).filter isDefinition).Pairwise (·.name ≠ ·.name))
    (agree : ∀ e f, e < files.length → f < files.length → e ≠ f → Agree (files.getD e default) (files.getD f default)) : (setting files needs).Good where
  distinct := by
    intro a b la lb h
    have h : (names files needs).getD a "" = (names files needs).getD b "" := h
    rw [List.getD_eq_getElem _ _ la,List.getD_eq_getElem _ _ lb] at h
    exact (List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp h
  rows := by
    intro f lt
    show List.Forall₂ _ ((seenOf _).map _) (seenOf _)
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_same.mpr fun s m => ⟨(numbered (mentioned lt m)).2,rfl,rfl,?_⟩
    show (!(groupsOf (files.getD f default) s).isEmpty) = true ↔ ∃ g, g ∈ groupsOf (files.getD f default) s
    cases groupsOf (files.getD f default) s <;> simp
  ids := by
    intro f lt x m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    exact (numbered (mentioned lt ms)).1
  once := by
    intro f lt
    refine once _ ?_
    show files.getD f default ∈ files
    rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem _
  agree := agree
  eager := Nat.le_refl _
  member := by intro m f h; cases h
  apart := fun _ _ h => h
  single := by intro _ _ f h; cases h
  definitions := by intro m lt; exact absurd lt (Nat.not_lt_zero _)
  defined := by intro m id h; cases h
  provider := by intro id m; simp [setting]

theorem plain (once : ∀ f ∈ files, ((seenOf f).filter isDefinition).Pairwise (·.name ≠ ·.name)) : (setting files needs).w.Plain (setting files needs).names where
  whole := rfl
  shared := rfl
  alone _ _ _ _ _ _ := rfl
  asked _ _ := .inl rfl
  small := by
    intro f lt x m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    exact (numbered (mentioned lt ms)).1
  twice := by
    intro f lt
    show (((seenOf _).map _).filter _).Pairwise _
    rw [List.filter_map,List.pairwise_map]
    have mem : files.getD f default ∈ files := by rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem _
    refine List.Pairwise.imp_of_mem (fun {a b} ma mb ne e => ne ?_) (once _ mem)
    have a_ := (numbered (needs := needs) (mentioned lt (List.mem_filter.mp ma).1)).2
    have b_ := (numbered (needs := needs) (mentioned lt (List.mem_filter.mp mb).1)).2
    rw [← a_,← b_]
    exact congrArg (fun i => (names files needs).getD i "") e

/-- The inputs are these files: objects, and archives that are taken whole. -/
inductive Direct : List Input → List ObjectFile → Prop
  | nil : Direct [] []
  | object {f : ObjectFile} {inputs files} (more : Direct inputs files) : Direct (.object f :: inputs) (f :: files)
  | whole {path : String} {members : Array ObjectFile} {inputs files} (more : Direct inputs files) : Direct (.archive path members true :: inputs) (members.toList ++ files)

theorem Direct.lists {g : Setting} {inputs files} (h : Direct inputs files) : ∀ {o p : Nat}, (∀ (i : Nat) f, files[i]? = some f → g.file (o+i) = f) →
    g.Lists inputs o 0 p (List.replicate files.length .object) := by
  induction h with
  | nil => exact fun _ => .nil
  | @object f inputs files _ ih =>
    intro o p each
    refine .object (by simpa using each 0 f rfl) (ih fun i f' e => ?_)
    have := each (i+1) f' e
    rwa [show o+(i+1) = o+1+i by omega] at this
  | @whole path members inputs files _ ih =>
    intro o p each
    rw [List.length_append,← List.replicate_append_replicate,Array.length_toList]
    refine .whole (fun i f e => ?_) (ih fun i f e => ?_)
    · refine each i f ?_
      rw [List.getElem?_append_left (by simpa using (Array.getElem?_eq_some_iff.mp e).1),Array.getElem?_toList]; exact e
    · have := each (members.size+i) f (by rw [List.getElem?_append_right (by simp),Array.length_toList,Nat.add_sub_cancel_left]; exact e)
      rwa [← Nat.add_assoc] at this

theorem placed {w : World} (e : w.positions = []) (l : w.libraries = []) : ∀ {n o : Nat}, o + n = w.eager → w.Placed (List.replicate n .object) o 0 0 := by
  intro n
  induction n with
  | zero => intro o h; exact ⟨by simpa using h,by simp [e],by simp [l]⟩
  | succ n ih => intro o h; exact ⟨by omega,ih (by omega)⟩

/-- The Lean linker made this link of the inputs. `needs` are the names that options ask for. -/
def Links (inputs : List Input) (needs : List String) (l : Link) : Prop :=
  ∃ (multiple : Bool) (pool pool' : Pool Meaning.Task) (work : List (List Meaning.Task)) (s : Loading), shelveAll (#[],[]) inputs = .ok (pool,work) ∧
    Loading.walk.run {multiple := multiple} pool (work.reverse.flatten ++ needs.map .need) = .ok (s,pool') ∧
    l.files = s.files ∧ l.groups = s.groups ∧ (∀ z, l.chosen[z]? = (s.names.getD z {}).row) ∧ Chosen l

/-- **The Lean linker's link is these files in their order,** with a definition for each name as `Found` says. -/
theorem found (once : ∀ f ∈ files, ((seenOf f).filter isDefinition).Pairwise (·.name ≠ ·.name))
    (agree : ∀ e f, e < files.length → f < files.length → e ≠ f → Agree (files.getD e default) (files.getD f default)) {inputs : List Input} (direct : Direct inputs files)
    {l : Link} (links : Links inputs needs l) :
    (setting files needs).Found l (List.range files.length) (List.range files.length) [] := by
  obtain ⟨multiple,pool,pool',work,s,shelved,run,files_,groups,chosen,right⟩ := links
  refine found_in_order (good once agree) (plain once) (direct.lists fun i f e => ?_) (placed rfl rfl (Nat.zero_add _)) (needs := needs.map fun z => (some ((names files needs).idxOf z),z))
    (fun i m => ?_) ?_ shelved (by rw [List.map_map]; exact run) files_ groups chosen right
  · show files.getD (0+i) default = f
    rw [Nat.zero_add,List.getD_eq_getElem?_getD,e]; rfl
  · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact numbered (asked mz)
  · show needs.map _ = _
    rw [List.filterMap_map]
    exact (congrFun (List.filterMap_eq_map (f := (names files needs).idxOf)) needs).symm

#print axioms found
end WasmReplay.CommandLine
