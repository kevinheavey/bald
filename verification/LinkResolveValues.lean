import LinkPlan

/-! The values of the names that a command defines do not decide which files, groups, definitions and sections
a link gets. -/
namespace LinkResolve

/-- The definition with the value that `v` gives its name, if it is one of the command: it lies in no section. -/
def Defn.give (v : Nat → Nat) (d : Defn) : Defn :=
  if d.sectionId = 0 ∧ d.common = none then {d with value := v d.key} else d

variable {v : Nat → Nat}

@[simp] theorem Defn.give_key (d : Defn) : (d.give v).key = d.key := by unfold give; split <;> rfl
@[simp] theorem Defn.give_section (d : Defn) : (d.give v).sectionId = d.sectionId := by unfold give; split <;> rfl
@[simp] theorem Defn.give_common (d : Defn) : (d.give v).common = d.common := by unfold give; split <;> rfl
@[simp] theorem Defn.give_kind (d : Defn) : (d.give v).kind = d.kind := by unfold give; split <;> rfl
@[simp] theorem Defn.give_size (d : Defn) : (d.give v).size = d.size := by unfold give; split <;> rfl
@[simp] theorem Defn.give_weak (d : Defn) : (d.give v).weak = d.weak := by unfold give weak; split <;> rfl

theorem Defn.give_placed {d : Defn} (h : d.sectionId ≠ 0) : d.give v = d := by simp [give,h]
theorem Defn.give_shared {d : Defn} (h : d.common ≠ none) : d.give v = d := by simp [give,h]

def Object.give (v : Nat → Nat) (o : Object) : Object := {o with defs := o.defs.map (Defn.give v)}

@[simp] theorem Object.give_refs (o : Object) : (o.give v).refs = o.refs := rfl

/-- A file of the link has no such definition. -/
def Object.Placed (o : Object) : Prop := ∀ d ∈ o.defs, d.sectionId ≠ 0

theorem Object.Placed.give {o : Object} (h : o.Placed) : o.give v = o := by
  have : o.defs.map (Defn.give v) = o.defs := by
    conv => rhs; rw [← List.map_id o.defs]
    exact List.map_congr_left fun d m => Defn.give_placed (h d m)
  unfold Object.give
  rw [this]

private def Demand.give (v : Nat → Nat) (d : Demand) : Demand := {d with owner := d.owner.give v}

private theorem demands_give (mode : ArchiveMode) (live : List Object) :
    demands mode (live.map (Object.give v)) = (demands mode live).map (Demand.give v) := by
  unfold demands
  rw [List.flatMap_map,List.map_flatMap]
  rw [List.flatMap_def,List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun o _ => ?_)
  simp only [Object.give_refs]
  split
  · simp [Demand.give,Function.comp_def]
  · simp only [List.map_append,List.map_map,Function.comp_def,Demand.give,Object.give,List.filterMap_map,List.map_filterMap,
      Defn.give_common,Defn.give_key]
    congr 1
    refine congrArg (List.filterMap · o.defs) (funext fun d => ?_)
    split <;> rfl

private theorem answers_give (d : Demand) (x : Defn) : answers (d.give v) (x.give v) = answers d x := by
  simp [answers,Demand.give]

private theorem answers_owner (d : Demand) (x : Defn) : answers (d.give v) x = answers d x := rfl

private theorem eligible_give (mode : ArchiveMode) (live : List Object) (d : Demand) (o : Object) :
    eligible mode (live.map (Object.give v)) (d.give v,o) = eligible mode live (d,o) := by
  have answered : ((live.map (Object.give v)).any fun x => x.defs.any (answers (d.give v))) = live.any fun x => x.defs.any (answers d) := by
    simp only [List.any_map,Object.give,Function.comp_def,answers_give]
  unfold eligible
  dsimp only
  rw [answered]
  rfl

private theorem next_give (mode : ArchiveMode) (live pool : List Object) :
    next mode (live.map (Object.give v)) pool = next mode live pool := by
  unfold next choose
  dsimp only
  rw [demands_give]
  generalize demands mode live = ds
  split
  · induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons,List.findSome?_cons,eligible_give]
      cases pool.find? fun o => eligible mode live (d,o) with
      | none => exact ih
      | some o => rfl
  · induction pool with
    | nil => rfl
    | cons o pool ih =>
      have same : (ds.map (Demand.give v)).find? (fun d => eligible mode (live.map (Object.give v)) (d,o)) =
          (ds.find? fun d => eligible mode live (d,o)).map (Demand.give v) := by
        rw [List.find?_map]
        simp only [Function.comp_def,eligible_give]
      simp only [List.findSome?_cons,same]
      cases ds.find? fun d => eligible mode live (d,o) with
      | none => exact ih
      | some d => rfl

private theorem next_mem {mode : ArchiveMode} {live pool : List Object} {o : Object} (h : next mode live pool = some o) : o ∈ pool := by
  unfold next choose at h
  dsimp only at h
  obtain ⟨⟨d,x⟩,found,rfl⟩ := Option.map_eq_some_iff.mp h
  split at found
  · obtain ⟨_,_,f⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨y,g,e⟩ := Option.map_eq_some_iff.mp f
    cases e
    exact List.mem_of_find?_eq_some g
  · obtain ⟨y,m,f⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp f
    cases e
    exact m

theorem select_give {i : Input} (rows : ∀ o ∈ i.archive, o.give v = o) :
    select ⟨i.regular.map (Object.give v),i.archive,i.mode⟩ = (select i).map (Object.give v) := by
  obtain ⟨live,pool,mode⟩ := i
  unfold select
  dsimp only at rows ⊢
  generalize pool.length = n
  induction n generalizing live pool with
  | zero => rfl
  | succ n ih =>
    unfold drain
    rw [next_give]
    cases found : next mode live pool with
    | none => rfl
    | some o =>
      have mem := next_mem found
      have := ih (live ++ [o]) (remainder mode pool o) fun x m => rows x (List.mem_of_mem_erase ((remainder_perm ..).mem_iff.mp m))
      rw [List.map_append,List.map_singleton,rows o mem] at this
      exact this

section
variable {i : Input}

/-- The input of the same command with other values. -/
def Input.give (v : Nat → Nat) (i : Input) : Input := ⟨i.regular.map (Object.give v),i.archive,i.mode⟩

variable (rows : ∀ o ∈ i.archive, o.give v = o)
include rows

theorem discarded_give : discarded (i.give v) = discarded i := by
  unfold discarded Input.give
  rw [select_give rows]
  have entries : ((select i).map (Object.give v)).flatMap (fun o => o.linkonce.entries) = (select i).flatMap fun o => o.linkonce.entries := by
    rw [List.flatMap_map]; rfl
  have shared (x : LinkOnceEntry) : x.shared ((select i).map (Object.give v)) = x.shared (select i) := by
    unfold LinkOnceEntry.shared
    dsimp only
    rw [entries,List.find?_map]
    unfold LinkOnceEntry.related
    rw [Option.any_map]
    rfl
  unfold competing LinkOnceEntry.claims
  rw [List.flatMap_map,funext shared]
  rfl

theorem unmasked_give : unmasked (i.give v) = (unmasked i).map (Defn.give v) := by
  unfold unmasked
  dsimp only
  rw [discarded_give rows]
  unfold Input.give
  have defs : ((select i).map (Object.give v)).flatMap Object.defs = ((select i).flatMap Object.defs).map (Defn.give v) := by
    rw [List.flatMap_map,List.map_flatMap]
    rfl
  rw [select_give rows,defs,List.filter_map]
  simp only [Function.comp_def,Defn.give_section]

omit rows in
private theorem requests_give (ds : List Defn) (k : Nat) : requests (ds.map (Defn.give v)) k = requests ds k := by
  unfold requests
  rw [List.filter_map]
  simp only [Function.comp_def,Defn.give_common,Defn.give_key]
  conv => rhs; rw [← List.map_id (List.filter _ ds)]
  refine List.map_congr_left fun d m => Defn.give_shared ?_
  have := (List.mem_filter.mp m).2
  simp only [Bool.and_eq_true,Option.isSome_iff_ne_none] at this
  exact this.1

omit rows in
private theorem ordinary_give (ds : List Defn) : ordinaryDefs (ds.map (Defn.give v)) = (ordinaryDefs ds).map (Defn.give v) := by
  unfold ordinaryDefs
  rw [List.filter_map]
  simp only [Function.comp_def,Defn.give_common]

theorem allocations_give : allocations (unmasked (i.give v)) = allocations (unmasked i) := by
  rw [unmasked_give rows]
  unfold allocations aggregate
  simp only [requests_give,ordinary_give,List.filterMap_map,List.any_map,Function.comp_def,Defn.give_common,Defn.give_key,Defn.give_weak]

omit rows in
private theorem allocated (c : Common) : c.defn.give v = c.defn := Defn.give_placed (by simp [Common.defn,LinkIndex.inputCommon])

theorem surviving_give : surviving (i.give v) = (surviving i).map (Defn.give v) := by
  unfold surviving normalizeDefs
  rw [allocations_give rows,unmasked_give rows,ordinary_give,List.map_append,List.map_map]
  simp only [Function.comp_def,allocated]

theorem candidates_give (k : Nat) : candidates (i.give v) k = (candidates i k).map (Defn.give v) := by
  unfold candidates
  rw [surviving_give rows,List.filter_map]
  simp only [Function.comp_def,Defn.give_key]

private def Binding.give (v : Nat → Nat) (b : Binding) : Binding := ⟨b.winner.map (Defn.give v),b.collision⟩

omit rows in
private theorem resolve_give (ds : List Defn) : resolve (ds.map (Defn.give v)) = (resolve ds).give v := by
  have step (b : Binding) (d : Defn) : bind (b.give v) (d.give v) = (bind b d).give v := by
    obtain ⟨w,c⟩ := b
    cases w with
    | none => rfl
    | some x =>
      simp only [bind,Binding.give,Option.map_some,Defn.give_weak]
      split <;> (try split) <;> rfl
  have all (b : Binding) : (ds.map (Defn.give v)).foldl bind (b.give v) = (ds.foldl bind b).give v := by
    induction ds generalizing b with
    | nil => rfl
    | cons d ds ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,step]; exact ih _
  exact all ⟨none,false⟩

/-- The same definition wins. -/
theorem lookup_give (k : Nat) : lookup (i.give v) k = (lookup i k).map (Defn.give v) := by
  unfold lookup
  rw [candidates_give rows,resolve_give]
  rfl

theorem weakOnly_give (k : Nat) : weakOnly (i.give v) k = weakOnly i k := by
  unfold weakOnly Input.give
  rw [select_give rows,List.flatMap_map]
  rfl

theorem valid_give : valid (i.give v) = valid i := by
  unfold valid
  have : (select (i.give v)).flatMap Object.required = (select i).flatMap Object.required := by
    unfold Input.give
    rw [select_give rows,List.flatMap_map]
    rfl
  rw [this,surviving_give rows,List.all_map]
  simp only [Function.comp_def,Defn.give_key,candidates_give rows,resolve_give,lookup_give rows,Option.isSome_map]
  rfl
end

#print axioms select_give
#print axioms lookup_give
#print axioms valid_give
end LinkResolve
