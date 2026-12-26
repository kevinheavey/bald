import DriverBindOrdinaryNumber
import DriverBindOrdinaryRows
import DriverBindOrdinarySelection
import DriverRepeatedPaths
import DriverTwiceBindStages

/-! A strict GNU direct-object link. The model runs the existing regular
walk over parsed objects. The reference searches and selects separately.
Neither the model's winner nor the reference owner is an input. -/
namespace LinkReference.Equivalence.DriverBindOrdinary
open SystemLink SystemLink.Meaning SystemLink.Stages DriverStrongHome
open DriverTwicePair LinkRoutes

variable {o : SystemLink.Options} {inputs : List Input} {named : List Nat}
  {p : Selection} {c : Choosing} {k : Key} {f j : Nat} {report : Chosen}
  {fs : CoreLink.Files} {args : List String}

/-- The two successful reference computations. The size check excludes
an appended synthetic object. The paths identify occurrence zero. -/
structure Success (o : SystemLink.Options) (inputs : List Input) (named : List Nat)
    (c : Choosing) (p : Selection) : Prop where
  opts : OrdinaryOptions o
  search : (request o).choose inputs = .ok c
  run : Chosen.choose o inputs named = .ok p
  plain : Plain c
  size : p.link.source.files.size = c.files.size
  paths : (c.files.toList.map (·.path)).Nodup
  external : ∀ a ∈ c.files, a.path ≠ "<common>"

variable (h : Success o inputs named c p)
include h

theorem Success.single : ¬ c.Twice :=
  SystemLink.Request.choose_single h.search h.opts.strict ((request o).assigned_none h.opts.script) h.opts.machine

theorem Success.files : p.link.source.files = c.files := by
  exact (selection h.opts h.search h.run h.size).files

private theorem label (lt : f < p.link.source.files.size) :
    Chosen.called p f = (p.link.source.files[f]!.path,0) := by
  have nd : (p.link.source.files.toList.map (·.path)).Nodup := by rw [h.files]; exact h.paths
  rw [Chosen.called_eq p f lt,getElem!_pos p.link.source.files f lt]
  simp only [Chosen.occurrence,Prod.mk.injEq,true_and,List.count_eq_zero,List.map_take]
  intro mem
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have small : i < f := by rw [List.length_take] at hi; exact (Nat.lt_min.mp hi).1
  rw [List.getElem_take] at eq
  have same := nd.eq_of_getElem_eq (i := i) (j := f) (by simpa using Nat.lt_trans small lt)
    (by simpa using lt) (by simpa using eq)
  omega

/-- The winning offer in the reference history, the exact selected row,
the walk and the independent home table, for *any* defining row. -/
theorem Success.resolve (global : p.link.isGlobal k = true)
    (free : p.link.name k ∉ Resolved.assignedNames)
    (s : Strong c.files (p.link.name k) f j) :
    (∃ es i, (request o).Chooses inputs c es ∧
      Wins c.multiple (SystemLink.definitions (request o).base es (p.link.name k)) ⟨i+1,j,.regular false⟩) ∧
    c.owner (p.link.name k) = (.regular f j,false) ∧
    (walk false (direct c) (p.link.name k)).winner = some (f,j) ∧
    p.link.source.globals[k]!.owner = .regular f j ∧
    p.link.definition k = some (f,c.files[f]!.symbols[j]!) ∧
    Winner p (binding c.files) (p.link.name k) f j ∧
    Bound p (binding c.files) k ∧
    Chosen.home p k = (binding c.files).read (f,j) := by
  obtain ⟨es,history,_⟩ := SystemLink.Request.choose_chooses h.search
  obtain ⟨file,lost,offer⟩ := h.plain.atRow s
  obtain ⟨owner,i,won⟩ := referenceOwner history h.opts.strict
    ((request o).assigned_none h.opts.script) h.opts.machine file lost offer
  have own := selectedOwner (p := p) (selection h.opts h.search h.run h.size) global free owner
  have hit := ((h.plain.exact h.single).2 _ _ _).mpr s
  have lookup := (h.plain.lookup h.single).mpr s
  have lt : f < p.link.source.files.size := by rw [h.size]; exact s.file
  have w : Winner p (binding c.files) (p.link.name k) f j := by
    refine ⟨lookup,s,lt,?_,?_,?_,?_,label h lt⟩
    · rw [h.files]; exact s.row
    · rw [h.files]; rfl
    · rw [h.files]; rfl
    · rw [h.files]; exact h.external _ (Array.mem_of_getElem? file)
  have bound : Bound p (binding c.files) k := by
    refine ⟨global,⟨f,j,own,?_⟩,⟨f,j,w⟩,?_⟩
    · rw [h.files]; exact s
    · rw [h.files]; exact h.plain.unique h.single _
  refine ⟨⟨es,i,history,won⟩,owner,hit,own,?_,w,bound,?_⟩
  · simp [Linkage.definition,global,own,h.files]
  · have home := bound.homeIn
    simp only [Binding.homes,Std.HashMap.getElem?_map,lookup,Option.map_some,
      Option.some.injEq] at home
    exact home.symm

/-- A use only needs a provider somewhere among the input symbols. -/
def Provided (c : Choosing) (name : String) : Prop :=
  name ∉ Resolved.assignedNames ∧ ∃ f j, Strong c.files name f j

theorem Success.definitions (all : ∀ k ∈ report.used p, Provided c (p.link.name k))
    (table : report.homes = (binding c.files).homes) :
    report.moved p = [] ∧ (report.conditions p)[2]? = some ("definitions",true) := by
  have bound : ∀ k ∈ report.used p, Bound p (binding c.files) k := by
    intro k used
    obtain ⟨free,f,j,s⟩ := all k used
    exact (h.resolve (List.mem_filter.mp used).2 free s).2.2.2.2.2.2.1
  exact ⟨DriverStrongHome.moved table bound,DriverStrongHome.definitions table bound⟩

/-- The failure test is exact even for an arbitrary report. Repeated
relocations and roots naming the same key share one comparison. -/
theorem Success.moved_iff (used : k ∈ report.used p)
    (free : p.link.name k ∉ Resolved.assignedNames)
    (s : Strong c.files (p.link.name k) f j) :
    k ∈ report.moved p ↔
      report.homes[p.link.name k]? ≠ some ((binding c.files).read (f,j)) := by
  obtain ⟨_,_,_,_,_,_,_,home⟩ := h.resolve (List.mem_filter.mp used).2 free s
  unfold Chosen.home at home
  simp [Chosen.moved,used,home]

theorem Success.use {i : Nat} {r : Reloc} (use : (i,r) ∈ report.uses p)
    (key : p.link.source.names[i]![r.symbol]! = some k)
    (global : p.link.isGlobal k = true) (free : p.link.name k ∉ Resolved.assignedNames)
    (s : Strong c.files (p.link.name k) f j)
    (table : report.homes = (binding c.files).homes) :
    p.link.key i r.symbol = k ∧ k ∈ report.used p ∧ k ∉ report.moved p ∧
    p.link.definition k = some (f,c.files[f]!.symbols[j]!) ∧
    report.homes[p.link.name k]? = some ((binding c.files).read (f,j)) := by
  have eq : p.link.key i r.symbol = k := by simp [Linkage.key,key]
  have used : k ∈ report.used p :=
    List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨(i,r),use,eq⟩),global⟩
  obtain ⟨_,_,_,_,defn,w,_,_⟩ := h.resolve global free s
  have home : report.homes[p.link.name k]? = some ((binding c.files).read (f,j)) := by
    simp [table,Binding.homes,w.lookup]
  exact ⟨eq,used,fun bad => (h.moved_iff used free s).mp bad home,defn,home⟩

/-- Start at an actual relocation whose symbol is a global undefined row.
The provider can precede or follow the caller. The comparison does not
require a supplied key, a winner, or an observation from the report. -/
theorem Success.relocation {i : Nat} {r : Reloc} (order : DirectOrder c)
    (use : (i,r) ∈ report.uses p)
    (hi : i < c.files.size) (lt : r.symbol < c.files[i]!.symbols.size)
    (bind : c.files[i]!.symbols[r.symbol]!.binding = 1)
    (undef : c.files[i]!.symbols[r.symbol]!.location = .undefined)
    (free : referenceName c.files[i]!.symbols[r.symbol]!.name ∉ Resolved.assignedNames)
    (s : Strong c.files (referenceName c.files[i]!.symbols[r.symbol]!.name) f j) :
    let n := referenceName c.files[i]!.symbols[r.symbol]!.name
    let key := p.link.key i r.symbol
    key ∈ report.used p ∧ p.link.name key = n ∧
    (walk false (direct c) n).winner = some (f,j) ∧
    p.link.source.globals[key]!.owner = .regular f j ∧
    p.link.definition key = some (f,c.files[f]!.symbols[j]!) ∧
    Chosen.home p key = (binding c.files).read (f,j) ∧
    (key ∈ report.moved p ↔ report.homes[n]? ≠ some ((binding c.files).read (f,j))) := by
  have file : c.files[i]! ∈ c.files := by rw [getElem!_pos c.files i hi]; exact Array.getElem_mem hi
  have pos := ((h.plain.files _ file).ordinary r.symbol lt (by simp [bind])).1
  obtain ⟨k,atKey,has⟩ := number (request o) order hi pos lt bind undef
  have keep := selection h.opts h.search h.run h.size
  obtain ⟨g,row,name⟩ := keep.has _ _ has
  have key : p.link.key i r.symbol = k := by simp [Linkage.key,keep.names,atKey]
  have global : p.link.isGlobal k = true := by
    simpa [Linkage.isGlobal] using (Array.getElem?_eq_some_iff.mp row).1
  have spelling : p.link.name k = referenceName c.files[i]!.symbols[r.symbol]!.name := by
    simp [Linkage.name,global,getElem!_def,row,name]
  have used : k ∈ report.used p :=
    List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨(i,r),use,key⟩),global⟩
  rw [← spelling] at free s
  obtain ⟨_,_,hit,owner,defn,_,_,home⟩ := h.resolve global free s
  dsimp only
  rw [key,← spelling]
  exact ⟨used,rfl,hit,owner,defn,home,h.moved_iff used free s⟩

/-- In both directions the observable reference owner and the walk
describe exactly the same partial function on regular strong names. -/
theorem Success.owner_iff {n : String} :
    c.owner n = (.regular f j,false) ↔ (walk false (direct c) n).winner = some (f,j) := by
  rw [(h.plain.exact h.single).2]
  obtain ⟨_,history,_⟩ := SystemLink.Request.choose_chooses h.search
  constructor
  · intro owner
    obtain ⟨a,s,file,lost,offer⟩ := ownerOffer history h.opts.machine owner
    rw [h.plain.drops f (Array.getElem?_eq_some_iff.mp file).1] at lost
    cases lost
    exact h.plain.offers.mp ⟨_,by simp [direct,rows,file],Array.mem_toList_iff.mpr offer⟩
  · intro strong
    obtain ⟨file,lost,offer⟩ := h.plain.atRow strong
    exact (referenceOwner history h.opts.strict ((request o).assigned_none h.opts.script)
      h.opts.machine file lost offer).1

omit h in
private theorem modelBinding (parsed : Ideal.objects (Model.stages false) fs args =
    some c.files.toList) :
    Ideal.binding (Model.stages false) fs args =
      if clean (direct c) (walk false (direct c)) then some (walk false (direct c)) else none := by
  cases cmd : Ideal.command (Model.stages false) fs args with
  | none => simp [Ideal.objects,Ideal.raw,cmd] at parsed
  | some pair =>
    obtain ⟨x,paths⟩ := pair
    simp only [Ideal.binding,Ideal.winners,Ideal.shards,Ideal.dropped,cmd,parsed,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rfl

omit h in
theorem rejected_iff (files : Plain c)
    (parsed : Ideal.objects (Model.stages false) fs args = some c.files.toList) :
    Ideal.binding (Model.stages false) fs args = none ↔
      ∃ n f j g i, Strong c.files n f j ∧ Strong c.files n g i ∧ (f,j) ≠ (g,i) := by
  rw [modelBinding (c := c) parsed,← files.twice_iff]
  by_cases dup : c.Twice
  · rw [← files.ordered_eq,DriverTwiceBind.dirty dup]
    exact iff_of_true rfl dup
  · simp [(files.exact dup).1,dup]

theorem Success.bind (parsed : Ideal.objects (Model.stages false) fs args =
    some c.files.toList) :
    Ideal.binding (Model.stages false) fs args = some (walk false (direct c)) ∧
    ∀ n i s, (walk false (direct c) n).winner = some (i,s) ↔ Strong c.files n i s := by
  obtain ⟨ok,exact_⟩ := h.plain.exact h.single
  rw [modelBinding (c := c) parsed,ok]
  exact ⟨rfl,exact_⟩

omit h in
/-- The permissive search supplies the duplicate rows. The strict
reference cannot choose, and the existing direct model cannot bind. -/
theorem refusal {q : SystemLink.Request} (strict : q.multiple = false) (plain : q.assigned = [])
    (machine : q.machine = .x86)
    (accepted : ({q with multiple := true} : SystemLink.Request).choose inputs = .ok c)
    (files : Plain c) (dup : c.Twice)
    (parsed : Ideal.objects (Model.stages false) fs args = some c.files.toList) :
    (∀ d, q.choose inputs ≠ .ok d) ∧
    Ideal.binding (Model.stages false) fs args = none ∧
    (driven (Model.stages false)).link fs args = none := by
  have reject : Ideal.binding (Model.stages false) fs args = none := by
    rw [modelBinding (c := c) parsed,← files.ordered_eq,DriverTwiceBind.dirty dup]
    rfl
  refine ⟨?_,reject,?_⟩
  · intro d ok
    have eq := Except.ok.inj ((SystemLink.Request.choose_allowing ok).symm.trans accepted)
    subst c
    exact SystemLink.Request.choose_single ok strict plain machine dup
  · rw [driven_link]
    apply link_none_inputs
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro a ok
    have bound := (known ok).2.2.1
    rw [reject] at bound
    cases bound

#print axioms Success.owner_iff
#print axioms Success.relocation
#print axioms Success.resolve
#print axioms Success.bind
#print axioms Success.definitions
#print axioms Success.use
#print axioms Success.moved_iff
#print axioms rejected_iff
#print axioms refusal
end LinkReference.Equivalence.DriverBindOrdinary
