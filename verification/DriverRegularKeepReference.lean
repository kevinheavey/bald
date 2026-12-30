import DriverNoGrowthSelection

/-! Track the reference linker's discard sets from GNU search through
selection. Absence of a group is local to the file under inspection.
A script could still discard sections, so exclude it explicitly. -/
namespace LinkReference.Equivalence.DriverRegularKeep
open SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (bind_ok)
open Std (HashSet)

private def Paired (files : Array ObjectFile) (drops : Array (HashSet Nat)) : Prop :=
  files.size = drops.size ∧ ∀ (f : Nat) (a : ObjectFile) (d : HashSet Nat),
    files[f]? = some a → drops[f]? = some d → a.comdats = [] → ∀ n, n ∉ d

private theorem history {q : SystemLink.Request} {xs : List Input} {c : Choosing} {es : List Entered}
    (h : q.Chooses xs c es) : Paired c.files c.dropped := by
  constructor
  · have eq := congrArg List.length h.history.files
    have eq' := congrArg List.length h.history.dropped
    simp only [Array.length_toList,List.length_map] at eq eq'
    exact eq.trans eq'.symm
  intro f a d file lost groups n mem
  rw [← Array.getElem?_toList,h.history.files,List.getElem?_map] at file
  rw [← Array.getElem?_toList,h.history.dropped,List.getElem?_map] at lost
  obtain ⟨⟨x,b,t⟩,row,eq⟩ := Option.map_eq_some_iff.mp file
  rw [row] at lost
  cases eq
  cases lost
  obtain ⟨e,he,read⟩ := List.mem_filterMap.mp (List.mem_of_getElem? row)
  cases e with
  | shared => cases read
  | object =>
    cases read
    obtain ⟨before,after,split⟩ := List.append_of_mem he
    obtain ⟨_,_,_,eq,_⟩ := ((h.history.groups _ _ _ _ _ split).2 n).mp mem
    change b.comdats = [] at groups
    simp [groups] at eq

private theorem resolved {o : Options} {xs : List Input} {r : Resolved}
    {s : Option Scripted.Source} (ok : resolve o xs = .ok (r,s))
    (gnu : o.lazy = false) (script : o.script = none) :
    Paired r.files r.dropped ∧ s = none := by
  obtain ⟨m,ok,_⟩ := resolve_attempt ok
  rw [attempt,gnu,ite_eq_right Bool.false_ne_true] at ok
  obtain ⟨c,_,h,eq,_⟩ := Resolved.run_chooses ok
  unfold asking at eq
  rw [Request.multiple_finish,Request.multiple_collect] at eq
  obtain ⟨_,noted,_⟩ := (request o).collect_noted c
  have clear : Paired ((request o).collect c).files ((request o).collect c).dropped := by
    rw [noted.same.1,noted.same.2.1]
    exact history h
  have no : (request o).source = none := script
  change Paired (r,s).1.files (r,s).1.dropped ∧ (r,s).2 = none
  rw [eq]
  unfold SystemLink.Request.finish
  dsimp only
  rw [no]
  exact ⟨clear,rfl⟩

private theorem adjust {o : Options} {r t : Resolved}
    (ok : r.adjust o = .ok t) (defs : o.definitions = [])
    (h : Paired r.files r.dropped) : Paired t.files t.dropped := by
  unfold Resolved.adjust at ok
  obtain ⟨_,all,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  rw [defs] at all
  cases all
  cases ok
  exact h

private theorem localize {o : Options} {r t : Resolved}
    (ok : r.localize o = .ok t) (h : Paired r.files r.dropped) :
    Paired t.files t.dropped := by
  unfold Resolved.localize at ok
  dsimp only at ok
  split at ok
  · cases ok; exact h
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    exact h
  · cases ok; exact h

private theorem push {files : Array ObjectFile} {drops : Array (HashSet Nat)}
    (h : Paired files drops) (x : ObjectFile) : Paired (files.push x) (drops.push {}) := by
  refine ⟨by simp [h.1],?_⟩
  intro f a d file lost
  simp only [Array.getElem?_push,← h.1] at file lost
  split at lost
  · cases lost; simp
  · rename_i ne
    rw [ite_eq_right ne] at file
    exact h.2 f a d file lost

/-- COMMON storage extends both arrays in lockstep with an empty loss set. -/
private theorem allocate {r : Resolved} (h : Paired r.files r.dropped) :
    Paired (Linkage.allocate r).files (Linkage.allocate r).dropped := by
  unfold Linkage.allocate
  simp only [Id.run_bind]
  split
  · exact h
  · exact push h _

private theorem x86 {o : Options} (machine : o.machine = .x86) (l : Linkage) :
    Thunk.add o l = l := by
  unfold Thunk.add
  rw [machine]
  rfl

private theorem settled {o : Options} {xs : List Input} {fate : Fate}
    {idx : Std.HashMap String Nat} (ok : settleNames o xs = .ok (fate,idx))
    (machine : o.machine = .x86) (gnu : o.lazy = false) (script : o.script = none)
    (defs : o.definitions = []) :
    Paired fate.link.source.files fate.link.source.dropped := by
  unfold settleNames at ok
  obtain ⟨⟨r,s⟩,run,ok⟩ := bind_ok.mp ok
  obtain ⟨first,rfl⟩ := resolved run gnu script
  dsimp only at ok
  obtain ⟨_,adjusted,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨t,last,ok⟩ := bind_ok.mp ok
  cases ok
  have mid := adjust (o := {o with script := none, interp := o.loader r}) adjusted defs first
  have clean : Paired t.files t.dropped := localize last mid
  change Paired (Thunk.add {o with script := none, interp := o.loader r} (Linkage.make t)).source.files
    (Thunk.add {o with script := none, interp := o.loader r} (Linkage.make t)).source.dropped
  rw [x86 (o := {o with script := none, interp := o.loader r}) machine]
  exact allocate clean

theorem undroppedAt {o : Options} {xs : List Input} {named : List Nat} {p : Selection}
    (ok : Chosen.choose o xs named = .ok p) (machine : o.machine = .x86)
    (gnu : o.lazy = false) (script : o.script = none) (defs : o.definitions = [])
    (libs : p.link.source.libraries = #[]) (f n : Nat) (groups : p.link.source.files[f]!.comdats = [])
    (place : Live.Place p.link.source f n) :
    p.link.source.dropped[f]!.contains n = false := by
  have pair : Paired p.link.source.files p.link.source.dropped := by
    unfold Chosen.choose at ok
    obtain ⟨⟨_,_⟩,start,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨_,_⟩,trim,ok⟩ := bind_ok.mp ok
    cases ok
    have h := settled start machine gnu script defs
    obtain ⟨_,_,same⟩ := trim_exact trim
    rcases same.source with ⟨_,_,eq⟩ | ⟨rfl | ⟨first,one,eq⟩,_⟩
    · dsimp only; rw [eq]; exact h
    · exact h
    · have alone := (Trimmed.same (.inr ⟨first,one,eq⟩)).2.2.2.1.symm.trans libs
      dsimp only
      rw [eq,Fate.lent_alone alone]
      exact h
  have hf := place.1
  have hd := hf
  rw [pair.1] at hd
  rw [getElem!_pos p.link.source.files f hf] at groups
  have absent := pair.2 f _ _ (Array.getElem?_eq_getElem hf) (Array.getElem?_eq_getElem hd)
    groups n
  rw [getElem!_pos p.link.source.dropped f hd]
  exact Bool.eq_false_iff.mpr fun yes => absent (HashSet.mem_iff_contains.mpr yes)

theorem undropped {o : Options} {xs : List Input} {named : List Nat} {p : Selection}
    (ok : Chosen.choose o xs named = .ok p) (machine : o.machine = .x86)
    (gnu : o.lazy = false) (script : o.script = none) (defs : o.definitions = [])
    (libs : p.link.source.libraries = #[]) (groups : ∀ file ∈ p.link.source.files, file.comdats = []) (f n : Nat)
    (place : Live.Place p.link.source f n) :
    p.link.source.dropped[f]!.contains n = false := by
  apply undroppedAt ok machine gnu script defs libs f n _ place
  rw [getElem!_pos p.link.source.files f place.1]
  exact groups _ (Array.getElem_mem _)

#print axioms undropped
end LinkReference.Equivalence.DriverRegularKeep
