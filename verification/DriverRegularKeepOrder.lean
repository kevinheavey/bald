import DriverNoGrowthSelection

/-! Direct GNU inputs are singleton search groups. Track their order
through binding and exclude the one possible extra COMMON object by size. -/
namespace LinkReference.Equivalence.DriverRegularKeep
open SystemLink SystemLink.Meaning SystemLink.Stages
open CoreLink (bind_ok require_ok)

private theorem ordered {start last : Choosing} (out : Outlook) (us : List ObjectFile)
    (machine : start.machine = .x86)
    (ok : Choosing.search.run start ((us.map Input.object).map (Input.pools out)) = .ok last) :
    last.files.toList = start.files.toList ++ us := by
  induction us generalizing start with
  | nil =>
    cases ok
    simp
  | cons u us ih =>
    let m := Candidate.object u true (u.summary {})
    change Choosing.search.run start ([[[m]]] ++ (us.map Input.object).map (Input.pools out)) = _ at ok
    have wants : Choosing.search.wants start m = true := by
      simp [Choosing.search,Choosing.wants,m]
    rw [CoreLink.Search.run_append,CoreLink.Search.run_single,ite_eq_left wants] at ok
    obtain ⟨next,load,rest⟩ := bind_ok.mp ok
    change Choosing.load start (.object u true (u.summary {})) = .ok next at load
    dsimp only [Choosing.load,Choosing.split_exact,Choosing.release_exact] at load
    simp only [bind_ok,require_ok,pure,Except.pure,Except.ok.injEq] at load
    obtain ⟨_,same,tidy,run,_,_,_,_,rfl⟩ := load
    have x86 := (eq_of_beq same).trans machine
    have unchanged : Tidy.run u = .ok u := by unfold Tidy.run; simp only [x86]; rfl
    obtain rfl := Except.ok.inj (run.symm.trans unchanged)
    rw [ih (by exact machine) rest]
    simp

theorem chosenFiles {q : SystemLink.Request} {us : List ObjectFile} {c : Choosing}
    (ok : q.choose (us.map Input.object) = .ok c) (machine : q.machine = .x86) :
    c.files = us.toArray := by
  have plain : ∀ x ∈ us.map Input.object, x.names = [] := by
    intro x mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    rfl
  simp only [SystemLink.Request.choose_plain plain,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨start,init,t,_,last,run,rfl⟩ := ok
  obtain ⟨history,_,same⟩ := SystemLink.Request.begin_history init
  have files := ordered (start := {start with table := t}) q.supplied us (same.trans machine) run
  rw [(Choosing.arrange_same last).2.1]
  change last.files.toList = start.files.toList ++ us at files
  rw [history.files] at files
  simpa using congrArg List.toArray (show last.files.toList = us from files)

private theorem resolvedFiles {o : Options} {us : List ObjectFile} {r : Resolved}
    {s : Option Scripted.Source} (ok : resolve o (supplied o (us.map Input.object)) = .ok (r,s))
    (machine : o.machine = .x86) (gnu : o.lazy = false) (script : o.script = none) :
    r.files = us.toArray ∧ s = none := by
  obtain ⟨m,ok,_⟩ := resolve_attempt ok
  simp only [supplied,machine,ite_false,attempt,gnu,Bool.false_eq_true,
    Resolved.run,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨c,choice,eq⟩ := ok
  unfold asking at eq
  rw [Request.multiple_finish,Request.multiple_collect] at eq
  obtain ⟨_,noted,_⟩ := (request o).collect_noted c
  have no : (request o).source = none := script
  change (r,s).1.files = us.toArray ∧ (r,s).2 = none
  rw [← eq]
  unfold SystemLink.Request.finish
  dsimp only
  rw [no]
  exact ⟨noted.same.1.trans (chosenFiles choice machine),rfl⟩

private theorem adjustFiles {o : Options} {r t : Resolved}
    (ok : r.adjust o = .ok t) (defs : o.definitions = []) : t.files = r.files := by
  unfold Resolved.adjust at ok
  obtain ⟨_,all,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  rw [defs] at all
  cases all
  cases ok
  rfl

private theorem stored (r : Resolved) (size : (Linkage.allocate r).files.size = r.files.size) :
    (Linkage.allocate r).files = r.files := by
  unfold Linkage.allocate at size ⊢
  simp only [Id.run_bind] at size ⊢
  split <;> simp_all

theorem directFiles {o : Options} {us : List ObjectFile} {named : List Nat} {p : Selection}
    (ok : Chosen.choose o (us.map Input.object) named = .ok p)
    (machine : o.machine = .x86) (gnu : o.lazy = false)
    (script : o.script = none) (defs : o.definitions = [])
    (size : p.link.source.files.size = us.length) : p.link.source.files = us.toArray := by
  unfold Chosen.choose at ok
  obtain ⟨⟨first,index⟩,start,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨_,_⟩,trimmed,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨_,_,same⟩ := trim_exact trimmed
  dsimp only at size ⊢
  rw [same.files] at size ⊢
  unfold settleNames at start
  obtain ⟨⟨r,s⟩,run,start⟩ := bind_ok.mp start
  obtain ⟨files,rfl⟩ := resolvedFiles run machine gnu script
  dsimp only at start
  obtain ⟨_,adj,start⟩ := bind_ok.mp start
  obtain ⟨_,_,start⟩ := bind_ok.mp start
  obtain ⟨t,loc,start⟩ := bind_ok.mp start
  cases start
  have names : t.files = us.toArray :=
    (Resolved.localize_same loc).1.trans ((adjustFiles adj defs).trans files)
  have skip : ∀ l, Thunk.add {o with script := none, interp := o.loader r} l = l := by
    intro l
    unfold Thunk.add
    simp only [machine]
    rfl
  change (Thunk.add {o with script := none, interp := o.loader r} (Linkage.make t)).source.files.size = _ at size
  change (Thunk.add {o with script := none, interp := o.loader r} (Linkage.make t)).source.files = _
  rw [skip,Linkage.make_source] at size ⊢
  exact (stored t (by rw [size,names,List.size_toArray])).trans names

#print axioms directFiles
end LinkReference.Equivalence.DriverRegularKeep
