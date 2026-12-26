import SystemLinkSelectProofs

/-! Specialize the reference GNU search to direct objects. The table still
has a slot for the linker script even when there are no assignments. -/
namespace LinkReference.Equivalence.DriverDirectChoose
open SystemLink
open CoreLink (bind_ok)
open CoreLink.Search (settle round exhaust sweep count)

set_option maxHeartbeats 1000000

def load (c : Choosing) (f : ObjectFile) : Result Choosing :=
  c.load (.object f true (f.summary {}))

private theorem singleton (c : Choosing) (f : ObjectFile) :
    Choosing.search.settle c [[.object f true (f.summary {})]] =
      (load c f).map (fun t => (t,[[]])) := by
  let x := Candidate.object f true (f.summary {})
  have wanted : Choosing.search.wants c x = true := by
    simp [Choosing.search,Choosing.wants,x]
  change settle _ c [[x]] = (Choosing.search.load c x).map _
  rw [settle,round,exhaust,sweep,ite_eq_left wanted]
  cases Choosing.search.load c x with
  | error => rfl
  | ok t =>
    simp only [sweep,List.reverse_nil,List.length_nil,List.length_cons,Nat.lt_add_one,
      ite_true,round]
    rw [exhaust]
    simp only [sweep,List.reverse_nil,Nat.lt_irrefl,ite_false]
    rw [ite_eq_left (by simp [count]),settle,round,exhaust]
    simp [sweep,round,Except.map]

private theorem run (q : Request) (fs : List ObjectFile) (c : Choosing) :
    Choosing.search.run c ((fs.map Input.object).map (Input.pools q.supplied)) =
      fs.foldlM load c := by
  induction fs generalizing c with
  | nil => rfl
  | cons f fs ih =>
    simp only [CoreLink.Search.run,List.map_cons,Input.pools,List.foldlM_cons,singleton]
    cases load c f with
    | error => rfl
    | ok d => exact ih d

private theorem step {c t : Choosing} {f : ObjectFile} (machine : c.machine = .x86)
    (ok : load c f = .ok t) :
    t.machine = .x86 ∧ t.files = c.files.push f ∧ t.libraries = c.libraries := by
  unfold load Choosing.load at ok
  obtain ⟨_,check,ok⟩ := bind_ok.mp ok
  obtain ⟨file,tidy,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  have m := (beq_iff_eq.mp (CoreLink.require_ok.mp check)).trans machine
  unfold Tidy.run at tidy
  simp only [m] at tidy
  cases Except.ok.inj tidy
  exact ⟨machine,rfl,rfl⟩

private theorem appended {c t : Choosing} {fs : List ObjectFile} (machine : c.machine = .x86)
    (ok : fs.foldlM load c = .ok t) :
    t.files.toList = c.files.toList ++ fs ∧ t.libraries = c.libraries := by
  induction fs generalizing c with
  | nil => cases ok; simp
  | cons f fs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨d,first,rest⟩ := bind_ok.mp ok
    obtain ⟨m,files,libs⟩ := step machine first
    obtain ⟨tail,same⟩ := ih m rest
    exact ⟨by simp [tail,files],same.trans libs⟩

private def initial (q : Request) : Choosing :=
  {machine := q.machine, multiple := q.multiple, strictest := q.lld,
   order := #[.script], table := {files := #["linker script"]}}

/-- No archive passes or library reordering. A failed machine check or
symbol merge still stops the fold with its original error. -/
def objects (q : Request) (fs : List ObjectFile) : Result Choosing := do
  let c := initial q
  let table ← c.table.need (q.roots.map fun name => ⟨name,0,true,true⟩)
  fs.foldlM load {c with table}

variable {q : Request} {fs : List ObjectFile} {c : Choosing}

theorem ordered (x86 : q.machine = .x86) (ok : objects q fs = .ok c) :
    c.files.toList = fs ∧ c.libraries = #[] := by
  unfold objects at ok
  obtain ⟨_,_,rest⟩ := bind_ok.mp ok
  exact appended (fs := fs) (c := {initial q with table := _}) x86 rest

theorem search (x86 : q.machine = .x86) (plain : q.source = none) (fs : List ObjectFile) :
    q.choose (fs.map Input.object) = objects q fs := by
  rw [Request.choose_plain (by simp [Input.names])]
  simp only [run]
  have roots : q.needs = q.roots.map (fun name => ⟨name,0,true,true⟩) := by
    simp [Request.needs,Request.wanted,plain]
  have start : q.begin_ = .ok (initial q) := by
    unfold Request.begin_
    rw [q.assigned_none plain]
    rfl
  rw [start,roots]
  unfold objects
  simp only [Except.bind,Bind.bind]
  cases (initial q).table.need (q.roots.map fun name => ⟨name,0,true,true⟩) with
  | error => rfl
  | ok tab =>
    dsimp only
    cases ok : fs.foldlM load {initial q with table := tab} with
    | error => rfl
    | ok t =>
      have libs := (appended (c := {initial q with table := tab}) x86 ok).2
      change t.libraries = #[] at libs
      change (Except.ok t.arrange : Result _) = Except.ok t
      simp [Choosing.arrange,Choosing.places,libs]

#print axioms search
#print axioms ordered
end LinkReference.Equivalence.DriverDirectChoose
