import LinkHistoryClientsFailure
import LinkHistoryDynamicDriver

/-! Re-run the loader, constructors and raw PIE against the *current* two
closures whenever any dependent path changes. The old recipe supplies
no expected status or constructor list. A valid edit can change both. -/
namespace LinkHistoryStartup
open LinkHistoryClients LinkDelta.Dynamic LinkReference.Dynamic
open LinkHistoryDynamic (Project)
open LinkReference.Dynamic.Compare
open LinkObjects (bind_read)

def recipe (r : Request) : Recipe Request :=
  ⟨r.dst,r.inputs.filterMap (fun x => match x with
    | .object _ => none
    | .library key _ => some key),r.runtime,r⟩

theorem keys (r : Request) : (recipe r).keys = LinkHistoryDynamic.keys r := rfl

private theorem sameReads {xs : List α} {f g : α → Except String β}
    (eq : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,eq _ List.mem_cons_self,
      ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))]

theorem selection (r : Request) (fs : Files) :
    r.select ((recipe r).scope fs) = r.select fs := by
  have unit : ∀ x ∈ r.inputs, x.read ((recipe r).scope fs) = x.read fs := by
    intro x mem
    cases x with
    | object => rfl
    | library i a =>
      have inside : i ∈ (recipe r).keys :=
        List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
      simp only [Input.read,readLibraryAt,Recipe.scope,inside,↓reduceIte]
  have runtime : ∀ i ∈ r.runtime, readLibraryAt ((recipe r).scope fs) i = readLibraryAt fs i := by
    intro i h
    have inside : i ∈ (recipe r).keys := List.mem_append_right _ h
    simp only [readLibraryAt,Recipe.scope,inside,↓reduceIte]
  unfold Request.select
  rw [sameReads unit,sameReads runtime]

theorem prepare (r : Request) (fs : Files) :
    r.job ((recipe r).scope fs) = r.job fs := by
  unfold Request.job
  rw [selection]

variable {j : Job} {b : ByteArray} {libs : List InputFile}

structure Execution (a : Scope.Agreement j b libs) where
  status : Nat
  trace : List Chain.Event
  called : trace.any Chain.Event.called
  left : Chain.observe a.left = .ok (trace,status)
  right : Chain.observe a.right = .ok (trace,status)

def execute (a : Scope.Agreement j b libs) : Except String (Execution a) := do
  match l : Chain.observe a.left, r : Chain.observe a.right with
  | .error msg,_ | _,.error msg => throw msg
  | .ok (xs,m),.ok (ys,n) =>
    if called : xs.any Chain.Event.called then
      if same : xs = ys then
        if eq : m = n then return ⟨m,xs,called,l,by rw [r,same,eq]⟩
        throw "different startup exit status"
      else throw (Chain.difference same)
    throw "expected an executed imported call"

def Execution.agreement {a : Scope.Agreement j b libs} (x : Execution a) :
    Chain.Agreement j b libs x.status := ⟨a,x.trace,x.called,x.left,x.right⟩

structure Checked (r : Request) (a b : ByteArray) (s : Project) where
  job : Job
  inputs : Selection.Inputs
  first : r.job s.reference = .ok job
  second : r.select s.native = .ok inputs
  pair : LinkHistoryDynamic.Agreement job b (inputs.direct ++ inputs.runtime) .scope
  file : a = pair.reference
  application : r.interp.isSome → Execution pair.toAgreement

def check (r : Request) (s : Project) (a b : ByteArray) : Except String (Checked r a b s) := do
  match l : r.job s.reference, n : r.select s.native with
  | .error msg,_ | _,.error msg => throw msg
  | .ok job,.ok inputs =>
    let pair ← LinkHistoryDynamic.compare job b (inputs.direct ++ inputs.runtime) .scope
    if eq : a.data = pair.reference.data then
      let file : a = pair.reference := congrArg ByteArray.mk eq
      if pie : r.interp.isSome then
        let ran ← execute pair.toAgreement
        return ⟨job,inputs,l,n,pair,file,fun _ => ran⟩
      else return ⟨job,inputs,l,n,pair,file,fun h => False.elim (pie h)⟩
    throw "installed reference differs from the executed ELF"

def policy : Policy Request where
  prepare c fs := (c.job.job fs).map Target.ordinary
  compare c s a b := do
    let _ ← check c.job s a b
    return ()

theorem edit (r : Request) : (recipe r).edit policy = r.edit := by
  unfold Recipe.edit Request.edit
  simp only [show (recipe r).dst = r.dst from rfl]
  congr 1
  funext fs
  change (r.job _).map _ = _
  rw [prepare]

structure Live (s : Directory Request) (r : Request) where
  a : ByteArray
  b : ByteArray
  left : s.files.reference r.dst = some a
  right : s.files.native r.dst = some b
  fresh : rebuild s.files.reference r.edit = .ok a
  checked : Checked r a b s.files

theorem live {s : Directory Request} {r : Request}
    (ok : Consistent policy s) (published : recipe r ∈ s.live) : Nonempty (Live s r) := by
  obtain ⟨a,b,left,right,fresh,checked⟩ := current ok published
  rw [edit] at fresh
  simp only [policy] at checked
  obtain ⟨x,_,_⟩ := bind_read checked
  exact ⟨⟨a,b,left,right,fresh,⟨x.job,x.inputs,by rw [← prepare]; exact x.first,
    by rw [← selection]; exact x.second,x.pair,x.file,x.application⟩⟩⟩

end LinkHistoryStartup
