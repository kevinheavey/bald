import DynLifecycle

/-! Dependency cycles, overlapping groups and callback reentry. -/
namespace Relr.Dynamic.Lifetime
open Elf Lifecycle Dependencies

def back (graph : List Node) (dep parent : NameBytes) : Bool :=
  match graph.find? (fun n => n.soname == dep) with
  | none => false
  | some d =>
    match discover d (graph.erase d) with
    | .error _ => false
    | .ok ns => ns.contains parent

def BackEdge (graph : List Node) (dep parent : NameBytes) : Prop :=
  ∃ d ∈ graph, d.soname = dep ∧ Reach d (graph.erase d) parent

theorem back_sound {graph : List Node} {dep parent : NameBytes}
    (h : back graph dep parent) : BackEdge graph dep parent := by
  unfold back at h
  split at h
  · contradiction
  · rename_i d hd
    split at h
    · contradiction
    · rename_i ns got
      exact ⟨d,List.mem_of_find?_eq_some hd,(by simpa using List.find?_some hd),
        ((discover_sound got).exact _).mp (by simpa using h)⟩

def eligible (graph : List Node) (done : Names) (i : Item) :=
  i.node.needed.all fun d => done.contains d || back graph d i.node.soname

def arrange (graph : List Node) : Nat → List NameBytes → List Item → Option (List Item)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel+1, done, a::as => do
    let q := a::as
    let o ← q.find? (eligible graph done)
    let more ← arrange graph fuel (o.node.soname :: done) (q.erase o)
    return o::more

def PrecedesOrCycle (graph : List Node) (done : List NameBytes) (os : List Item) : Prop :=
  ∀ pre o post, os = pre ++ o :: post →
    ∀ name ∈ o.node.needed, (name ∈ done ∨ BackEdge graph name o.node.soname) ∨
      ∃ dep ∈ pre, dep.node.soname = name

theorem arrange_exact {graph : List Node} {fuel : Nat} {done : List NameBytes} {pending os : List Item}
    (ok : arrange graph fuel done pending = some os) :
    os.Perm pending ∧ PrecedesOrCycle graph done os := by
  induction fuel generalizing done pending os with
  | zero =>
    cases pending with
    | nil => cases ok; exact ⟨.nil,by simp [PrecedesOrCycle]⟩
    | cons => cases ok
  | succ fuel ih =>
    cases pending with
    | nil => cases ok; exact ⟨.nil,by simp [PrecedesOrCycle]⟩
    | cons a as =>
      rw [arrange] at ok
      cases hit : (a::as).find? (eligible graph done) with
      | none => rw [hit] at ok; cases ok
      | some x =>
        simp only [hit, Option.bind_eq_bind, Option.some_bind] at ok
        cases tail : arrange graph fuel (x.node.soname :: done) ((a::as).erase x) with
        | none => rw [tail] at ok; cases ok
        | some xs =>
          rw [tail] at ok
          cases ok
          obtain ⟨perm,earlier⟩ := ih tail
          refine ⟨(perm.cons x).trans (List.perm_cons_erase (List.mem_of_find?_eq_some hit)).symm,?_⟩
          intro pre y post eq n hn
          cases pre with
          | nil =>
            cases eq
            have h := List.find?_some hit
            simp only [eligible,List.all_eq_true] at h
            apply Or.inl
            rcases Bool.or_eq_true _ _ |>.mp (h n hn) with seen | cycle
            · exact .inl (by simpa using seen)
            · exact .inr (back_sound cycle)
          | cons z zs =>
            obtain ⟨rfl,e⟩ := List.cons.inj eq
            rcases earlier zs y post e n hn with (h|cycle)|⟨dep,mem,same⟩
            · rcases List.mem_cons.mp h with h|h
              · exact .inr ⟨x,by simp,h.symm⟩
              · exact .inl (.inl h)
            · exact .inl (.inr cycle)
            · exact .inr ⟨dep,List.mem_cons_of_mem _ mem,same⟩

private theorem bound {α β : Type} {p : Except String α}
    {k : α → Except String β} {y : β}
    (ok : (p >>= k) = .ok y) : ∃ x, p = .ok x ∧ k x = .ok y := by
  cases p with
  | error => cases ok
  | ok x => exact ⟨x,rfl,ok⟩

variable {root : Source} {libs : List Source} {dw : Bool}

private theorem mapped {p : Program root libs dw} {startup : Bool} {objs : List Dso} {xs : List Item}
    (ok : objs.mapM (Lifecycle.decode p startup) = .ok xs) :
    xs.map (fun i => i.node.soname) = objs.map (fun o => o.node.soname) ∧
    ∀ i ∈ xs, ∃ o ∈ objs, Lifecycle.decode p startup o = .ok i := by
  induction objs generalizing xs with
  | nil => cases ok; simp
  | cons o os ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,rest⟩ := bound ok
    obtain ⟨ys,tail,e⟩ := bound rest
    cases e
    obtain ⟨labels,each⟩ := ih tail
    constructor
    · unfold Lifecycle.decode at first
      obtain ⟨h,_,f⟩ := bound first
      obtain ⟨_,_,f⟩ := bound f
      obtain ⟨_,_,f⟩ := bound f
      cases f
      rw [List.map_cons,List.map_cons,labels]
      rfl
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hy
      · exact ⟨o,by simp,first⟩
      · obtain ⟨u,hu,eq⟩ := each _ hy
        exact ⟨u,List.mem_cons_of_mem _ hu,eq⟩

private theorem need_ok {b : Bool} {why : String} {x : Unit} (h : need b why = .ok x) : b := by
  cases b
  · cases h
  · rfl

def graphOf (p : Program root libs dw) :=
  (p.main :: p.files).map (selectedNode p.rewrites)

def plan (p : Program root libs dw) : Except String (List Item) := do
  let xs ← p.objects.mapM (Lifecycle.decode p false)
  let some os := arrange (graphOf p) xs.length [] xs.reverse | throw "blocked dependency"
  return os

theorem plan_exact {p : Program root libs dw} {os : List Item}
    (ok : plan p = .ok os) :
    (os.map (fun i => i.node.soname)).Perm p.order ∧
    (os.map (fun i => i.node.soname)).Nodup ∧ PrecedesOrCycle (graphOf p) [] os ∧
    (∀ k, k ∈ os.map (fun i => i.node.soname) ↔
      Reach (selectedNode p.rewrites p.main) (p.files.map (selectedNode p.rewrites)) k) ∧
    ∀ i ∈ os, FromImage p false i := by
  unfold plan at ok
  obtain ⟨xs,hx,rest⟩ := bound ok
  split at rest
  · rename_i os sorted
    cases rest
    obtain ⟨perm,prior⟩ := arrange_exact sorted
    have pm := perm.trans (List.reverse_perm _)
    obtain ⟨labels,each⟩ := mapped hx
    obtain ⟨disc,names,_⟩ := program_sound p
    have result := pm.map (fun i => i.node.soname)
    rw [labels,names] at result
    refine ⟨result,result.nodup_iff.mpr disc.unique,prior,fun k => result.mem_iff.trans (disc.exact k),?_⟩
    intro i hi
    obtain ⟨o,ho,read⟩ := each _ (pm.mem_iff.mp hi)
    unfold Lifecycle.decode at read
    obtain ⟨h,got,rest⟩ := bound read
    obtain ⟨_,pre,rest⟩ := bound rest
    obtain ⟨_,exec,rest⟩ := bound rest
    cases rest
    refine ⟨o,ho,rfl,got,?_,?_,(p.loaded_sound ho).1⟩
    · simpa using need_ok pre
    · simpa [List.all_eq_true,List.any_eq_true] using need_ok exec
  · cases rest

abbrev Catalog := NameBytes → Option (List Item)

def retained (c : Catalog) (handles : Names) (k : NameBytes) : Bool :=
  handles.any fun h => (c h).any fun os => os.any fun i => i.node.soname == k

def Held (c : Catalog) (handles : Names) (k : NameBytes) : Prop :=
  ∃ h ∈ handles, ∃ os, c h = some os ∧ ∃ i ∈ os, i.node.soname = k

theorem retained_exact {c : Catalog} {hs : Names} {k : NameBytes} :
    retained c hs k ↔ Held c hs k := by
  simp only [retained,Held,List.any_eq_true]
  apply exists_congr
  intro h
  apply and_congr_right
  intro _
  cases c h <;> simp [List.any_eq_true]

inductive Op where
  | acquire (k : NameBytes)
  | release (k : NameBytes)
  | resume

inductive Job where
  | start (i : Item)
  | stop (i : Item)
  | call (a : Nat)
  | finish (owner : NameBytes)
  | yield
  deriving DecidableEq, Repr

structure State where
  handles : Names := []
  active : Names := []
  pending : List Job := []
  finalized : Names := []
  deriving DecidableEq, Repr

inductive Event where
  | silent
  | started (i : Item)
  | stopped (i : Item)
  | called (a : Nat)
  | returned
  deriving DecidableEq, Repr

/-- A recursive open can initialize another member of a dying cycle.
Finalization of a member already visited in this batch remains complete. -/
def remainingFini (s : State) (i : Item) :=
  if i.node.soname ∈ s.finalized then [] else i.hooks.fini

/-- Mark the object before entering its first hook. Resume a suspended
frame only after work pushed by a nested acquisition or release. -/
def dispatch (c : Catalog) (s : State) : Option (State × Event) :=
  match s.pending with
  | [] => none
  | .finish _ :: rest => some ({s with pending := rest, finalized := []}, .silent)
  | .yield :: rest => some ({s with pending := rest}, .returned)
  | .call a :: rest => some ({s with pending := rest}, .called a)
  | .start i :: rest =>
    let k := i.node.soname
    if retained c s.handles k && !s.active.contains k then
      some ({s with active := k :: s.active, pending := i.hooks.init.map Job.call ++ rest},
        .started i)
    else some ({s with pending := rest}, .silent)
  | .stop i :: rest =>
    let k := i.node.soname
    if !retained c s.handles k && s.active.contains k then
      some ({s with
        active := s.active.erase k
        pending := (remainingFini s i).map Job.call ++ rest
        finalized := k :: s.finalized},
        .stopped i)
    else some ({s with pending := rest}, .silent)

def defer (jobs : List Job) : List Job → List Job
  | [] => jobs
  | .finish k :: rest => jobs ++ .finish k :: rest
  | j :: rest => j :: defer jobs rest

/-- During close, the explicit root is first inside its own cycle.
Use the last discovered cyclic member to break the remaining tie. -/
def closeOrder (k : NameBytes) (os : List Item) : List Item :=
  match os.reverse with
  | [] => []
  | first :: rest =>
    let graph := os.map Item.node
    match rest.reverse.find? (fun i => first.node.soname == k && back graph i.node.soname k) with
    | none => first :: rest
    | some x => first :: x :: rest.erase x

theorem closeOrder_exact (k : NameBytes) (os : List Item) :
    (closeOrder k os).Perm os.reverse := by
  unfold closeOrder
  cases os.reverse
  · exact List.Perm.refl _
  · simp only
    split
    · exact List.Perm.refl _
    · rename_i x hit
      exact (List.perm_cons_erase (List.mem_reverse.mp (List.mem_of_find?_eq_some hit))).symm.cons _

/-- During destruction, a recursive close returns immediately and the
outer close drains the newly unreferenced objects after its current batch. -/
def teardown (c : Catalog) (k : NameBytes) (hs : Names) (os : List Item) (pending : List Job) :=
  let jobs := ((closeOrder k os).filter fun i => !retained c hs i.node.soname).map Job.stop
  if pending.any (fun j => match j with | .finish _ => true | _ => false) then Job.yield :: defer jobs pending
  else jobs ++ Job.finish k :: Job.yield :: pending

/-- An existing direct handle already has an initialization request.
A reopen of the group being destroyed cannot run its own initializer
inside its finalizer. Recheck liveness at the end of that batch. -/
def setup (s : State) (k : NameBytes) (os : List Item) :=
  if k ∈ s.handles then Job.yield :: s.pending
  else if Job.finish k ∈ s.pending then Job.yield :: defer (os.map Job.start) s.pending
  else os.map Job.start ++ Job.yield :: s.pending

def step (c : Catalog) (s : State) : Op → Option (State × Event)
  | .acquire k => do
    let os ← c k
    return ({s with handles := k :: s.handles, pending := setup s k os}, .silent)
  | .release k => do
    if k ∉ s.handles then none else
      let os ← c k
      let hs := s.handles.erase k
      return ({s with handles := hs, pending := teardown c k hs os s.pending}, .silent)
  | .resume => dispatch c s

def Delta (s t : State) : Op → Prop
  | .acquire k => t.handles = k :: s.handles
  | .release k => k ∈ s.handles ∧ t.handles = s.handles.erase k
  | .resume => t.handles = s.handles

def Guard (c : Catalog) (s t : State) : Event → Prop
  | .returned => t.active = s.active ∧ s.pending = .yield :: t.pending
  | .silent => t.active = s.active
  | .called a => t.active = s.active ∧ s.pending = .call a :: t.pending
  | .started i =>
    Held c s.handles i.node.soname ∧ i.node.soname ∉ s.active ∧
    t.active = i.node.soname :: s.active ∧
    ∃ tail, s.pending = .start i :: tail ∧ t.pending = i.hooks.init.map Job.call ++ tail
  | .stopped i =>
    ¬Held c s.handles i.node.soname ∧ i.node.soname ∈ s.active ∧
    t.active = s.active.erase i.node.soname ∧
    t.finalized = i.node.soname :: s.finalized ∧
    ∃ tail, s.pending = .stop i :: tail ∧ t.pending = (remainingFini s i).map Job.call ++ tail

theorem step_safe {c : Catalog} {s t : State} {op : Op} {e : Event}
    (unique : s.active.Nodup) (ok : step c s op = some (t,e)) :
    t.active.Nodup ∧ Delta s t op ∧ Guard c s t e := by
  cases op with
  | acquire k =>
    cases h : c k <;> simp [step,h] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨unique,rfl,rfl⟩
  | release k =>
    by_cases hk : k ∈ s.handles
    · cases h : c k <;> simp [step,h,hk] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨unique,⟨hk,rfl⟩,rfl⟩
    · simp [step,hk] at ok
  | resume =>
    rw [step] at ok
    unfold dispatch at ok
    split at ok
    · contradiction
    · cases ok
      exact ⟨unique,rfl,rfl⟩
    · cases ok
      exact ⟨unique,rfl,rfl,by assumption⟩
    · cases ok
      exact ⟨unique,rfl,rfl,by assumption⟩
    · rename_i i tail heq
      simp only at ok
      split at ok
      · rename_i test
        simp [retained_exact] at test
        cases ok
        exact ⟨List.nodup_cons.mpr ⟨test.2,unique⟩,rfl,test.1,test.2,rfl,tail,heq,rfl⟩
      · cases ok
        exact ⟨unique,rfl,rfl⟩
    · rename_i i tail heq
      simp only at ok
      split at ok
      · rename_i test
        simp [retained_exact] at test
        cases ok
        exact ⟨unique.erase _,rfl,(fun h => by have := retained_exact.mpr h; simp [test.1] at this),
          test.2,rfl,rfl,tail,heq,rfl⟩
      · cases ok
        exact ⟨unique,rfl,rfl⟩

def run (c : Catalog) : State → List Op → Option (State × List Event)
  | s, [] => some (s,[])
  | s, op :: ops => do
    let (t,e) ← step c s op
    let (u,es) ← run c t ops
    return (u,e :: es)

inductive Safe (c : Catalog) : State → List Op → State → List Event → Prop
  | done (s) : Safe c s [] s []
  | next {s t u op ops e es} : Delta s t op → Guard c s t e → t.active.Nodup →
      Safe c t ops u es → Safe c s (op::ops) u (e::es)

theorem history_safe {c : Catalog} {s u : State} {ops : List Op} {es : List Event}
    (unique : s.active.Nodup) (ok : run c s ops = some (u,es)) :
    Safe c s ops u es ∧ u.active.Nodup := by
  induction ops generalizing s es with
  | nil => cases ok; exact ⟨.done _,unique⟩
  | cons op ops ih =>
    cases h : step c s op with
    | none => simp [run,h] at ok
    | some result =>
      obtain ⟨t,e⟩ := result
      cases r : run c t ops with
      | none => simp [run,h,r] at ok
      | some result =>
        obtain ⟨v,tail⟩ := result
        simp [run,h,r] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨nodup,delta,guard⟩ := step_safe unique h
        obtain ⟨safe,last⟩ := ih nodup r
        exact ⟨.next delta guard nodup safe,last⟩


/-- Every gap between reachability and the initialization ledger must
have a corresponding request in a pending frame. -/
def Waiting (action : Item → Job) (k : NameBytes) (js : List Job) : Prop :=
  ∃ i, i.node.soname = k ∧ action i ∈ js

def Synced (c : Catalog) (s : State) : Prop :=
  ∀ k, (Held c s.handles k → k ∈ s.active ∨ Waiting Job.start k s.pending) ∧
    (k ∈ s.active → Held c s.handles k ∨ Waiting Job.stop k s.pending)

private theorem waiting_more {f : Item → Job} {k : NameBytes} {js next : List Job}
    (sub : js ⊆ next) (old : Waiting f k js) : Waiting f k next := by
  obtain ⟨i,eq,m⟩ := old
  exact ⟨i,eq,sub m⟩

private theorem mem_defer {j : Job} {jobs pending : List Job} :
    j ∈ defer jobs pending ↔ j ∈ jobs ∨ j ∈ pending := by
  induction pending with
  | nil => simp [defer]
  | cons x xs ih =>
    cases x <;> simp [defer,ih,or_assoc,or_comm,or_left_comm]

private theorem setup_includes (s : State) (k : NameBytes) (os : List Item) :
    s.pending ⊆ setup s k os ∧
    (k ∉ s.handles → os.map Job.start ⊆ setup s k os) := by
  unfold setup
  split
  · exact ⟨fun _ h => List.mem_cons_of_mem _ h,fun h => absurd (by assumption) h⟩
  · split
    · exact ⟨fun _ h => List.mem_cons_of_mem _ (mem_defer.mpr (.inr h)),
        fun _ _ h => List.mem_cons_of_mem _ (mem_defer.mpr (.inl h))⟩
    · exact ⟨fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h),
        fun _ _ h => List.mem_append_left _ h⟩

private theorem teardown_includes (c : Catalog) (k : NameBytes) (hs : Names)
    (os : List Item) (js : List Job) :
    js ⊆ teardown c k hs os js ∧
    ∀ i ∈ os, ¬Held c hs i.node.soname → Job.stop i ∈ teardown c k hs os js := by
  let jobs := ((closeOrder k os).filter fun i => !retained c hs i.node.soname).map Job.stop
  have includes : js ⊆ teardown c k hs os js ∧ jobs ⊆ teardown c k hs os js := by
    unfold teardown
    simp only
    split
    · exact ⟨fun _ h => List.mem_cons_of_mem _ (mem_defer.mpr (.inr h)),
        fun _ h => List.mem_cons_of_mem _ (mem_defer.mpr (.inl h))⟩
    · exact ⟨fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
        fun _ h => List.mem_append_left _ h⟩
  refine ⟨includes.1,fun i hi free => includes.2 (List.mem_map_of_mem _ ?_)⟩
  exact List.mem_filter.mpr ⟨(closeOrder_exact k os).mem_iff.mpr (List.mem_reverse.mpr hi),
    by simpa using (fun test => free (retained_exact.mp test))⟩

private theorem acquire_synced {c : Catalog} {s : State} {h : NameBytes} {os : List Item}
    (inv : Synced c s) (got : c h = some os) :
    Synced c {s with handles := h :: s.handles, pending := setup s h os} := by
  obtain ⟨old,new⟩ := setup_includes s h os
  intro k
  have more : Held c s.handles k → Held c (h::s.handles) k := by
    rintro ⟨x,hx,rest⟩
    exact ⟨x,List.mem_cons_of_mem _ hx,rest⟩
  constructor
  · rintro ⟨x,hx,ys,read,i,hi,eq⟩
    have already (present : x ∈ s.handles) :=
      ((inv k).1 ⟨x,present,ys,read,i,hi,eq⟩).imp_right (waiting_more old)
    by_cases yes : x ∈ s.handles
    · exact already yes
    · obtain rfl := (List.mem_cons.mp hx).resolve_right yes
      obtain rfl := Option.some.inj (got.symm.trans read)
      exact .inr ⟨i,eq,new yes (List.mem_map_of_mem _ hi)⟩
  · exact fun hk => ((inv k).2 hk).imp more (waiting_more old)

private theorem release_synced {c : Catalog} {s : State} {h : NameBytes} {os : List Item}
    (inv : Synced c s) (got : c h = some os) :
    Synced c {s with
      handles := s.handles.erase h,
      pending := teardown c h (s.handles.erase h) os s.pending} := by
  obtain ⟨old,new⟩ := teardown_includes c h (s.handles.erase h) os s.pending
  intro k
  constructor
  · rintro ⟨x,hx,rest⟩
    exact ((inv k).1 ⟨x,List.mem_of_mem_erase hx,rest⟩).imp_right (waiting_more old)
  · intro active
    by_cases held : Held c (s.handles.erase h) k
    · exact .inl held
    apply Or.inr
    rcases (inv k).2 active with ⟨x,hx,ys,read,i,hi,eq⟩|wait
    · by_cases same : x = h
      · subst x
        obtain rfl := Option.some.inj (got.symm.trans read)
        exact ⟨i,eq,new i hi (by rwa [eq])⟩
      · exact absurd ⟨x,(List.mem_erase_of_ne same).mpr hx,ys,read,i,hi,eq⟩ held
    · exact waiting_more old wait

private theorem dispatch_synced {c : Catalog} {s t : State} {e : Event}
    (unique : s.active.Nodup) (inv : Synced c s) (ok : dispatch c s = some (t,e)) :
    Synced c t := by
  intro k
  obtain ⟨on,off⟩ := inv k
  unfold dispatch at ok
  split at ok
  · contradiction
  · rename_i _ _ eq
    cases ok
    simpa [eq,Waiting] using And.intro on off
  · rename_i _ eq
    cases ok
    simpa [eq,Waiting] using And.intro on off
  · rename_i _ _ eq
    cases ok
    simpa [eq,Waiting] using And.intro on off
  · rename_i i rest eq
    rw [eq] at on off
    have keep : ∀ j, Waiting Job.stop j (.start i :: rest) → Waiting Job.stop j rest := by
      simp [Waiting]
    simp only at ok
    split at ok
    · rename_i test
      cases ok
      simp [retained_exact] at test
      constructor
      · intro live
        rcases on live with active|⟨y,hy,m⟩
        · exact .inl (List.mem_cons_of_mem _ active)
        rcases List.mem_cons.mp m with head | tail
        · cases head
          exact .inl (List.mem_cons.mpr (.inl hy.symm))
        · exact .inr ⟨y,hy,List.mem_append_right _ tail⟩
      · intro active
        rcases List.mem_cons.mp active with same | was
        · subst k
          exact .inl test.1
        · exact (off was).imp_right fun h =>
            waiting_more (fun _ m => List.mem_append_right _ m) (keep k h)
    · rename_i skip
      cases ok
      constructor
      · intro live
        rcases on live with active|⟨y,hy,m⟩
        · exact .inl active
        rcases List.mem_cons.mp m with head | tail
        · cases head
          subst k
          exact .inl (by simpa [retained_exact.mpr live] using skip)
        · exact .inr ⟨y,hy,tail⟩
      · exact fun active => (off active).imp_right (keep k)
  · rename_i i rest eq
    rw [eq] at on off
    have keep : ∀ j, Waiting Job.start j (.stop i :: rest) → Waiting Job.start j rest := by
      simp [Waiting]
    simp only at ok
    split at ok
    · rename_i test
      cases ok
      simp at test
      have gone : ¬ Held c s.handles i.node.soname := by
        intro live
        have := retained_exact.mpr live
        simp [test.1] at this
      constructor
      · intro live
        have diff : k ≠ i.node.soname := fun h => gone (h ▸ live)
        exact (on live).imp (List.mem_erase_of_ne diff).mpr fun h =>
          waiting_more (fun _ m => List.mem_append_right _ m) (keep k h)
      · intro active
        rcases off (List.mem_of_mem_erase active) with live|⟨y,hy,m⟩
        · exact .inl live
        rcases List.mem_cons.mp m with head | tail
        · cases head
          subst k
          exact absurd active (unique.not_mem_erase)
        · exact .inr ⟨y,hy,List.mem_append_right _ tail⟩
    · rename_i skip
      cases ok
      constructor
      · exact fun live => (on live).imp_right (keep k)
      · intro active
        rcases off active with live|⟨y,hy,m⟩
        · exact .inl live
        rcases List.mem_cons.mp m with head | tail
        · cases head
          subst k
          change _ ∈ s.active at active
          exact .inl (retained_exact.mp (by simpa [active] using skip))
        · exact .inr ⟨y,hy,tail⟩

theorem step_synced {c : Catalog} {s t : State} {op : Op} {e : Event}
    (unique : s.active.Nodup) (inv : Synced c s) (ok : step c s op = some (t,e)) :
    Synced c t := by
  cases op with
  | acquire k =>
    cases h : c k <;> simp [step,h] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact acquire_synced inv h
  | release k =>
    by_cases hk : k ∈ s.handles
    · cases h : c k <;> simp [step,h,hk] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact release_synced inv h
    · simp [step,hk] at ok
  | resume => exact dispatch_synced unique inv ok

theorem history_synced {c : Catalog} {s u : State} {ops : List Op} {es : List Event}
    (unique : s.active.Nodup) (inv : Synced c s) (ok : run c s ops = some (u,es)) :
    Synced c u := by
  induction ops generalizing s es with
  | nil => cases ok; exact inv
  | cons op ops ih =>
    cases h : step c s op with
    | none => simp [run,h] at ok
    | some result =>
      obtain ⟨t,e⟩ := result
      cases r : run c t ops with
      | none => simp [run,h,r] at ok
      | some result =>
        obtain ⟨v,tail⟩ := result
        simp [run,h,r] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact ih (step_safe unique h).1 (step_synced unique inv h) r

/-- This applies to arbitrary finite interleavings, including calls inside
other callbacks. Once the queue drains, every retained object is active
and every active object has a witness among the surviving handles. -/
theorem quiescent_exact {c : Catalog} {u : State} {ops : List Op} {es : List Event}
    (ok : run c {} ops = some (u,es)) (empty : u.pending = []) :
    u.active.Nodup ∧ ∀ k, k ∈ u.active ↔ Held c u.handles k := by
  have inv := history_synced (by simp) (by simp [Synced,Held]) ok
  refine ⟨(history_safe (by simp) ok).2,fun k => ?_⟩
  have endState := inv k
  simp [empty,Waiting] at endState
  exact ⟨endState.2,endState.1⟩


/-- Remaining dispatches if every not-yet-tested hook list is needed. -/
def work : List Job → Nat
  | [] => 0
  | .start i :: rest => work rest + i.hooks.init.length + 1
  | .stop i :: rest => work rest + i.hooks.fini.length + 1
  | _ :: rest => work rest + 1

private theorem work_calls (xs : List Nat) (rest : List Job) :
    work (xs.map Job.call ++ rest) = work rest + xs.length := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp [work,ih,Nat.add_assoc]

theorem progress (c : Catalog) (s : State) (live : s.pending ≠ []) :
    ∃ t e, step c s .resume = some (t,e) ∧ work t.pending < work s.pending := by
  cases h : s.pending with
  | nil => contradiction
  | cons j js =>
    cases j <;> simp only [step,dispatch,h] <;>
      first | split <;> exact ⟨_,_,rfl,by simp [work,work_calls,remainingFini] <;> (try split) <;> (try simp) <;> omega⟩
            | exact ⟨_,_,rfl,by simp [work]⟩

/-- No further calls into the loader are required for progress. -/
theorem drains (c : Catalog) (s : State) :
    ∃ n ≤ work s.pending, ∃ t es,
      run c s (List.replicate n Op.resume) = some (t,es) ∧ t.pending = [] := by
  suffices ∀ fuel, work s.pending ≤ fuel → ∃ n ≤ work s.pending, ∃ t es,
      run c s (List.replicate n Op.resume) = some (t,es) ∧ t.pending = [] from
    this _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing s with
  | zero =>
    intro bound
    by_cases empty : s.pending = []
    · exact ⟨0,Nat.zero_le _,s,[],rfl,empty⟩
    obtain ⟨t,e,_,lt⟩ := progress c s empty
    omega
  | succ fuel ih =>
    intro bound
    by_cases empty : s.pending = []
    · exact ⟨0,Nat.zero_le _,s,[],rfl,empty⟩
    obtain ⟨t,e,h,lt⟩ := progress c s empty
    obtain ⟨n,le,u,es,done,finish⟩ := ih t (by omega)
    exact ⟨n+1,by omega,u,e::es,by simp [List.replicate_succ,run,h,done],finish⟩

end Relr.Dynamic.Lifetime

namespace Relr.Dynamic.Lifetime.Retention

/-- A per-DSO exit stack and one destructor stack per thread. -/
inductive Target where
  | unload (owner : NameBytes)
  | thread (tid : Nat)
  deriving DecidableEq, Repr

structure Registration where
  target : Target
  owner : NameBytes
  callback : Nat
  deriving DecidableEq, Repr

abbrev Stack := List Registration

def register (pending chronological : Stack) :=
  chronological.foldl (fun stack r => r :: stack) pending

def unwind (which : Target) (pending : Stack) : List Nat × Stack :=
  ((pending.filter fun r => r.target == which).map Registration.callback,
    pending.filter fun r => r.target != which)

private theorem pushed (pending chronological : Stack) :
    register pending chronological = chronological.reverse ++ pending := by
  induction chronological generalizing pending with
  | nil => rfl
  | cons r rs ih =>
    change register (r :: pending) rs = _
    rw [ih]
    simp

/-- Pop matching entries in reverse registration order. Pending handlers
belonging to other threads or DSOs keep their relative order. -/
theorem unwind_exact (pending chronological : Stack) (which : Target) :
    unwind which (register pending chronological) =
      (((chronological.reverse.filter fun r => r.target == which).map Registration.callback) ++
        (unwind which pending).1,
        (chronological.reverse.filter fun r => r.target != which) ++ (unwind which pending).2) ∧
    (unwind which (unwind which pending).2).1 = [] := by
  rw [pushed]
  constructor
  · simp [unwind]
  · simp [unwind,List.filter_filter,Function.comp_def]

def pins (sticky : List NameBytes) (pending : Stack) :=
  sticky ++ pending.filterMap fun r =>
    match r.target with
    | .thread _ => some r.owner
    | .unload _ => none

def Reserved (protectedKeys : List NameBytes) (s : State) : Prop :=
  ∀ k, protectedKeys.count k ≤ s.handles.count k

def protectedStep (protectedKeys : List NameBytes) (c : Catalog) (s : State) (op : Op) :=
  match op with
  | .release k =>
    if protectedKeys.count k < s.handles.count k then step c s (.release k) else none
  | other => step c s other

/-- A user close cannot consume a reference reserved by the loader. -/
theorem reserved_step {guards : List NameBytes} {c : Catalog} {s t : State}
    {op : Op} {e : Event} (unique : s.active.Nodup) (inv : Reserved guards s)
    (ok : protectedStep guards c s op = some (t,e)) : Reserved guards t := by
  intro k
  cases op with
  | acquire h =>
    have change := (step_safe (op := .acquire h) (c := c) unique ok).2.1
    rw [show t.handles = h :: s.handles from change,List.count_cons]
    exact Nat.le_trans (inv k) (Nat.le_add_right _ _)
  | release h =>
    rw [protectedStep] at ok
    split at ok
    · have change := (step_safe unique ok).2.1
      rw [change.2]
      by_cases same : k = h
      · subst k
        rw [List.count_erase_self]
        omega
      · rw [List.count_erase_of_ne same]
        exact inv k
    · contradiction
  | resume =>
    have change := (step_safe (op := .resume) (c := c) unique ok).2.1
    rw [show t.handles = s.handles from change]
    exact inv k

/-- The loader can represent a NODELETE mapping and each outstanding
per-thread reference by an extra handle. Its complete dependency closure
remains initialized even when no ordinary handle remains. -/
theorem pin_live {c : Catalog} {s : State} {ops : List Op} {es : List Event}
    {sticky : List NameBytes} {pending : Stack} {k : NameBytes}
    (ok : run c {} ops = some (s,es)) (quiet : s.pending = [])
    (kept : Reserved (pins sticky pending) s)
    (protectedBy : k ∈ sticky ∨ ∃ t a, Registration.mk (.thread t) k a ∈ pending)
    {os : List Lifecycle.Item} (plan : c k = some os) {i : Lifecycle.Item} (hi : i ∈ os) :
    i.node.soname ∈ s.active := by
  apply ((quiescent_exact ok quiet).2 _).mpr
  refine ⟨k,List.count_pos_iff_mem.mp (Nat.lt_of_lt_of_le ?_ (kept k)),os,plan,i,hi,rfl⟩
  apply List.count_pos_iff_mem.mpr
  rcases protectedBy with stickyKey|⟨t,a,registered⟩
  · exact List.mem_append_left _ stickyKey
  · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,registered,rfl⟩)

end Relr.Dynamic.Lifetime.Retention
