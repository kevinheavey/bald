import DynRustProvider

/-! Link the closure calls. The executable version uses checked graphs,
and the text version reads each call from the specified crate's MIR. -/
namespace Relr.Dynamic.Rust.Nested
open Select

abbrev Source := Option (String → String)

def call (src : Source) (b : Body α) (m : Machine α σ) (n : Nat) (s : σ) :=
  match src with
  | none => run b m n s
  | some f => execute m b.dict (f b.file) b.signature n s

def Valid (src : Source) (b : Body α) :=
  ∀ f, src = some f → b.valid (f b.file)

theorem checked {src : Source} {b : Body α} (h : Valid src b)
    (m : Machine α σ) (n : Nat) (s : σ) : call src b m n s = run b m n s := by
  cases src with
  | none => rfl
  | some f => exact raw (h f rfl) m n s

structure Program (src : Source) : Prop where
  versions : Valid src VersionOp.body
  keys : Valid src KeyOp.body
  resolve : Valid src ResolveOp.body
  typed : Valid src TypedOp.body
  reference : Valid src RefOp.body
  scan : Valid src RefsOp.body
  policy : Valid src PolicyOp.body
  member : Valid src MemberOp.body
  gone : Valid src GoneOp.body
  kind : Valid src KindOp.body
  identities : Valid src IdentityOp.body
  prior : Valid src PriorOp.body
  retain : Valid src RetainOp.body
  «meta» : Valid src MetaOp.body

theorem compiled : Program none := by constructor <;> intro _ h <;> contradiction

variable {src : Source}

def versioned (f : Source) (d : Library) (n : NameBytes) :=
  (projected VerState.sym (call f VersionOp.body (versionMachine d n) 14 {})).join

def lookup (f : Source) (d : Library) (n : NameBytes) :=
  let m : Machine KeyOp (Option Export) := linear fun
    | .lookup,_ => d.defs.lookup n
    | .fallback,s => s.orElse (fun _ => versioned f d n)
    | .nop,s => s
  (projected id (call f KeyOp.body m 3 none)).join

theorem definitionCall (p : Program src) (d : Library) (n : NameBytes) :
    lookup src d n = definition d n := by
  have v : versioned src d n = defaultKey d n := by
    rw [versioned,checked p.versions,version]
    rfl
  simp only [lookup,v,checked p.keys]
  change (projected id (run KeyOp.body (keyMachine d n) 3 none)).join = _
  rw [key]
  rfl

def hit (f : Source) (n : NameBytes) (d : Library) :=
  let m : Machine ResolveOp (Option (Library × Export)) := linear fun
    | .definition,_ => (lookup f d n).map (d,·)
    | _,s => s
  (projected id (call f ResolveOp.body m 6 none)).join

theorem hitCall (p : Program src) (n : NameBytes) (d : Library) :
    hit src n d = (definition d n).map (d,·) := by
  simp only [hit,definitionCall p,checked p.resolve]
  change (projected id (run ResolveOp.body (resolveMachine d n) 6 none)).join = _
  rw [candidate]
  rfl

def typed (f : Source) (k : Nat) :=
  (projected id (call f TypedOp.body (typedMachine k) 1 false)).getD false

def ref (f : Source) (q : Query) (r : Ref) :=
  let m := refMachine r.needed (r.name == q.name) r.kind
  let linked := {m with apply := fun op s => match op with
    | .typed => some (s.1,s.2.filter (typed f))
    | _ => m.apply op s}
  (projected Prod.snd (call f RefOp.body linked 7 (false,none))).join

theorem refCall (p : Program src) (q : Query) (r : Ref) :
    ref src q r = refResult r q := by
  have ht : typed src = fun k => k != 0 := by
    funext k
    rw [typed,checked p.typed,typedKind]
    rfl
  simp only [ref,ht,checked p.reference]
  generalize hm : refMachine r.needed (r.name == q.name) r.kind = m
  have eq : (fun op s => match op with
    | RefOp.typed => some (Prod.fst s, (Prod.snd s).filter (· != 0))
    | _ => m.apply op s) = m.apply := by
    funext op s
    subst m
    cases op <;> rfl
  rw [eq,← hm]
  change (projected Prod.snd (run RefOp.body _ 7 (false,none))).join = _
  rw [reference]
  rfl

def scan (f : Source) (q : Query) (d : Library) :=
  let m : Machine RefsOp (Option Nat) := linear fun
    | .find,_ => d.refs.findSome? (ref f q)
    | _,s => s
  (projected id (call f RefsOp.body m 6 none)).join

theorem scanCall (p : Program src) (q : Query) (d : Library) :
    scan src q d = (d.refs.find? fun r => Select.Mir.accept r.needed (r.name == q.name)
        r.kind).map Ref.kind := by
  have he : ref src q = fun r => refResult r q := funext (refCall p q)
  simp only [scan,he,checked p.scan]
  change (projected id (run RefsOp.body (scanMachine d q) 6 none)).join = _
  rw [refs]
  rfl

def prepare (f : Source) (ds : List Library) (q : Query) : Fields :=
  let enabled := (projected id (call f PolicyOp.body (policyMachine q.lld) 1 false)).getD false
  ⟨q.lld,q.strong,q.original,ds.map Library.id,ds.findSome? (hit f q.name),q.undefType,
    ((ds.filter (fun _ => enabled)).findSome? (scan f q)).getD q.undefType⟩

theorem prepared (p : Program src) (ds : List Library) (q : Query) :
    prepare src ds q = fields ds q := by
  unfold prepare
  rw [checked p.policy,policy,funext (hitCall p q.name),funext (scanCall p q)]
  rfl

def install (f : Source) (seen : NameBytes → Option Nat) (d : Library) (k : NameBytes) :=
  let m : Machine IdentityOp (Option Nat) := linear fun
    | .entry,_ => seen d.soname
    | .insert,s => some (s.getD d.id)
    | _,s => s
  if d.soname == k then (projected id (call f IdentityOp.body m 5 none)).join else seen k

theorem installed (p : Program src) (pre : List Library) (d : Library) :
    install src (cached pre) d = cached (pre ++ [d]) := by
  rw [← cache]
  funext k
  unfold install insert
  dsimp only
  rw [checked p.identities]
  by_cases h : d.soname = k
  · subst k
    rw [show (d.soname == d.soname) = true by simp]
    rfl
  · simp [h]

def table (f : Source) (ds : List Library) := ds.foldl (install f) (fun _ => none)

theorem identities (p : Program src) (ds : List Library) : table src ds = cached ds := by
  have walk (xs pre : List Library) :
      xs.foldl (install src) (cached pre) = cached (pre ++ xs) := by
    induction xs generalizing pre with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons,installed p,ih]; simp
  exact walk ds []

def seenBefore (f : Source) (ds : List Library) (a b : Library) :=
  let m : Machine PriorOp Bool := linear fun
    | .same,_ => table f ds a.soname == table f ds b.soname
    | _,s => s
  (projected id (call f PriorOp.body m 4 false)).getD false

theorem priorCall (p : Program src) (ds : List Library) :
    seenBefore src ds = same ds := by
  funext a b
  simp only [seenBefore,identities p,checked p.prior]
  rfl

def load (f : Source) (ds : List Library) :=
  let m := retainMachine ds
  let linked := {m with apply := fun op s => match op with
    | .any => s.head.map fun x => {s with bit := s.kept.any (fun a => seenBefore f ds a x)}
    | _ => m.apply op s}
  call f RetainOp.body linked (3+(12*ds.length+3)) ⟨[],[],none,false⟩

theorem loaded (p : Program src) (ds : List Library) (ids : (ds.map Library.id).Nodup) :
    load src ds = .stopped ⟨[],retained ds,none,false⟩ := by
  have h : (fun op (s : Cursor) => match op with
    | RetainOp.any => s.head.map fun x => {s with bit := s.kept.any (fun a => same ds a x)}
    | _ => (retainMachine ds).apply op s) = (retainMachine ds).apply := by
    funext op s
    cases op <;> rfl
  simp only [load,checked p.retain,priorCall p,h]
  exact retention ds ids

def kept (f : Source) (ids : List Nat) (i : Nat) :=
  (projected id (call f MemberOp.body (memberMachine ids i) 2 false)).getD false

def gone (f : Source) (ids : List Nat) (i : Nat) :=
  (projected id (call f GoneOp.body (goneMachine ids i) 2 false)).getD false

def convert (f : Source) (k : Nat) :=
  (projected Prod.snd (call f KindOp.body (kindMachine k) 3 (false,0))).getD 0

def linked (f : Source) (a : Fields) : Machine MetaOp Locals :=
  {machine a with apply := fun op s => match op with
    | .contains => some {s with branch := (s.provider.any (kept f a.ids)).toNat}
    | .removed => some {s with branch := (s.provider.any (gone f a.ids)).toNat}
    | .convert => some {s with kind := (s.chosen.map fun x => convert f x.2.kind).getD 0}
    | _ => (machine a).apply op s}

theorem linked_eq (p : Program src) (a : Fields) : linked src a = machine a := by
  have k : kept src a.ids = a.ids.contains := by
    funext i
    rw [kept,checked p.member,(membership a.ids i).1]
    rfl
  have g : gone src a.ids = fun i => !a.ids.contains i := by
    funext i
    rw [gone,checked p.gone,(membership a.ids i).2]
    rfl
  have t : convert src = Select.Mir.importType := by
    funext i
    rw [convert,checked p.kind,kind]
    rfl
  unfold linked
  rw [k,g,t]
  dsimp only [machine]
  congr 1
  funext op s
  cases op <;> rfl

def select (f : Source) (ds : List Library) (q : Query) : Option Meta := do
  let .stopped cursor := load f ds | none
  let m := linked f (prepare f cursor.kept q)
  let .stopped values := call f MetaOp.body m 20 {} | none
  values.result

theorem selected (p : Program src) (ds : List Library) (ids : (ds.map Library.id).Nodup)
    (q : Query) : select src ds q = some (metadata (retained ds) q) := by
  unfold select
  rw [loaded p ds ids]
  dsimp only
  rw [prepared p,linked_eq p,checked p.meta,control]
  rfl

end Relr.Dynamic.Rust.Nested
