import LinkSnapshot
import LinkResolveArchive

/-! Bald's trace lists live inputs in file order. The why-extract report
can list a dependent member before its own referrer. Recover demand order
without assuming either diagnostic is an execution log. -/
namespace LinkDiscovery
open LinkObjects LinkResolve Relr.Elf

structure Event where
  referrer : String
  member : String
  symbol : Nat
  deriving DecidableEq

structure Report where
  files : List String
  causes : List Event

abbrev Names := Object → String

/-- Each reported cause identifies the first eligible reference, the
first file making that reference and the first provider left in the pool.
No extra event is allowed once the pending demands are exhausted. -/
inductive Justifies (name : Names) :
    List Object → List Object → List Object → List Event → Prop
  | stop {live pool} : Closed live pool → Justifies name live pool live []
  | step {live pool src r obj result rest} :
      First (Eligible live pool) (live.flatMap Object.refs) r →
      First (fun o => r ∈ o.refs) live src →
      First (Provides r.key) pool obj →
      Justifies name (live ++ [obj]) (pool.erase obj) result rest →
      Justifies name live pool result (⟨name src,name obj,r.key⟩ :: rest)

theorem Justifies.count {name live pool result events}
    (h : Justifies name live pool result events) :
    result.length = live.length + events.length := by
  induction h with
  | stop => simp
  | step _ _ _ _ ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

def explain (name : Names) : Nat → List Object → List Object → List Event
  | 0, _, _ => []
  | n+1, live, pool =>
    match request live pool with
    | none => []
    | some r =>
      match pool.find? (provides r.key), live.find? (fun o => o.refs.contains r) with
      | some obj, some src =>
        ⟨name src,name obj,r.key⟩ :: explain name n (live ++ [obj]) (pool.erase obj)
      | _, _ => []

private theorem first_of_find {α : Type} {p : α → Bool} {P : α → Prop}
    (hp : ∀ a, p a = true ↔ P a) {xs : List α} {x : α} (h : xs.find? p = some x) :
    First P xs x := by
  simpa only [List.find?_eq_some_iff_append, First, hp, Bool.not_eq_true', ← Bool.not_eq_true, hp] using h

theorem justify (name : Names) (n : Nat) (live pool : List Object) (fuel : pool.length ≤ n) :
    Justifies name live pool (drain n live pool) (explain name n live pool) := by
  induction n generalizing live pool with
  | zero =>
    have empty : pool = [] := by simpa using fuel
    exact .stop (by simp [Closed, Supplied, empty])
  | succ n ih =>
    rw [drain, explain]
    cases demand : request live pool with
    | none =>
      have done : LinkResolve.next live pool = none := by simp [LinkResolve.next,demand]
      rw [done]
      exact .stop ((stop_iff _ _).mp done)
    | some r =>
      have first := first_of_find (pending_iff live pool) demand
      obtain ⟨_,before,after,seq,_⟩ := first
      have member : r ∈ live.flatMap Object.refs := by simp [seq]
      obtain ⟨source,mem,has⟩ := List.mem_flatMap.mp member
      cases owner : live.find? (fun o => o.refs.contains r) with
      | none => exact False.elim ((List.find?_eq_none.mp owner source mem) (by simpa using has))
      | some src =>
        cases provider : pool.find? (provides r.key) with
        | none =>
          have done : LinkResolve.next live pool = none := by simp [LinkResolve.next,demand,provider]
          simp only [done,provider]
          exact .stop ((stop_iff _ _).mp done)
        | some obj =>
          have step : LinkResolve.next live pool = some obj := by simp [LinkResolve.next,demand,provider]
          simp only [step,provider,owner]
          refine .step (first_of_find (pending_iff live pool) demand)
            (first_of_find (P := fun o : Object => r ∈ o.refs) (by simp) owner)
            (first_of_find (provides_iff r.key) provider) (ih _ _ ?_)
          rw [List.length_erase_of_mem ((next_iff _ _ _).mp step).member]
          omega

def visible (i : Input) (name : Names) (live : List Object) :=
  ((i.regular ++ i.archive).filter (fun o => live.contains o)).map name

def accept (i : Input) (name : Names) (r : Report) : Bool :=
  r.files == visible i name (select i) &&
    decide (r.causes.Perm (explain name i.archive.length i.regular i.archive))

structure Explained (i : Input) (name : Names) (r : Report) : Prop where
  exactFiles : r.files = visible i name (select i)
  trace : Trace i.regular i.archive (select i)
  closed : Closed (select i) (i.regular ++ i.archive)
  causes : ∃ es, r.causes.Perm es ∧ Justifies name i.regular i.archive (select i) es

theorem accept_sound {i : Input} {name : Names} {r : Report}
    (ok : accept i name r = true) : Explained i name r := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1,(select_exact _ _).mp rfl,select_closed i,_,ok.2,justify name _ _ _ (Nat.le_refl _)⟩

/-- The private build records the ordered list at the extraction callback,
before diagnostics reorder records. File ordinals count all regular files
and all archive members, including unselected members. -/
def ordinal (i : Input) : Names := fun o => toString ((i.regular ++ i.archive).idxOf o)

def chronology (i : Input) (es : List Event) : Bool :=
  decide ((i.regular ++ i.archive).Nodup ∧
    es = explain (ordinal i) i.archive.length i.regular i.archive)

theorem chronology_sound {i : Input} {es : List Event} (ok : chronology i es) :
    (i.regular ++ i.archive).Nodup ∧
    Justifies (ordinal i) i.regular i.archive (select i) es ∧
    (select i).length = i.regular.length + es.length := by
  unfold chronology at ok
  obtain ⟨distinct,rfl⟩ := of_decide_eq_true ok
  have proof := justify (ordinal i) i.archive.length i.regular i.archive (Nat.le_refl _)
  exact ⟨distinct,proof,proof.count⟩

-- Names are recovered from the same bytes that supplied the ordered
-- members. Reject ambiguous labels instead of identifying by path alone.
def catalog (v : Invocation) (cmd : LinkConfig.Command) (i : Input) : ResultOf Names := do
  let some path := cmd.archive | throw "missing archive"
  need (cmd.regular.length == i.regular.length) "unexpected synthetic or missing object"
  let b ← v.file path
  let (_,ms) ← Ar.read b cmd.regular.length
  need (ms.map Ar.Member.object == i.archive) "archive objects differ"
  let mut labels := []
  for m in ms do
    let raw := (b.extract m.offset (m.offset+16)).toList.takeWhile (· != 47)
    let label := String.ofList (raw.map (fun c => Char.ofNat c.toNat))
    need (label.toList.all (fun c => c.isAlphanum || ['.', '_', '-'].contains c))
      "ambiguous member label"
    labels := s!"{path}({label})" :: labels
  let objects := i.regular ++ i.archive
  let names := cmd.regular ++ labels.reverse
  need (objects.length == names.length && decide objects.Nodup && decide names.Nodup)
    "ambiguous discovery record"
  let rows := objects.zip names
  return fun o => (rows.lookup o).getD ""

def Verified (v : Invocation) (r : Report) (j : Job) : Prop :=
  ∃ cmd i name, LinkConfig.parse v.args = .ok cmd ∧ v.inputs cmd = .ok i ∧
    i.read = .ok j ∧ catalog v cmd j.source.input = .ok name ∧ Explained j.source.input name r

/-- Return the same job for checking the observed executable. -/
def audit (v : Invocation) (r : Report) : ResultOf {j : Job // Verified v r j} := do
  match parsed : LinkConfig.parse v.args with
  | .error e => throw e
  | .ok cmd =>
    match read : v.inputs cmd with
    | .error e => throw e
    | .ok i =>
      match decoded : i.read with
      | .error e => throw e
      | .ok j =>
        match named : catalog v cmd j.source.input with
        | .error e => throw e
        | .ok name =>
          if ok : accept j.source.input name r then
            return ⟨j,cmd,i,name,parsed,read,decoded,named,accept_sound ok⟩
          throw "archive report mismatch"

/-- Each traced or historical file checked against this job implements
the same selected source, even if a patch chose a different placement. -/
def Image (v : Invocation) (r : Report) (file : ByteArray) (j : Job) : Prop :=
  Verified v r j ∧
  (select j.source.input).length = j.source.input.regular.length + r.causes.length ∧
  ∃ o, LinkObjects.audit j [] file = .ok o ∧ LinkPlan.Correct j.source o ∧
    ∀ other b, LinkObjects.audit j [] b = .ok other →
      LinkPlan.observations o = LinkPlan.observations other

def image (v : Invocation) (r : Report) (file : ByteArray) :
    ResultOf {j : Job // Image v r file j} := do
  let j ← audit v r
  match checked : LinkObjects.audit j.val [] file with
  | .error e => throw e
  | .ok o =>
    return ⟨j.val, j.property, by
      obtain ⟨_,_,_,_,_,_,_,explained⟩ := j.property
      obtain ⟨_,perm,justified⟩ := explained.causes
      rw [perm.length_eq]
      exact justified.count,
      o, checked, (audited checked).2.2.2,
      fun _ _ ok => LinkPlan.equivalent (audited checked).2.2.2 (audited ok).2.2.2⟩

private def lines (s : String) : ResultOf (List String) := do
  need (s.endsWith "\n") "truncated archive report"
  return (s.splitOn "\n").dropLast

def parse (trace why : String) : ResultOf Report := do
  let files ← lines trace
  let "reference\textracted\tsymbol" :: rows ← lines why | throw "bad why-extract header"
  let events ← rows.mapM fun row => do
    let [src,obj,sym] := row.splitOn "\t" | throw "bad why-extract event"
    need (!src.isEmpty && !obj.isEmpty && !sym.isEmpty) "empty why-extract field"
    return Event.mk src obj (key (sym.toUTF8.toList.map UInt8.toNat))
  return ⟨files, events⟩

end LinkDiscovery
