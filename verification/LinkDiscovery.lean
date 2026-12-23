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

/-- An event must give the first eligible request and provider under
the active archive policy. The owner is the actual object making
that request, even if other selected files use the same name. -/
inductive Justifies (name : Names) (mode : ArchiveMode) :
    List Object → List Object → List Object → List Event → Prop
  | stop {live pool} : Settled mode live pool → Justifies name mode live pool live []
  | step {live pool d obj result rest} :
      First (Eligible mode live) (probes mode live pool) (d,obj) →
      Justifies name mode (live ++ [obj]) (remainder mode pool obj) result rest →
      Justifies name mode live pool result (⟨name d.owner,name obj,d.ref.key⟩ :: rest)

theorem Justifies.count {name mode live pool result events}
    (h : Justifies name mode live pool result events) :
    result.length = live.length + events.length := by
  induction h with
  | stop => simp
  | step _ _ ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

def explain (name : Names) (mode : ArchiveMode) : Nat → List Object → List Object → List Event
  | 0, _, _ => []
  | n+1, live, pool =>
    match choose mode live pool with
    | none => []
    | some (d,obj) =>
      ⟨name d.owner,name obj,d.ref.key⟩ :: explain name mode n (live ++ [obj]) (remainder mode pool obj)

theorem justify (name : Names) (mode : ArchiveMode) (n : Nat) (live pool : List Object)
    (fuel : pool.length ≤ n) :
    Justifies name mode live pool (drain mode n live pool) (explain name mode n live pool) := by
  induction n generalizing live pool with
  | zero =>
    have empty : pool = [] := by simpa using fuel
    exact .stop (by simp [Settled,empty])
  | succ n ih =>
    rw [drain,explain,LinkResolve.next]
    cases demand : choose mode live pool with
    | none => exact .stop ((done_iff _ _ _).mp demand)
    | some p =>
      obtain ⟨d,obj⟩ := p
      have first := (choose_iff ..).mp demand
      refine .step first (ih _ _ ?_)
      rw [(remainder_perm ..).length_eq,List.length_erase_of_mem (Pull.member (mode := mode) (live := live) ⟨d,first⟩)]
      omega

def visible (i : Input) (name : Names) (live : List Object) :=
  ((i.regular ++ i.archive).filter (fun o => live.contains o)).map name

def accept (i : Input) (name : Names) (r : Report) : Bool :=
  r.files == visible i name (select i) &&
    decide (r.causes.Perm (explain name i.mode i.archive.length i.regular i.archive))

structure Explained (i : Input) (name : Names) (r : Report) : Prop where
  exactFiles : r.files = visible i name (select i)
  trace : i.extraction (select i)
  closed : Closed (select i) (i.regular ++ i.archive)
  causes : ∃ es, r.causes.Perm es ∧ Justifies name i.mode i.regular i.archive (select i) es

theorem accept_sound {i : Input} {name : Names} {r : Report}
    (ok : accept i name r = true) : Explained i name r := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1,(select_exact _ _).mp rfl,select_closed i,_,ok.2,justify name _ _ _ _ (Nat.le_refl _)⟩

/-- The private build records the ordered list at the extraction callback,
before diagnostics reorder records. File ordinals count all regular files
and all archive members, including unselected members. -/
def ordinal (i : Input) : Names := fun o => toString ((i.regular ++ i.archive).idxOf o)

def chronology (i : Input) (es : List Event) : Bool :=
  decide ((i.regular ++ i.archive).Nodup ∧
    es = explain (ordinal i) i.mode i.archive.length i.regular i.archive)

theorem chronology_sound {i : Input} {es : List Event} (ok : chronology i es) :
    (i.regular ++ i.archive).Nodup ∧
    Justifies (ordinal i) i.mode i.regular i.archive (select i) es ∧
    (select i).length = i.regular.length + es.length := by
  unfold chronology at ok
  obtain ⟨distinct,rfl⟩ := of_decide_eq_true ok
  have proof := justify (ordinal i) i.mode i.archive.length i.regular i.archive (Nat.le_refl _)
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
    let label ← m.label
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
