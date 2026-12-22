import LinkHistoryDynamicDriver

namespace LinkHistoryDynamic
open LinkObjects.Observed (casesToCheck)

structure Record where
  command : Invocation
  route : String
  log : List String
  raw : List ByteArray
  role : Role
  outcome : Outcome

structure Checked (s : Project) (record : Record) where
  sample : Sample
  parsed : record.command.request = .ok sample.request
  current : Current s record.command sample.request
  files : Captured s record.command sample.request record.raw
  route : record.route = sample.kind.route
  events : record.log = driver record.command sample.request sample.kind
  role : sample.role = record.role
  outcome : sample.outcome = record.outcome
  proof : Verified s sample

/-- Identify the producer before accepting any bytes as its output.
Fast repair replay supplies only the predecessor and store plan. -/
structure Parsed (s : Project) (v : Invocation) (raw : List ByteArray)
    (route : String) (log : List String) where
  request : LinkDelta.Dynamic.Request
  kind : LinkObjects.Observed.Kind
  parsed : v.request = .ok request
  current : Current s v request
  files : Captured s v request raw
  producer : route = kind.route
  trace : log = driver v request kind

def identify (s : Project) (v : Invocation) (raw : List ByteArray) (route : String)
    (log : List String) : Except String (Parsed s v raw route log) := do
  match read : v.request with
  | .error msg => throw msg
  | .ok r =>
    if current : Current s v r then
      if files : Captured s v r raw then
        for k in casesToCheck do
          if same : route = k.route then
            if trace : log = driver v r k then
              return ⟨r,k,read,current,files,same,trace⟩
        throw "unrecognized dynamic call sequence"
      throw "dynamic input bytes differ from driver snapshots"
    throw "stale input DSO or runtime snapshot"

def check (s : Project) (record : Record) : Except String (Checked s record) := do
  let p ← identify s record.command record.raw record.route record.log
  let e : Sample := ⟨p.request,record.role,p.kind,events p.kind,record.outcome⟩
  return ⟨e,p.parsed,p.current,p.files,p.producer,p.trace,rfl,rfl,(← verify s e).down⟩

def recorded : Project → List Record → Except String Project
  | s, [] => .ok s
  | s, first :: rest => do
    let c ← check s first
    recorded (advance s c.sample) rest

inductive Transcript : Project → List Record → List Sample → Prop where
  | nil (s : Project) : Transcript s [] []
  | cons {s r rs es} (c : Checked s r) :
      check s r = .ok c → Transcript (advance s c.sample) rs es →
      Transcript s (r :: rs) (c.sample :: es)

/-- Both trees at this point are determined by the preceding records.
The input snapshots, argument list, role, call log and output being
compared all come from this particular record. -/
theorem every_record {orig final : Project} {pre post : List Record} {r : Record}
    (ok : recorded orig (pre ++ r :: post) = .ok final) :
    ∃ es, Transcript orig pre es ∧
      recorded orig pre = .ok (es.foldl advance orig) ∧
      ∃ c : Checked (es.foldl advance orig) r,
        check (es.foldl advance orig) r = .ok c ∧
        Compared (es.foldl advance orig) c.sample := by
  induction pre generalizing orig with
  | nil =>
    rw [List.nil_append,recorded] at ok
    obtain ⟨c,read,_⟩ := LinkObjects.bind_read ok
    exact ⟨[],.nil _,rfl,c,read,c.proof.compared⟩
  | cons x xs ih =>
    rw [List.cons_append,recorded] at ok
    obtain ⟨c,read,tail⟩ := LinkObjects.bind_read ok
    obtain ⟨es,done,eq,next⟩ := ih tail
    refine ⟨c.sample :: es,.cons c read done,?_,next⟩
    rw [recorded,read]
    exact eq

end LinkHistoryDynamic
