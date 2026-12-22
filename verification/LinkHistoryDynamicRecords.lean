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

def check (s : Project) (record : Record) : Except String (Checked s record) := do
  match read : record.command.request with
  | .error msg => throw msg
  | .ok r =>
    if current : Current s record.command r then
      if files : Captured s record.command r record.raw then
        for k in casesToCheck do
          if route : record.route = k.route then
            if trace : record.log = driver record.command r k then
              let e : Sample := ⟨r,record.role,k,events k,record.outcome⟩
              return ⟨e,read,current,files,route,trace,rfl,rfl,(← verify s e).down⟩
        throw "unrecognized dynamic call sequence"
      throw "dynamic input bytes differ from driver snapshots"
    throw "stale input DSO or runtime snapshot"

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
