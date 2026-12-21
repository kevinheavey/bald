import LinkHistoryDynamicBindings
import LinkDeltaRequest
import LinkHistoryStores

/-! Two independent output trees. Each sees its own already linked DSOs,
including transitive dependencies. Reconstruct the Rust producer before
consulting the published file. A consumer with unchanged bytes still has
to agree in the *new* runtime scope. -/
namespace LinkHistoryDynamic
open LinkDelta.Dynamic LinkReference.Dynamic
open LinkObjects.Observed (Kind Plan Produced)
open Relr.Elf
open LinkObjects (bind_read)

structure Project where
  reference : Files
  native : Files

inductive Outcome where
  | published (plan : Plan) (file : ByteArray)
  | refused (before after : ByteArray)

structure Sample where
  request : Request
  role : Role
  kind : Kind
  calls : List String
  outcome : Outcome

def events (k : Kind) : List String :=
  k.probe ++ (if k.warm then [] else ["prepare ok",if k.success then "finish ok" else "finish err"]) ++
  (if k.success then ["link ok"] ++ (if k.warm then ["cached"] else []) ++
    ["dependencies","reports ok","publish ok","complete ok","commit ok"]
   else ["link err","rollback ok","abandon cold"])

def advance (s : Project) (e : Sample) : Project where
  reference := publish s.reference e.request.dst (incremental s.reference e.request.edit)
  native := match e.outcome with
    | .published _ b => install s.native e.request.dst b
    | .refused .. => s.native

structure Publication (s : Project) (r : Request) (role : Role) (k : Kind)
    (plan : Plan) (b : ByteArray) where
  job : Job
  selected : Selection.Inputs
  prepared : r.job s.reference = .ok job
  inputs : r.select s.native = .ok selected
  success : k.success
  produced : Produced (s.native r.dst) k plan b
  agree : Agreement job b (selected.direct ++ selected.runtime) role

inductive Verified (s : Project) : Sample → Prop where
  | publication {r role k calls plan b} :
      calls = events k → Publication s r role k plan b →
      Verified s ⟨r,role,k,calls,.published plan b⟩
  | refusal {r role k calls b msg} :
      calls = events k → k.success = false → s.native r.dst = some b →
      rebuild s.reference r.edit = .error msg →
      Verified s ⟨r,role,k,calls,.refused b b⟩

private theorem identical {x y : ByteArray} (same : x.data = y.data) : x = y :=
  congrArg ByteArray.mk same

private def verifyOutcome (s : Project) (r : Request) (role : Role) (k : Kind)
    (calls : List String) (trace : calls = events k) (outcome : Outcome) :
    Except String (PLift (Verified s ⟨r,role,k,calls,outcome⟩)) :=
    match outcome with
    | .published p b => do
      if success : k.success then
        match made : p.apply (s.native r.dst) k with
        | .error err => throw err
        | .ok candidate =>
          match prepared : r.job s.reference, inputs : r.select s.native with
          | .error err,_ | _,.error err => throw err
          | .ok j,.ok files =>
            let agreement ← compare j candidate (files.direct ++ files.runtime) role
            if same : candidate.data = b.data then
              return ⟨by
                rw [← identical same]
                exact .publication trace
                  ⟨j,files,prepared,inputs,success,LinkObjects.Observed.produced made,agreement⟩⟩
            throw "dynamic publication differs from repair plan"
      throw "unsuccessful producer published"
    | .refused before after => do
      if refused : k.success = false then
        if eq : before.data = after.data then
          if last : (s.native r.dst).map ByteArray.data = some before.data then
            match failed : rebuild s.reference r.edit with
            | .error msg =>
              return ⟨by
                rw [← identical eq]
                apply Verified.refusal trace refused _ failed
                cases old : s.native r.dst with
                | none => rw [old] at last; contradiction
                | some b =>
                  rw [old] at last
                  exact congrArg some (identical (Option.some.inj last))⟩
            | .ok _ => throw "only native link refused"
      throw "inconsistent dynamic refusal or rollback"

def verify (s : Project) (e : Sample) : Except String (PLift (Verified s e)) :=
  if trace : e.calls = events e.kind then
    verifyOutcome s e.request e.role e.kind e.calls trace e.outcome
  else .error "dynamic producer and commit trace differ"

def replay : Project → List Sample → Except String Project
  | s, [] => .ok s
  | s, e :: es => do
    let _ ← verify s e
    replay (advance s e) es

theorem at_edit {initial final : Project} {pre post : List Sample} {e : Sample}
    (ok : replay initial (pre ++ e :: post) = .ok final) :
    Verified (pre.foldl advance initial) e := by
  induction pre generalizing initial with
  | nil =>
    rw [List.nil_append,replay] at ok
    obtain ⟨checked,_,_⟩ := bind_read ok
    exact checked.down
  | cons x xs ih =>
    rw [List.cons_append,replay] at ok
    obtain ⟨_,_,tail⟩ := bind_read ok
    exact ih tail

end LinkHistoryDynamic
