import LinkHistoryStores
import LinkHistoryDelta

/-! One checked transition from pre-mutation Rust evidence. On a fast
path derive the candidate from the last publication, validate it, and
only then compare to the post-commit snapshot. Refusals are resolution
errors on both sides and must leave the last publication intact. -/
namespace LinkHistoryNative
open LinkObjects LinkObjects.Production Relr.Elf
open LinkObjects.Observed (Kind Plan Matches Produced)
open LinkHistoryReference (comparePublication refusal)

inductive Outcome where
  | published (plan : Plan) (notes : List String) (cache side file : ByteArray)
  | rejected (before after : ByteArray)

structure Sample where
  invocation : Invocation
  report : LinkInputs.Report
  record : Observed.Record
  outcome : Outcome

def advance (last : Option ByteArray) (s : Sample) :=
  match s.outcome with
  | .published _ _ _ _ file => some file
  | .rejected .. => last

/-- The same file is reconstructed, approved, observed as published
and compared with the runtime link at its own placement. -/
inductive Verified (last : Option ByteArray) : Sample → Kind → Prop where
  | publication {v r record p notes cache side k} {a : Driver.Approval v}
      (c : Checked a ⟨r,notes,cache,side⟩) {ref} :
      Matches record k v r c.job.source.input → k.success →
      Produced last k p a.file →
      comparePublication v (r.source.regular ++ r.source.archive) c.job = .ok ref →
      Verified last ⟨v,r,record,.published p notes cache side a.file⟩ k
  | rejection {v r record k i parts result before after} :
      Matches record k v r i → record.route = "rejected" →
      LinkInputs.check v r = .ok () →
      decode r.source.regular r.source.archive r.source.setting = .ok (i,parts) →
      accept [] ⟨r.source,.rejected before after,[]⟩ = .ok result →
      last = some before → refusal v = .ok () →
      Verified last ⟨v,r,record,.rejected before after⟩ k

private theorem file_eq {v : Invocation} {b : ByteArray} {a : Driver.Approval v}
    (ok : Driver.check v b = .ok a) : a.file = b := by
  unfold Driver.check at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨_,_,rest⟩ := bind_read ok
  split at rest <;> try contradiction
  cases rest
  rfl

/-- Execute the observed producer and validate the result before publication.
Only an expanding plan can contain a candidate executable. -/
def propose (last : Option ByteArray) (v : Invocation) (r : LinkInputs.Report)
    (record : Observed.Record) (p : Plan) (notes : List String) (cache side : ByteArray) :
    ResultOf {out : Kind × ByteArray //
      Verified last ⟨v,r,record,.published p notes cache side out.2⟩ out.1} := do
  match read : r.source.read with
  | .error e => throw e
  | .ok j =>
    let ⟨k,matched⟩ ← Observed.identify record v r j.source.input
    if ok : k.success then
      match made : p.apply last k with
      | .error e => throw e
      | .ok b =>
        match allow : Driver.check v b with
        | .error e => throw e
        | .ok a =>
          let c ← Production.check a ⟨r,notes,cache,side⟩
          match cmp : comparePublication v (r.source.regular ++ r.source.archive) c.job with
          | .error e => throw e
          | .ok _ =>
            return ⟨(k,a.file),by
              have job : c.job = j := Except.ok.inj (c.read.symm.trans read)
              exact .publication c (by rw [job]; exact matched) ok
                (by rw [file_eq allow]; exact Observed.produced made) cmp⟩
    throw "failed trace cannot publish"

private def publish (last : Option ByteArray) (v : Invocation) (r : LinkInputs.Report)
    (record : Observed.Record) (p : Plan) (notes : List String) (cache side file : ByteArray) :
    ResultOf {k : Kind // Verified last ⟨v,r,record,.published p notes cache side file⟩ k} := do
  let ⟨(k,b),ok⟩ ← propose last v r record p notes cache side
  if same : b.data = file.data then
    have actual : b = file := congrArg ByteArray.mk same
    return ⟨k,by subst file; exact ok⟩
  throw "published bytes differ from repair plan"

private def reject (last : Option ByteArray) (v : Invocation) (r : LinkInputs.Report)
    (record : Observed.Record) (before after : ByteArray) :
    ResultOf {k : Kind // Verified last ⟨v,r,record,.rejected before after⟩ k} := do
  if bad : record.route = "rejected" then
    if prev : last.map ByteArray.data = some before.data then
      match inputs : LinkInputs.check v r with
      | .error e => throw e
      | .ok () =>
        match parsed : decode r.source.regular r.source.archive r.source.setting with
        | .error e => throw e
        | .ok (i,_) =>
          let ⟨k,matched⟩ ← Observed.identify record v r i
          match kept : accept [] ⟨r.source,.rejected before after,[]⟩ with
          | .error e => throw e
          | .ok _ =>
            match denied : refusal v with
            | .error e => throw e
            | .ok () =>
              return ⟨k,.rejection matched bad inputs parsed kept (by
                cases last with
                | none => contradiction
                | some b => exact congrArg (fun d => some (ByteArray.mk d)) (Option.some.inj prev))
                denied⟩
    throw "rejection did not follow last publication"
  throw "success trace cannot justify rejection"

def verify (last : Option ByteArray) (s : Sample) :
    ResultOf {k : Kind // Verified last s k} :=
  match s with
  | ⟨v,r,record,.published p notes cache side file⟩ =>
    publish last v r record p notes cache side file
  | ⟨v,r,record,.rejected before after⟩ =>
    reject last v r record before after

def replay : Option ByteArray → List Sample → ResultOf (Option ByteArray)
  | last, [] => .ok last
  | last, s :: ss => do
    let _ ← verify last s
    replay (advance last s) ss

/-- Address an occurrence by its prefix, even for repeated inputs or
a run of failures between the previous file and the current edit. -/
theorem at_edit {initial final : Option ByteArray} {pre post : List Sample} {s : Sample}
    (ok : replay initial (pre ++ s :: post) = .ok final) :
    ∃ k, Verified (pre.foldl advance initial) s k := by
  induction pre generalizing initial with
  | nil =>
    rw [List.nil_append,replay] at ok
    obtain ⟨checked,_,_⟩ := bind_read ok
    exact ⟨checked.val,checked.property⟩
  | cons p pre ih =>
    rw [List.cons_append,replay] at ok
    obtain ⟨_,_,tail⟩ := bind_read ok
    exact ih tail

end LinkHistoryNative
