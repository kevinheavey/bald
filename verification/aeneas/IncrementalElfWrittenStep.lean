import IncrementalElfWrittenView

/-! Use one application to construct both obligations of Step.patch.
The observed output can be a retained copy. Its bytes are identified
by the original cache check, before reasoning about the new output. -/
open Aeneas Aeneas.Std Result IncrementalElfJoined IncrementalElfCoverage
open IncrementalElfNames (Patch)
open bald_fast_relink_cache
namespace IncrementalElfWritten

variable {σ : Type} [Foreign σ] [bald_fast_relink_cache.Calls σ]
  {m : Model} {a b : Revision} {d : Data} {prev : Patch}
  {j : Job} {q : IncrementalElf.Moving.Queue}

/-- The implementation projections are inputs. Successful publication
and a persisted successor suffice to continue the same history. -/
theorem patch (start : IncrementalElf.Ready m a) (spec : IncrementalElf.Spec m b)
    {seen : RelinkAllowed.Image} {copied linked : Prop}
    (trust : RelinkAllowed.Trust m.hashes m.rules.rest copied linked a.cache a.link { b.link with output := seen })
    (order : RelinkInspect.InOrder σ)
    {par cache direct batch decode notes} {owners : Key → Files}
    (run : replace_relink par cache direct = ok (.Changed batch))
    (allowed : RelinkAllowed.Allowed m.hashes m.rules copied linked a.cache { b.link with output := seen }
      (edit batch.files.val))
    (copy : ∀ build, bald_fast_relink_inspect.new_bytes = ok build → Copies build)
    (paths : Paths a.cache decode notes)
    (disk : ∀ l cmd manifest, RelinkCalls.Read cache direct l cmd manifest →
      cmd = .Strict ∧ Present (checks m.hashes) (ledger a.cache notes) (b.link.file ∘ decode) id l manifest)
    (inventory : ∀ f, a.names.input f = b.names.input f ∨ ∃ n ∈ a.cache.notes,
      f ∈ owners (alloc.string.String.bytes n.path,alloc.string.String.bytes n.path))
    (parse : ∀ p q x y, a.link.file (decode p) = some x → b.link.file (decode q) = some y → y.bytes = x.bytes →
      ∀ f ∈ owners (p.val,q.val), a.names.input f = b.names.input f)
    {keys left right events} (selection : Selection a.names b.names keys left right)
    (archive : changes keys left right = some events)
    (inputs : Inputs d m.command a.names b.names prev (work owners batch.files.val events))
    (view : View j q d a.names b.names (work owners batch.files.val events))
    (prior : a.record = IncrementalElfLeads.before d.out prev)
    (result : b.record = IncrementalElfLeads.after d.out (d.patch (work owners batch.files.val events)))
    (before : a.link.output.bytes = IncrementalElf.Moving.file j.image)
    (previous : a.layout = j.old) (next : b.layout = j.new)
    (ready : Prepared j)
    (applied : stream j j.rooms IncrementalElf.Moving.empty = ok (.Ok q))
    (published : b.link.output.bytes = j.result q) :
    IncrementalElf.Step m a b .patch ∧ (IncrementalElf.Saved m b → IncrementalElf.Ready m b) := by
  have out := produce ready view.ledger applied
  have same : seen.bytes = a.link.output.bytes := (RelinkAllowed.stays start.notes trust allowed).output
  have step := IncrementalElfJoined.patch start spec trust order run allowed copy paths disk
    inventory parse selection archive (joined ready out inputs view) prior result (fun _ => by
      rw [same,before,previous,next,published]
      exact out.writes)
  exact ⟨step,fun saved => IncrementalElf.advance (fun _ => start) spec saved step⟩

#print axioms patch
end IncrementalElfWritten
