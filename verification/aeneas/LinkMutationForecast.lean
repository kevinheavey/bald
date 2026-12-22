import LinkMutationRoute
import LinkPatchReceipt

/-! Physical effects of any checked enumeration of a nonempty forecast.
The windows, bytes, worker selection and forwarded dirty vector are
determined before considering any end-of-command observations. -/
namespace LinkPatch.Mutation.Route
open Aeneas Aeneas.Std Result Relr Relr.Store Relr.Elf Partition

variable {old : ByteArray} {before now : List ByteArray} {p : Predict.Prediction}
    {hashed : Bool} {data : ByteArray}

theorem predict (host : old.size * 2 + 1 ≤ Std.Usize.max)
    (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (work : Launch.windows (bytes old) p.edits ≠ [])
    (valid : Queue.verify old.size (Launch.windows (bytes old) p.edits) data = .ok ())
    (here : Bool) (threads : Nat) :
    let ops := Launch.windows (bytes old) p.edits
    let used := eligible here threads true ops
    ∃ xs small fits, readPlan data old.size = .ok xs ∧ xs.Perm ops ∧
      (∃ is, Admission.Encodes (Field.buffer old small) p.edits is ∧
        Admission.batch is = ok (some (ops.flatMap Copy.writes))) ∧
      ∀ s sort, Ordered (sort xs) xs → ∀ final,
        Run s here threads xs sort (Field.buffer old small) final ↔
          final = result s used (Field.buffer p.out fits) (dirty xs) := by
  obtain ⟨xs,small,fits,read,perm,_,batch,effect⟩ := mapped host made pure valid here threads
  have nonempty : xs ≠ [] := fun h => work (List.Perm.eq_nil (h ▸ perm.symm))
  refine ⟨xs,small,fits,read,perm,batch,?_⟩
  intro s sort order final
  have run := execute s nonempty (effect sort order).1
  exact ⟨fun observed => deterministic observed run,fun eq => eq ▸ run⟩

open Receipt Settlement

/-- Service results for the four native trials. Metadata and validation
succeed. The exclusive lease fails for the held reader. The directory
without write permission blocks the rename and later the removal. -/
def trial (t : Trial) (digests : Bool) : Services :=
  {lease := t != .busy, renamed := t != .denied, digests}

def remaining (t : Trial) (old : Relr.Store.File) (e : Effect Field.Buffer) :
    Option (Option Relr.Store.File) :=
  match e.wrote,e.installed with
  | some (loc,_,_),some file =>
      some (settle loc (Field.memory file) t.stop
        (if t == .denied then .removeError else .quiet)).visible
  | none,none => if t == .busy then some (retained old old).visible else none
  | _,_ => none

structure Observed (t : Trial) (r : Record) (old : ByteArray) (used digests : Bool)
    (e : Effect Field.Buffer) : Prop where
  mutation : e.wrote.map (fun w => (w.1,w.2.1,Field.memory w.2.2)) =
    r.mapped.map (fun file => (t.loc,used,bytes file))
  forwarded : e.forwarded = r.ranges
  ledger : e.note = if digests then r.ranges else none
  installed : e.installed.map Field.memory = r.published.map bytes
  committed : e.commit = t.run.reuse
  discarded : e.discard = !t.run.reuse
  final : remaining t (bytes old) e = some (r.visible.map fun x => bytes x.2)

theorem corresponds {t id old new prior info r} (h : Agrees t id old new prior info r)
    (fits : new.size ≤ Std.Usize.max) (used digests : Bool) :
    Observed t r old used digests (result (trial t digests) used (Field.buffer new fits) info.intervals) := by
  have content := Field.buffer_bytes (b := new) (fits := fits)
  constructor
  · rw [h.mapped]
    cases t
    all_goals first | rfl | exact congrArg (fun b => some (_,used,b)) content
  · rw [h.recorded]
    cases t <;> rfl
  · rw [h.recorded]
    cases t <;> cases digests <;> rfl
  · rw [h.published]
    cases t
    all_goals first | rfl | exact congrArg some content
  · cases t <;> rfl
  · cases t <;> rfl
  · rw [h.visible]
    cases t
    all_goals first | rfl | exact congrArg (fun b => some (some b)) content

theorem matchesRecord {t id k old new prior xs r} (h : Exact t id k old new prior xs r)
    (fits : new.size ≤ Std.Usize.max) (used digests : Bool) :
    Observed t r old used digests (result (trial t digests) used (Field.buffer new fits) (dirty xs)) :=
  corresponds h fits used digests

end LinkPatch.Mutation.Route
#print axioms LinkPatch.Mutation.Route.predict
