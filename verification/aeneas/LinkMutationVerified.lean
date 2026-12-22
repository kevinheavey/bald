import LinkMutationForecast

/-! End-to-end for the four serial/parallel completion trials. Given the
issued ELF forecast and a fresh reference run, any accepted receipt has
the exact path, ordered dirty ranges, inode, surviving bytes and cache
effects specified by that trial. The same data drives the checked Rust
call boundaries for every admissible order of worker slices. -/
namespace LinkPatch.Mutation.Route
open Aeneas Aeneas.Std Result Relr Relr.Store Relr.Elf Partition
open Receipt LinkObjects LinkPlan LinkReference

theorem verified {old prior new forecast data : ByteArray} {before now : List ByteArray}
    {p : Predict.Prediction} {hashed : Bool} {t : Trial} {id : String} {threads : Nat}
    {r : Record} {ref compact}
    (host : old.size * 2 + 1 ≤ Std.Usize.max)
    (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (work : Launch.windows (bytes old) p.edits ≠ [])
    (issued : Queue.verify old.size (Launch.windows (bytes old) p.edits) forecast = .ok ())
    (ok : Receipt.replay t id threads old new prior forecast data r = .ok ())
    (cold : Runtime.link (Predict.request now) = .ok ref)
    (validated : auditImage p.job ref = .ok compact)
    (unwind : Unwind.audit now p.job compact ref true = .ok ()) :
    let ops := Launch.windows (bytes old) p.edits
    let used := eligible true threads true ops
    new = p.out ∧ Predict.Represents before old ∧ Predict.Represents now new ∧
    Agree p.job.source (observed p.job.source p.native new) (observed p.job.source compact ref) ∧
    ∃ xs small, readPlan data old.size = .ok xs ∧ xs.Perm ops ∧
      Exact t id threads old new prior xs r ∧
      (∃ is, Admission.Encodes (Field.buffer old small) p.edits is ∧
        Admission.batch is = .ok (some (ops.flatMap Copy.writes))) ∧
      ∀ digests sort, Ordered (sort xs) xs →
        ∃ e, Observed t r old used digests e ∧
          ∀ f, Run (trial t digests) true threads xs sort (Field.buffer old small) f ↔ f = e := by
  obtain ⟨rfl,valid,xs,read,perm,h⟩ := replayed made pure issued ok
  obtain ⟨prev,current,_,_,_,_,_,agree⟩ := Predict.fresh made cold validated unwind
  obtain ⟨_,small,fits,parsed,_,batch,runs⟩ := predict host made pure work valid true threads
  cases Except.ok.inj (parsed.symm.trans read)
  exact ⟨rfl,prev,current,agree,_,small,read,perm,h,batch,
    fun digests sort order => ⟨_,matchesRecord h fits _ digests,runs _ sort order⟩⟩

end LinkPatch.Mutation.Route
#print axioms LinkPatch.Mutation.Route.verified
