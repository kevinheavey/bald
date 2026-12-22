import LinkCandidateNotes
import LinkCandidateAligned

/-! Both the hash notes and the output writes are predictions. The
only service contract concerns the raw lookup and fingerprint inputs
of the Rust builder. The hash template models a successful commit.
Failure and the order of cache publication are separate obligations. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf

noncomputable def save (prior : Scan.Block) :
    List Nat → List Row → Result (Option (List Stored.Note))
  | [],[] => ok (some [])
  | base::bases,r::rs => do
    let first ← r.save prior base
    match first with
    | none => ok none
    | some hs =>
      let tail ← save prior bases rs
      ok (tail.map (hs ++ ·))
  | _,_ => ok none

theorem Aligned.save_eq {xs rs prior is} (rows : Aligned xs rs) (pass : prepare prior rs = some is) :
    let ns := xs.flatMap Stored.Input.notes
    save prior (xs.map Stored.Input.base) rs = ok (some ns) ∧
    ∀ n ∈ ns, n.offset ≤ Std.Usize.max := by
  induction rows generalizing is with
  | nil => exact ⟨rfl,by simp⟩
  | @cons r c o xs rs bound _ ih =>
    simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff] at pass
    obtain ⟨_,first,_,rest,_⟩ := pass
    obtain ⟨written,fit⟩ := Row.notes bound first
    obtain ⟨ran,more⟩ := ih rest
    refine ⟨?_,?_⟩
    · simp only [List.map_cons,List.flatMap_cons,save,show (r.project c o).base = o.base from rfl,
        written,bind_ok,ran,Option.map_some]
    · intro n hit
      rw [List.flatMap_cons,List.mem_append] at hit
      exact hit.elim (fit n) (more n)

variable {cache data old out : ByteArray} {before now : List ByteArray}
    {names : List String} {hashed : Bool} {api : Api} {lookup : Blobs}
    {p : Predict.Prediction}

theorem produced (host : old.size ≤ Std.Usize.max)
    (source : Source cache data old.size before now names hashed api lookup)
    (made : Predict.predict old before now hashed = .ok p)
    (pass : Stored.expected cache data old.size before now names hashed p.edits = .ok out) :
    let prior := Field.buffer old host
    let ws := Selection.requests (bytes old) p.edits
    (∃ es xs rs, Stored.read cache data old.size before now names hashed = .ok (es,xs) ∧
      files api lookup before now = some rs ∧
      save prior ((Stored.inputs xs).map Stored.Input.base) rs = ok (some (Stored.notes xs)) ∧
      (∀ n ∈ Stored.notes xs, n.offset ≤ Std.Usize.max) ∧
      Stored.Refreshed cache es (Stored.notes xs) out) ∧
    run api lookup before now prior (withData Admission.decode) = ok (some ws) ∧
    ∃ fits, Field.Steps prior ws (Field.buffer p.out fits) ∧
      ∀ stride (order : List Write), order.Perm (splitAll stride ws) →
        ByteStore.batch old order = some p.out := by
  have good := fromCache host source pass
  refine ⟨?_,stores made good⟩
  obtain ⟨es,xs,parsed,_,done⟩ := Stored.certified pass
  obtain ⟨rs,called,aligned⟩ := source.filesAgree es xs parsed
  rw [audit,called,Option.bind_eq_bind,Option.bind_some] at good
  split at good
  · contradiction
  next _ active =>
    have actual := aligned.save_eq active
    exact ⟨es,xs,rs,parsed,called,actual.1,actual.2,done⟩

end LinkPatch.Builder
#print axioms LinkPatch.Builder.Aligned.save_eq
#print axioms LinkPatch.Builder.produced
