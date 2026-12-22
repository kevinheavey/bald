import LinkCandidateHashes

/-! Compute hash notes only on the actual restore branch. A quiet row
and a skipped ordinary section both leave all cached words alone. -/
namespace LinkPatch.Builder.Row
open Aeneas Aeneas.Std Result PatchPolicy Admission Cache

noncomputable def save (r : Row) (prior : Scan.Block) (base : Nat) :
    Result (Option (List Stored.Note)) := do
  let previous ← Cache.previous r.blob r.id
  match previous with
  | none => ok none
  | some old =>
    let edit ← PatchPolicy.inspect compare which old r.sec (r,prior) r
    match edit with
    | some .Skip => ok (some [])
    | some (.Restore _) =>
      let offsets ← PatchCache.PatchBlobView.impl.hash_field_offsets r.blob r.id
      ok (offsets.map fun f => refresh base f old r)
    | _ => ok none

variable {r : Row} {c : Columns} {o : Locations} {prior : Scan.Block}

private theorem unmodified (bound : Bound r c o) {pair}
    (skip : Decision.Choice.unchanged = Selection.choose (Scan.memory prior)
      (r.input prior c.previous pair).body) : changed r c o = [] := by
  by_cases kind : Stored.mode c.flag.val = 0
  · unfold Stored.mode at kind
    simp [Selection.choose,Input.body,input,Columns.previous,Cache.translate,Cache.mode,kind] at skip
    cases h : r.sec.sechash == c.hash with
    | false => simp [h] at skip
    | true => simp [changed,Stored.updates,eq_of_beq h]
  · simp [changed,bound.sparse kind,addressOf,Stored.updates]

private theorem ordinary (bound : Bound r c o) {pair}
    (region : r.job = some pair) (full : r.cuts = none) (plain : r.table = none)
    (valid : Admitted (r.input prior c.previous pair)) :
    r.save prior o.base = ok (some (r.project c o).notes) ∧
    ∀ n ∈ (r.project c o).notes, n.offset ≤ Std.Usize.max := by
  obtain ⟨f,positions,change⟩ := field bound valid.stable
  obtain ⟨ans,choice,decision⟩ := Admission.select valid
  have call := (chosen region full plain prior c.previous).trans decision
  have read := Cache.loaded r.blob r.id
  rw [bound.read,Option.map_some] at read
  rw [updated bound region valid.stored valid.stable]
  refine ⟨?_,fun _ m => bounded bound m⟩
  cases ans with
  | Unchanged =>
    rw [unmodified bound choice]
    simp [save,read,call]
  | Changed | Gaps =>
    simp [save,read,call,positions,change]

theorem notes (bound : Bound r c o) {is} (accepted : r.prepare prior = some is) :
    r.save prior o.base = ok (some (r.project c o).notes) ∧
    ∀ n ∈ (r.project c o).notes, n.offset ≤ Std.Usize.max := by
  have read := Cache.loaded r.blob r.id
  rw [bound.read,Option.map_some] at read
  cases selected accepted with
  | skipped old loaded hit =>
    rw [read] at loaded
    simp only [Result.ok.injEq,Option.some.injEq] at loaded
    subst old
    rw [quietNotes _ _ o hit]
    simp [save,read,skipped r prior hit]
  | ordinary old pair loaded region full plain _ valid =>
    rw [read] at loaded
    simp only [Result.ok.injEq,Option.some.injEq] at loaded
    subst old
    exact ordinary bound region full plain valid

end LinkPatch.Builder.Row
#print axioms LinkPatch.Builder.Row.notes
