import LinkCandidateOrdinary

/-! The correspondence required from decoding and fingerprinting is
pointwise equality of inputs in file and section order. Every native
row is included, even one without a placement or any hash field. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result Admission

inductive Aligned : List Stored.Input → List Row → Prop where
  | nil : Aligned [] []
  | cons {r c o xs rs} (bound : Row.Bound r c o) (tail : Aligned xs rs) :
      Aligned (r.project c o :: xs) (r :: rs)

theorem Aligned.prepare_eq {xs rs} (ok : Aligned xs rs) (prior : Scan.Block) :
    Stored.prepare (Row.size prior) xs = (prepare prior rs).map (List.map Input.body) := by
  induction ok with
  | nil => rfl
  | @cons r c o xs rs bound _ ih =>
    rw [Stored.prepare,prepare,ih]
    simp only [Row.project,← Row.size.eq_def,Row.selection bound]
    cases r.prepare prior <;> cases prepare prior rs <;> simp

structure Source (cache data : ByteArray) (size : Nat) (before now : List ByteArray)
    (names : List String) (hashed : Bool) (api : Api) (lookup : Blobs) : Prop where
  filesAgree : ∀ es xs, Stored.read cache data size before now names hashed = .ok (es,xs) →
    ∃ rs, files api lookup before now = some rs ∧ Aligned (Stored.inputs xs) rs

variable {cache data old out : ByteArray} {before now : List ByteArray}
    {names : List String} {hashed : Bool} {api : Api} {lookup : Blobs}

theorem fromCache {edits} (host : old.size ≤ Std.Usize.max)
    (source : Source cache data old.size before now names hashed api lookup)
    (pass : Stored.expected cache data old.size before now names hashed edits = .ok out) :
    audit api lookup before now (Field.buffer old host) edits := by
  obtain ⟨es,xs,parsed,bs,_⟩ := Stored.certified pass
  obtain ⟨rs,got,matchRows⟩ := source.filesAgree es xs parsed
  have same := matchRows.prepare_eq (Field.buffer old host)
  have len : Row.size (Field.buffer old host) = old.size := by
    simp [Row.size,Scan.octets,Field.buffer_size]
  rw [len,← Stored.bodies,bs] at same
  rw [audit,got,Option.bind_eq_bind,Option.bind_some]
  cases h : prepare (Field.buffer old host) rs with
  | none => rw [h] at same; contradiction
  | some is =>
    rw [h,Option.map_some] at same
    exact Selection.same_iff.mpr (Option.some.inj same.symm)

end LinkPatch.Builder
#print axioms LinkPatch.Builder.Aligned.prepare_eq
#print axioms LinkPatch.Builder.fromCache
