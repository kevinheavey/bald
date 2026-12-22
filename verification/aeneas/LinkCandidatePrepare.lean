import LinkDecisionBatch
import LinkCandidateRow

/-! Select from raw rows using the *actual* prior file and cached region
for each lookup. An ordinary row is kept even when its contents match.
Rows omitted from the forecast must be independently justified skips. -/
namespace LinkPatch.Builder.Row
open Aeneas Aeneas.Std Result PatchPolicy Admission Cache

def fitsWord (base : Std.Usize) : Option Slot → Bool
  | none => true
  | some i => decide (address base i ≤ Std.Usize.max)

theorem fitsWord_iff {base s} : fitsWord base s ↔ Fits base s := by
  cases s <;> simp [fitsWord,Fits]

def available (r : Row) : Bool :=
  match r.blob.sechash_slot.val[r.id.val]?,r.blob.window_slot.val[r.id.val]? with
  | some a,some b => fitsWord r.blob.sechash_off a && fitsWord r.blob.winhash_off b
  | _,_ => false

theorem slots {r : Row} (pass : r.available) :
    ∃ fields, PatchCache.PatchBlobView.impl.hash_field_offsets r.blob r.id = ok (some fields) := by
  unfold available at pass
  split at pass
  · rename_i x y left right
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨o,h,_⟩ := Cache.fields left right (fitsWord_iff.mp a) (fitsWord_iff.mp b)
    exact ⟨o,h⟩
  · contradiction

def ordinaryAt (r : Row) (prior : Scan.Block) (old : Previous) : Region := do
  let pair ← r.job
  guard (r.cuts.isNone && r.table.isNone && r.available && r.sec.body.len.val != 0 &&
    r.eligible prior old pair)
  return pair

def prepare (r : Row) (prior : Scan.Block) : Option (List Input) := do
  let c ← columns r.blob r.id.val
  guard (recognized c.flag.val)
  match r.ordinaryAt prior c.previous with
  | some pair => return [r.input prior c.previous pair]
  | none =>
    guard (quiet c.previous r.sec)
    return []

variable {r : Row} {prior : Scan.Block} {xs : List Input}

inductive Selected (r : Row) (prior : Scan.Block) : List Input → Prop where
  | skipped (old : Previous) (loaded : previous r.blob r.id = ok (some old))
      (quiet : quiet old r.sec) : Selected r prior []
  | ordinary (old : Previous) (pair : Std.U64 × Std.U64)
      (loaded : previous r.blob r.id = ok (some old))
      (region : r.job = some pair) (full : r.cuts = none) (plain : r.table = none)
      (fields : r.available) (valid : Admitted (r.input prior old pair)) :
      Selected r prior [r.input prior old pair]

theorem selected (ok : r.prepare prior = some xs) : Selected r prior xs := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨c,read,_,_,answer⟩ := ok
  have got := Cache.loaded r.blob r.id
  rw [read,Option.map_some] at got
  cases h : r.ordinaryAt prior c.previous with
  | none =>
    simp [h,guard,Option.bind_eq_some_iff] at answer
    obtain ⟨skip,rfl⟩ := answer
    exact .skipped _ got skip
  | some pair =>
    simp [h] at answer
    subst xs
    simp only [ordinaryAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨pair',region,u,guarded,rfl⟩ := h
    simp [guard] at guarded
    obtain ⟨full,plain,fields,_,pass⟩ := guarded
    exact .ordinary _ pair' got region full plain fields (admitted pass)

theorem admittedAll (ok : r.prepare prior = some xs) : Inputs prior xs := by
  cases selected ok with
  | skipped => simp [Inputs]
  | ordinary _ _ _ _ _ _ _ valid => simpa [Inputs,input] using valid

end LinkPatch.Builder.Row
#print axioms LinkPatch.Builder.Row.selected
#print axioms LinkPatch.Builder.Row.admittedAll
