import LinkWindowRefines
import LinkHistoryFootprint

/-! Replace the hand-written window walk in publication replay with
the projected Rust loop. Plain writes have no holes, so we can use
the same walk on an empty list for explicit gaps, fills and fixups. -/
namespace LinkPatch.Extracted
open Relr Relr.Elf Relr.Store LinkHistoryNative

def requests (data : ByteArray) (size : Nat) : Except String (List Write) := do
  let ops ← readPlan data size
  if ops.all (LinkPatch.Copy.ready size) then
    let some ws := ops.mapM project | throw "invalid slice"
    return ws.flatten
  throw "invalid protected windows"

private theorem allCopies {n : Nat} {ops : List LinkPatch.Copy}
    (ok : ops.all (LinkPatch.Copy.ready n)) :
    ops.mapM project = some (ops.map LinkPatch.Copy.writes) := by
  induction ops with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have h := ok
    simp only [List.mapM_cons,projected c ((Bool.and_eq_true _ _).mp h.1).2,ih h.2,List.map_cons]
    rfl

/-- Includes malformed and truncated serializations and failed range
checks. Validation excludes every bad slice, for any number of edits. -/
theorem requests_eq (data : ByteArray) (size : Nat) :
    requests data size = program data size := by
  unfold requests program
  cases readPlan data size with
  | error => rfl
  | ok ops =>
    simp only [Bind.bind,Except.bind]
    split
    · rename_i ok
      rw [allCopies ok]
      rfl
    · rfl

/-- Connect the extracted ranges to the actual executable and all
physical fields of this edit, including any forwarded references.
No assumption is needed that its input is itself a valid old ELF. -/
theorem publication {last v r record before data notes cache side file}
    (c : Publication last v r record .patch (.patch before data) notes cache side file) :
    last = some before ∧ ∃ ws fs,
      requests data before.size = .ok ws ∧
      ByteStore.batch before ws = some file ∧ c.Fields fs ∧
      bytes file = queue (bytes before) ws ∧
      ∀ f ∈ fs, Supplies (bytes before) ws f := by
  cases c.writes with
  | patch old read wrote =>
    obtain ⟨fs,fields,correct⟩ := c.fields
    have image := (ByteStore.batchExact _ _ _ wrote).2
    refine ⟨old,_,fs,by rw [requests_eq]; exact read,wrote,fields,image,?_⟩
    intro f mem
    rw [supplies_iff,← image]
    exact correct.2 f mem

end LinkPatch.Extracted

#print axioms LinkPatch.Extracted.decoded
#print axioms LinkPatch.Extracted.byte
#print axioms LinkPatch.Extracted.requests_eq
#print axioms LinkPatch.Extracted.publication
