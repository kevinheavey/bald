import LinkObserved
import LinkReferenceOrigin
import LinkPatchProgram
import LinkStoresFormat
import LinkDelta

/-! Produce an image from the observed route. Only an expanding producer
can supply a finished candidate. All three successful fast paths must
use the actual preceding publication. -/
namespace LinkObjects.Observed
open Relr Relr.Elf Relr.Store

inductive Plan where
  | expanded (file : ByteArray)
  | unchanged
  | patch (before data : ByteArray)
  | replace (before data : ByteArray)

def Plan.apply (old : Option ByteArray) (k : Kind) (plan : Plan) : ResultOf ByteArray := do
  match old,k,plan with
  | _,.cold,.expanded b | _,.retry,.expanded b => return b
  | some b,.nullHit,.unchanged => return b
  | some b,.patch,.patch before data =>
    need (decide (before.data = b.data)) "wrong in-place predecessor"
    let ws ← LinkPatch.program data b.size
    let some out := ByteStore.batch b ws | throw "invalid in-place store"
    return out
  | some b,.replace,.replace before data =>
    let start := LinkDelta.resize b before.size
    need (decide (before.data = start.data)) "wrong replacement predecessor"
    let ws ← LinkStores.decode data start.size
    let some out := ByteStore.batch start ws | throw "invalid replacement store"
    return out
  | _,_,_ => throw "missing predecessor or mismatched repair plan"

inductive Produced (old : Option ByteArray) : Kind → Plan → ByteArray → Prop where
  | full {k b} : k = .cold ∨ k = .retry → Produced old k (.expanded b) b
  | hit {b} : old = some b → Produced old .nullHit .unchanged b
  | patch {b data ws out} : old = some b → LinkPatch.program data b.size = .ok ws →
      ByteStore.batch b ws = some out → Produced old .patch (.patch b data) out
  | replace {b before data ws out} : old = some b → before = LinkDelta.resize b before.size →
      LinkStores.decode data before.size = .ok ws → ByteStore.batch before ws = some out →
      Produced old .replace (.replace before data) out

private theorem same {x y : ByteArray} {msg u}
    (h : need (decide (x.data = y.data)) msg = .ok u) : x = y := by
  have eq := of_decide_eq_true (LinkObjects.checked h)
  exact congrArg ByteArray.mk eq

theorem produced {old : Option ByteArray} {k : Kind} {p : Plan} {b : ByteArray}
    (ok : p.apply old k = .ok b) : Produced old k p b := by
  unfold Plan.apply at ok
  split at ok <;> try contradiction
  · cases ok
    exact .full (.inl rfl)
  · cases ok
    exact .full (.inr rfl)
  · cases ok
    exact .hit rfl
  · obtain ⟨_,prior,rest⟩ := bind_read ok
    obtain ⟨ws,read,rest⟩ := bind_read rest
    rw [same prior]
    split at rest
    · rename_i out wrote
      cases rest
      exact .patch rfl read wrote
    · contradiction
  · obtain ⟨_,prior,rest⟩ := bind_read ok
    obtain ⟨ws,read,rest⟩ := bind_read rest
    split at rest
    · rename_i out wrote
      cases rest
      have eq := same prior
      rw [← eq] at read wrote
      exact .replace rfl eq read wrote
    · contradiction

/-- In particular an unrecorded write anywhere, even outside the
live fields, cannot explain the file. Fast paths are deterministic
functions of the previous bytes and the pre-mutation records. -/
theorem Produced.fast {old : Option ByteArray} {k : Kind} {p : Plan} {out : ByteArray}
    (proof : Produced old k p out) (fast : k.warm) :
    ∃ b ws, old = some b ∧
      ((p = .unchanged ∧ k = .nullHit ∧ ws = [] ∧ b = out) ∨
       (∃ data, p = .patch b data ∧ k = .patch ∧ LinkPatch.program data b.size = .ok ws ∧
         out.size = b.size) ∨
       (∃ data, p = .replace (LinkDelta.resize b out.size) data ∧ k = .replace ∧
         LinkStores.decode data out.size = .ok ws)) ∧
      ByteStore.batch (LinkDelta.resize b out.size) ws = some out ∧
      bytes out = queue (bytes (LinkDelta.resize b out.size)) ws := by
  cases proof with
  | full k => rcases k with rfl|rfl <;> contradiction
  | hit h =>
    refine ⟨out,[],h,.inl ⟨rfl,rfl,rfl,rfl⟩,?_⟩
    rw [LinkDelta.resize,ite_eq_left rfl]
    exact ⟨rfl,rfl⟩
  | patch h read wrote =>
    obtain ⟨sz,content⟩ := ByteStore.batchExact _ _ _ wrote
    refine ⟨_,_,h,.inr (.inl ⟨_,rfl,rfl,read,sz⟩),?_⟩
    rw [LinkDelta.resize,ite_eq_left sz]
    exact ⟨wrote,content⟩
  | replace h eq read wrote =>
    obtain ⟨sz,content⟩ := ByteStore.batchExact _ _ _ wrote
    rw [sz]
    refine ⟨_,_,h,.inr (.inr ⟨_,congrArg (fun b => Plan.replace b _) eq,rfl,read⟩),?_⟩
    rw [← eq]
    exact ⟨wrote,content⟩

end LinkObjects.Observed
