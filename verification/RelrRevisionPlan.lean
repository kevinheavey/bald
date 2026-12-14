import RelrRevision
import RelrColdRanges

/-!
Turn changed ET_REL bytes into relocation requests. The active plan
supplies the unrelocated words, so a fixed data change cannot sneak
through the relocation-only path. A failed check issues no request.
A well-formed request can still fail at either reservation.
-/
namespace Relr.Revision

open Elf Mixed SourceEdit MappedHistory

structure Job where
  inputs : List ByteArray
  relrAddress : Nat
  relrCapacity : Nat
  relaAddress : Nat
  relaCapacity : Nat

def clear (b : ByteArray) (a n : Nat) :=
  decide (64 ≤ a) && splitRange a n (Metadata.start b 8) (Metadata.count b 8 * 56)

def headers (b : ByteArray) (d : Dual.Layouts) :=
  clear b d.region.start d.region.length &&
    d.left.fields.all fun a => clear b (d.left.offset a) 8

theorem headers_exact (b : ByteArray) (d : Dual.Layouts) : headers b d ↔ Cold.Fixed b d := by
  simp only [headers,clear,splitRange,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.directory,h.fields⟩⟩

def legal (b : ByteArray) (d : Dual.Layouts) (e : Dual.Edit) :=
  let left := d.left.offset e.request.destination
  let right := d.right.offset e.address
  let cap := FileHistory.capacity 8 e.request
  permitted 8 d.relr e.request && available 8 d.rela e.address e.capacity &&
  splitRange left cap d.region.start d.region.length &&
  splitRange right e.capacity d.region.start d.region.length &&
  splitRange left cap right e.capacity &&
  clear b left cap && clear b right e.capacity

def eligible (d : Dual.Layouts) (p : Dual.Plan) (x : Request) :=
  decide (x.fields.map Field.site).Nodup &&
  decide (d.relr.fields.length + x.fields.length < 2^61) &&
    x.fields.all fun f =>
      decide (f.site ∈ d.relr.fields ∧ f.site < 2^64 ∧ f.addend < 2^64 ∧
        (f.kind = .fixed → p.relr.words f.site = f.addend))

structure Proposal where
  anchor : Nat
  request : Request

def Proposal.binding (v : Proposal) (j : Job) : Binding :=
  ⟨j.inputs, v.anchor, v.request.fields.map Field.site⟩

def propose (b : ByteArray) (d : Dual.Layouts) (p : Dual.Plan) (j : Job) : Option Proposal :=
  match Objects.resolve 8 b j.inputs with
  | .error _ => none
  | .ok (a,slots) =>
    let x : Request := ⟨slots.map (Objects.Slot.request 8 true),
      j.relrAddress, j.relrCapacity, j.relaAddress, j.relaCapacity⟩
    if eligible d p x && legal b d x.edit then some ⟨a,x⟩ else none

variable {b : ByteArray} {d : Dual.Layouts} {p : Dual.Plan} {x : Request} {j : Job} {v : Proposal}

theorem eligible_exact : eligible d p x ↔ Suitable d x ∧ Compatible p x := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨distinct,size⟩, h⟩
    exact ⟨⟨distinct,fun f m => (h f m).1,fun f m => ⟨(h f m).2.1,(h f m).2.2.1⟩,size⟩,
      fun f m => (h f m).2.2.2⟩
  · rintro ⟨h,fixed⟩
    exact ⟨⟨h.distinct,h.size⟩, fun f m => ⟨h.covered f m,(h.bounds f m).1,
      (h.bounds f m).2,fixed f m⟩⟩

theorem legal_exact : legal b d x.edit ↔ Dual.Allowed d x.edit ∧ Cold.Space b d x.edit := by
  simp only [legal,clear,splitRange,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,c⟩,l⟩,r⟩,s⟩,u⟩,v⟩
    exact ⟨⟨a,c,⟨l,trivial⟩,r,s⟩,⟨u,v⟩⟩
  · rintro ⟨h,t⟩
    exact ⟨⟨⟨⟨⟨⟨h.left,h.right⟩,h.stays.1⟩,h.outside⟩,h.separate⟩,t.left⟩,t.right⟩

structure Checked (b : ByteArray) (d : Dual.Layouts) (p : Dual.Plan) (j : Job) (v : Proposal) : Prop where
  suitable : Suitable d v.request
  fixed : Compatible p v.request
  allowed : Dual.Allowed d v.request.edit
  space : Cold.Space b d v.request.edit
  prediction : Raw.prediction j.inputs = .ok (signature 8 v.anchor v.request.fields)

theorem checked (ok : propose b d p j = some v) : Checked b d p j v := by
  unfold propose at ok
  split at ok
  · contradiction
  · rename_i a slots h
    simp only at ok
    split at ok
    · rename_i guards
      cases ok
      obtain ⟨elig,allow⟩ := Bool.and_eq_true _ _ |>.mp guards
      obtain ⟨suitable,fixed⟩ := eligible_exact.mp elig
      obtain ⟨allowed,space⟩ := legal_exact.mp allow
      exact ⟨suitable,fixed,allowed,space,Raw.placed h true⟩
    · contradiction

end Relr.Revision
