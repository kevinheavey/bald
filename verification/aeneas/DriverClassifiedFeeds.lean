import DriverPcDispatchClassifier
import DriverPcItemsHosts

/-! Decode the classifier's generated sink argument into the dispatcher's
typed GNU input. Neither file position nor a table of expected items is
used in decoding. Stuck and unsupported outcomes remain visible. -/
open Aeneas Aeneas.Std
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcDispatch DriverPcHosts
namespace DriverClassifiedFeeds
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def word (n : Nat) : Std.U64 := ⟨BitVec.ofNat 64 n⟩

def unpack (p : DriverPcItems.Payload) : Mir.Exit :=
  if small : p.name.length ≤ 8 then
    let called : Slice Std.U8 := .from (p.name.map fun n => ⟨BitVec.ofNat 8 n⟩)
      (by rw [List.length_map]; exact small.trans (by scalar_tac))
    let kind : Std.U32 := ⟨BitVec.ofNat 32 p.kind⟩
    let x : StoreInput.Item :=
      ⟨called,word p.flags,word p.flags,kind,kind,word p.stride,1#u64,word p.geometry.1,(0,0),0,by decide,rfl⟩
    if p.inName == p.name && OutputNames.bytes called == p.name &&
        !p.priority && p.textGroup == 0 && x.flags.val == p.flags &&
        x.kind.val == p.kind && x.entsize.val == p.stride &&
        x.room.val == p.geometry.1 && x.align.val == p.geometry.2 then
      .place p.index x p.unique p.rank.isSome p.deferred
    else .other
  else .other

def decode : DriverPcItems.Mir.Observation → Mir.Exit
  | .skip => .skip
  | .send p => unpack p
  | .stuck _ => .other

def exitAt (b : ByteArray) (f j : Nat) : Mir.Exit :=
  ((DriverPcItems.observations b f)[j]?.map decode).getD .other

def row : Mir.Classifier
  | 0,j => exitAt PC.first 0 j
  | 1,j => exitAt LinkShared.second 1 j
  | _,_ => .other

theorem atHeader (b : ByteArray) (f j : Nat) (lt : j < Relr.Elf.number b 60 2) :
    exitAt b f j = decode (DriverPcItems.observe (DriverPcItems.rowAt b f j)) := by
  rw [exitAt,DriverPcItems.indexed b f j lt]
  rfl

theorem feeds : Feeds row := by
  constructor
  · intro j h
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rw [row,exitAt,DriverPcItems.each.1]
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> kernel_rfl
  · intro j h
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rw [row,exitAt,DriverPcItems.each.2]
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> kernel_rfl

#print axioms atHeader
#print axioms feeds
end DriverClassifiedFeeds
