import IncrementalElfHistoryRead
import NotesImage

/-! A complete one-entry stream 92 image. Like CacheStageCases we instantiate
the foreign checksum by byte sum and the program identity by 9. Notes use
NotesImage's file and direct-input records. The patch payload is specific to
the fixed-address Example, not a claim about Rust's write_placement. -/
namespace IncrementalElf.Persisted.Sample
open Aeneas CacheImage CacheClaims
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def le (width n : Nat) : Bytes :=
  (List.range width).map fun i => ⟨BitVec.ofNat 8 (n >>> (8*i))⟩

def zero (n : Nat) : Bytes := List.replicate n 0#u8

def sum (b : Bytes) : BitVec 32 := BitVec.ofNat 32 (b.map (·.val)).sum
def format : Format := ⟨sum,9,24,8⟩

def caller : Bytes := unpack "caller".toUTF8
def status : Bytes := unpack "status".toUTF8

def manifest (v : Nat) : Bytes :=
  [le 4 2, zero 4, le 4 2, zero 4,
    le 4 6, le 4 1, le 8 2, le 8 1, le 8 15, caller, zero 2,
    le 4 6, le 4 (v+1), le 8 1, le 8 1, le 8 v, status, zero 2,
    le 8 6, caller, zero 2, le 8 6, status, zero 2].flatten

def notes (v : Nat) : NotesImage.Notes :=
  ⟨[⟨caller,1,2,1,15⟩,⟨status,v+1,1,1,v⟩],[],[caller,status]⟩

def Small (v : Nat) := v = 1 ∨ v = 2 ∨ v = 3

theorem recorded {v : Nat} (h : Small v) : NotesImage.NotesHold (manifest v) (notes v) := by
  refine ⟨by change 16 ≤ 128; decide,rfl,rfl,rfl,96,96,?_,rfl,?_⟩
  · rcases h with rfl | rfl | rfl <;>
      exact ⟨⟨⟨rfl,rfl,by decide⟩,rfl,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,by decide⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  · rcases h with rfl | rfl | rfl <;> exact ⟨⟨rfl,rfl,by decide⟩,⟨rfl,rfl,by decide⟩,rfl⟩

/-- Immediate, file interval, size, address, repaired file, owner, section,
and reference displacement. -/
def patch (v : Nat) : Bytes :=
  [le 1 v, le 1 126, le 1 127, le 1 1, le 4 0x40007e,
    le 1 1, le 1 1, zero 2, zero 4].flatten

/-- The path aliases the status note. The masked descriptor sums to 370
plus the single-byte input hash. The image proof checks the mask itself. -/
def row (v : Nat) : Bytes :=
  [le 8 8696, le 4 6, le 4 (v+1), le 8 1, le 8 1, zero 12,
    le 4 ((sum status ^^^ BitVec.ofNat 32 (370 + v)).toNat), zero 8, le 8 v,
    zero 20, le 4 (sum (patch v)).toNat, zero 48, le 8 8736, le 4 16, zero 4].flatten

/-- The fixed header checksum 72291418 covers the immutable fields and
the zero key table. The manifest begins after the row at 8608. -/
def headBytes (notesSum : Nat) : Bytes :=
  [magic, le 4 152, le 4 24, le 8 1, le 8 8752, le 8 1, le 4 notesSum,
    zero 16, le 4 72291418, zero 8, le 8 8608, le 8 128, zero 12,
    le 1 2, le 1 1, zero 2, le 8 9, zero 8, le 8 132,
    le 8 1, le 8 1, le 8 1, le 8 1, zero 72, List.replicate 16 255#u8].flatten

def front (notesSum : Nat) := headBytes notesSum ++ zero keysLength
def tailBytes (v : Nat) := row v ++ manifest v ++ patch v
def wire (v : Nat) := front (sum (manifest v)).toNat ++ tailBytes v

def entry (v : Nat) : Entry :=
  ⟨⟨8696,6⟩,v+1,1,1,0,0,0,v,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8736,16⟩⟩
def object (v : Nat) : Input := ⟨entry v,status,[[],[],[]],[[],[]],patch v⟩
def header : Header :=
  ⟨zero 16,zero 16,0,1,1,0,0,[132,1,1,1,1],none,8608,128,0,0,2,true,false,false⟩
def contents (v : Nat) : Contents :=
  ⟨header,zero keysLength,manifest v,[object v]⟩

private theorem front_length (s : Nat) : (front s).length = 8456 := by
  rw [front,List.length_append,show (headBytes s).length = 248 from rfl,zero,List.length_replicate]
  rfl

theorem length (v : Nat) : (wire v).length = 8752 := by
  rw [wire,List.length_append,front_length]
  rfl

theorem region (s v a n : Nat) :
    part (front s ++ tailBytes v) (8456 + a) n = part (tailBytes v) a n := by
  unfold part Stub.field
  rw [← List.drop_drop,List.drop_left' (front_length s)]

private theorem key_bytes (v : Nat) : keys (wire v) = zero keysLength := by
  unfold keys wire front part Stub.field
  rw [List.append_assoc,List.drop_left' (show (headBytes (sum (manifest v)).toNat).length = headerLength from rfl)]
  exact List.take_left' (List.length_replicate ..)

private theorem key_sum : sum (zero keysLength) = 0#32 := by
  have z (n : Nat) : ((zero n).map (·.val)).sum = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (0 + ·) ih).trans (by rfl)
  rw [sum,z]

private theorem sealedHeader {v : Nat} (h : Small v) : (headerCheck sum (wire v)).toNat = num (wire v) 60 4 := by
  unfold headerCheck fixed
  rw [show part (wire v) headerLength keysLength = _ from key_bytes v]
  simp only [List.foldl_cons,List.foldl_nil,key_sum]
  rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem slot_bytes (v : Nat) : slot (wire v) 0 = row v := by
  unfold slot wire
  rw [show entryAt 0 = 8456 + 0 from rfl,region]
  rfl

private theorem payload (v : Nat) : input 24 (wire v) (entry v) = object v := by
  have path : part (wire v) 8696 6 = status := by
    rw [wire,show 8696 = 8456 + 240 from rfl,region]
    rfl
  have blob : part (wire v) 8736 16 = patch v := by
    rw [wire,show 8736 = 8456 + 280 from rfl,region]
    rfl
  unfold input Table.bytes
  simp only [entry,Nat.mul_one,path,blob]
  rfl

private theorem valid {v : Nat} (h : Small v) : Ours 9 24 (wire v) 8752 := by
  rcases h with rfl | rfl | rfl <;> constructor <;> decide +kernel

private theorem holds {v : Nat} (h : Small v) : Holds (wire v) header := by
  rcases h with rfl | rfl | rfl <;> constructor <;>
    first | decide +kernel | (change part _ 160 40 = zero 40; decide +kernel)

theorem image {v : Nat} (h : Small v) : Image sum 9 24 8 (contents v) (wire v) := by
  refine ⟨?_,sealedHeader h,holds h,?_,key_bytes v,?_,rfl,?_⟩
  · exact (length v).symm ▸ valid h
  · rw [length]; change 8608 ≤ 8752; decide
  · have saved : notesOf (wire v) header = manifest v := by
      change part (wire v) (8456 + 152) 128 = _
      rw [wire,region]
      rfl
    rw [length]
    exact ⟨saved,by change 8608 + 128 ≤ 8752; decide,by rcases h with rfl | rfl | rfl <;> decide +kernel⟩
  · intro i x hx
    change [object v][i]? = some x at hx
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ object v = x := by cases i <;> simp_all
    rw [slot_bytes]
    refine ⟨?_,payload v,?_,?_,rfl,?_,?_⟩
    · rcases h with rfl | rfl | rfl <;> constructor <;> rfl
    · constructor <;> unfold Within <;> rw [length] <;>
        simp [object,entry]
    · rcases h with rfl | rfl | rfl <;> decide +kernel
    · unfold tableCheck
      rw [show (contents v).keys = zero keysLength from rfl,key_sum]
      rcases h with rfl | rfl | rfl <;> decide +kernel
    · rcases h with rfl | rfl | rfl <;> decide +kernel

#print axioms image
#print axioms recorded
end IncrementalElf.Persisted.Sample
