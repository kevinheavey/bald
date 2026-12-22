import LinkWindowSplit
import LinkWindowRefines
import LinkFieldBytes
import LinkPatchPartition

/-! Run each extracted copy against its local borrow. The worker has no
access to any other part of the output. Its program uses absolute offsets,
so the origin of the slice must be accounted for on both reads and writes. -/
namespace LinkPatch.Workers
open Aeneas Aeneas.Std Result Relr.Store

def BytesAt (xs : List Std.U8) (f : File) (pos : Nat) : Prop :=
  ∀ i (h : i < xs.length), xs[i] = Field.byte (f (pos+i))

def At (b : Block) (f : File) (pos : Nat) := BytesAt b.val f pos

variable {xs ys : List Std.U8} {f : File} {pos : Nat}

theorem BytesAt.take (h : BytesAt xs f pos) (n : Nat) : BytesAt (xs.take n) f pos := by
  intro i hi
  rw [List.getElem_take,h]

theorem BytesAt.drop (h : BytesAt xs f pos) (n : Nat) : BytesAt (xs.drop n) f (pos+n) := by
  intro i hi
  rw [List.getElem_drop,h,Nat.add_assoc]

theorem BytesAt.join (left : BytesAt xs f pos) (right : BytesAt ys f (pos+xs.length)) :
    BytesAt (xs ++ ys) f pos := by
  intro i hi
  by_cases first : i < xs.length
  · rw [List.getElem_append_left first,left]
  · rw [List.getElem_append_right (by omega),right,show pos+xs.length+(i-xs.length) = pos+i by omega]

def localFile (base : Nat) (s : Block) : File := fun p => Field.memory s (p-base)

def worker (c : Copy) (s : Block) : Result Block :=
  match Extracted.project c with
  | none => fail .panic
  | some ws =>
    let result := queue (localFile c.base s) ws
    ok (Slice.from ((List.range s.val.length).map fun i => Field.byte (result (c.base+i)))
      (by simp))

theorem copy (c : Copy) (s : Block) (len : s.val.length = c.input.length)
    (checked : valid c.input.length 0 c.windows) (f g : File) (source : At s f c.base)
    (inside : ∀ i (h : i < c.input.length), g (c.base+i) =
      if protectedAt c.windows i then f (c.base+i) else c.input[i]) :
    ∃ t, worker c s = ok t ∧ t.val.length = s.val.length ∧ At t g c.base := by
  rw [worker,Extracted.projected c checked]
  refine ⟨_,rfl,by simp,?_⟩
  intro i h
  simp only [Slice.from_val,List.length_map,List.length_range] at h
  have good : i < c.input.length := by omega
  obtain ⟨ws,program,effect⟩ := Extracted.byte c checked (localFile c.base s) i good
  rw [Extracted.projected c checked] at program
  cases program
  simp only [Slice.from_val,List.getElem_map,List.getElem_range,effect,inside i good]
  split
  · simp only [localFile,Nat.add_sub_cancel_left,Field.memory,List.getElem?_eq_getElem h,
      Option.map_some,Option.getD_some,source i h]
    exact UScalar.eq_of_val_eq (by simp [Field.byte,UScalar.val])
  · rfl

theorem block {b : ByteArray} {host} : At (Field.buffer b host) (Relr.Elf.bytes b) 0 := by
  intro i h
  simp [Field.buffer]

theorem exact {a b : Block} {f pos} (left : At a f pos) (right : At b f pos)
    (len : a.val.length = b.val.length) : a = b := by
  apply Slice.ext
  exact List.ext_getElem len (fun i h k => (left i h).trans (right i k).symm)

end LinkPatch.Workers
#print axioms LinkPatch.Workers.copy
