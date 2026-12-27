import IncrementalElfMovePlan
import PutBytes
import StoredWrites

/-! The successful calls to elf-replace-placed.put, then finish, then the
sweep and cutting of elf-replace-elf. The store model allows any schedule
of the isolated chunks. The allocator and the address callback determine
where a request lands. No output bytes are assumed for any of these calls. -/
open Aeneas Aeneas.Std Result
open ReplacedLink (Layout Placed Moves Free Follows Did)
open AnyOrder (W)
open bald_elf_replace_placed (Room)
namespace IncrementalElf.Moving

abbrev Call := Std.U64 × Slice Std.U8
abbrev Queue := bald_elf_replace_placed.bald_elf_replace_elf.Writes
abbrev Resolver (F : Type) := core.ops.function.Fn F Std.U64 (core.result.Result Std.U64 String)

def decode (x : Std.U8) := UInt8.ofBitVec x.bv
def file (xs : List Std.U8) : ByteArray := ⟨(xs.map decode).toArray⟩
def empty : Queue := ⟨.new _,.new _⟩

variable {F N : Type} {inst : Resolver F} {ctx : F} {rooms : List Room}
  {calls : List Call} {rs : List Request} {image : List Std.U8}

/-- Match a call to an owner by address, payload and the allocator's
file offset, whether the address belongs to a room or the original file. -/
def Sends (inst : Resolver F) (ctx : F) (rooms : List Room) (c : Call) (r : Request) : Prop :=
  c.1.val = r.1 ∧ c.2.val.map decode = r.2.2 ∧
    ∀ k, PutBytes.Home inst ctx rooms c.1 k → k = r.2.1

/-- Existing rooms initially reflect the corresponding image ranges.
An address outside all rooms must not overwrite one of them. -/
structure Allocated (inst : Resolver F) (ctx : F) (rooms : List Room)
    (image : List Std.U8) (calls : List Call) : Prop where
  good : PutBytes.Good image.length rooms
  initial : PutBytes.now image [] rooms = image
  separate : ∀ p ∈ calls, (∀ q ∈ rooms, ¬ PutBytes.Holds q p.1) →
    ∀ k, PutBytes.Home inst ctx rooms p.1 k → ∀ q ∈ rooms, AnyOrder.Apart (PutBytes.Room.all q) (k,p.2.val)

private theorem folded (matched : List.Forall₂ (Sends inst ctx rooms) calls rs)
    (fits : ∀ r ∈ rs, r.2.2 ≠ [] ∧ r.2.1 + r.2.2.length ≤ image.length)
    {ws : List (W Std.U8)}
    (sent : List.Forall₂ (fun p w => w.2 = p.2.val ∧
      (p.2.val = [] ∨ PutBytes.Home inst ctx rooms p.1 w.1)) calls ws) :
    (ws.foldl AnyOrder.put image).map decode =
      (rs.map Prod.snd).foldl AnyOrder.put (image.map decode) := by
  have same : ws.map (fun w => (w.1,w.2.map decode)) = rs.map Prod.snd := by
    induction matched generalizing ws with
    | nil => cases sent; rfl
    | @cons c r cs rs h tail ih =>
      cases sent with
      | cons one rest =>
        obtain ⟨_,payload,home⟩ := h
        obtain ⟨eq,miss | addr⟩ := one
        · exact absurd (by rw [← payload,miss]; rfl) (fits r List.mem_cons_self).1
        rw [List.map_cons,List.map_cons]
        exact congrArg₂ List.cons (Prod.ext (home _ addr) (by dsimp; rw [eq,payload]))
          (ih (fun r m => fits r (List.mem_cons_of_mem _ m)) rest)
  rw [← same]
  clear same sent fits
  induction ws generalizing image with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]
    simp [AnyOrder.put,bald_elf_replace_elf.copies.blit,List.map_take,List.map_drop]

private theorem copies {a b : List Room × Queue} (puts : PutBytes.Puts inst ctx calls a b) :
    b.2.copies = a.2.copies := by
  induction puts with
  | nil => rfl
  | cons one _ ih => exact ih.trans (PutBytes.put_exact inst ctx _ _ _ _ _ one rfl).1

/-- This batch cannot queue a separate image-to-image copy that would
change the input to the byte stores. -/
theorem noCopies {last : alloc.vec.Vec Room} {pending result : Queue}
    (puts : PutBytes.Puts inst ctx calls (rooms,empty) (last.val,pending))
    (finish : bald_elf_replace_placed.finish last pending = ok result) :
    result.copies.val = [] := by
  rw [(PutBytes.finish_exact last pending result finish).1]
  exact congrArg (fun q => q.val) (copies puts)

/-- Every translated put is accounted for, including a write gathered
in a room and emitted by finish. -/
theorem finished {last : alloc.vec.Vec Room} {pending result : Queue}
    (alloc : Allocated inst ctx rooms image calls)
    (matched : List.Forall₂ (Sends inst ctx rooms) calls rs)
    (fits : ∀ r ∈ rs, r.2.2 ≠ [] ∧ r.2.1 + r.2.2.length ≤ image.length)
    (puts : PutBytes.Puts inst ctx calls (rooms,empty) (last.val,pending))
    (finish : bald_elf_replace_placed.finish last pending = ok result) :
    ((result.bytes.val.map PutBytes.plain).foldl AnyOrder.put image).map decode =
      (rs.map Prod.snd).foldl AnyOrder.put (image.map decode) := by
  have bound : ∀ c ∈ calls, ∀ k, PutBytes.Home inst ctx rooms c.1 k → k + c.2.val.length ≤ image.length := by
    intro c mem k home
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    have h := List.forall₂_iff_get.mp matched
    have top : i < rs.length := h.1 ▸ lt
    obtain ⟨_,payload,offset⟩ := h.2 i lt top
    have fit := (fits rs[i] (List.getElem_mem top)).2
    rw [offset k home]
    change (rs.get ⟨i,top⟩).2.1 + (rs.get ⟨i,top⟩).2.2.length ≤ image.length at fit
    rw [← payload,List.length_map] at fit
    exact fit
  obtain ⟨ws,sent,eq⟩ := PutBytes.files_exact inst ctx puts (f := image)
    (by simp [empty,Std.alloc.vec.Vec.new]) alloc.good bound alloc.separate
  rw [(PutBytes.finish_exact last pending result finish).2 image,eq]
  change (ws.foldl AnyOrder.put (PutBytes.now image [] rooms)).map decode = _
  rw [alloc.initial]
  exact folded matched fits sent

variable {old new : Layout N UInt8} {kept gone fresh : List (Placed N UInt8)}
  {trap : UInt8} {clears : Nat → Nat → Bool}

/-- The logical file after the queue has been stored in insertion order. -/
def ordered (image : List Std.U8) (result : Queue) :=
  (result.bytes.val.map PutBytes.plain).foldl AnyOrder.put image

/-- The two catalog roots translate the same list of byte writes.
The model for the stores is valid for any permutation of the cut pieces. -/
theorem scheduled (image : List Std.U8) (result : Queue) (length : Std.Usize)
    (size : image.length = length.val) (marks : alloc.vec.Vec Bool)
    (alone : bald_elf_replace_elf.alone result.bytes.slice length = ok (some marks))
    (pieces : alloc.vec.Vec StoredWrites.Piece)
    (split : bald_elf_replace_elf.pieces result.bytes.slice (alloc.vec.Vec.deref marks) = ok pieces)
    (cut : List StoredWrites.Piece) (order : cut.Perm pieces.val) :
    StoredWrites.stored image result.bytes.val marks.val cut =
      ordered image result :=
  StoredWrites.stored_exact image result.bytes.slice length size _ alone marks rfl pieces split cut order

/-- Either take the queue's logical order or use the actual chunk order
after the translated range check and split. -/
inductive Delivery (image : List Std.U8) (q : Queue) : List Std.U8 → Prop where
  | logical : Delivery image q (ordered image q)
  | chunks {length : Std.Usize} {marks pieces cut} (size : image.length = length.val)
      (alone : bald_elf_replace_elf.alone q.bytes.slice length = ok (some marks))
      (split : bald_elf_replace_elf.pieces q.bytes.slice (alloc.vec.Vec.deref marks) = ok pieces)
      (order : List.Perm cut pieces.val) :
      Delivery image q (StoredWrites.stored image q.bytes.val marks.val cut)

/-- The move path in the history. The old file need not equal a full link
to establish Did. Writes.exact uses that premise later. -/
theorem move {last : alloc.vec.Vec Room} {pending result : Queue}
    (moves : Moves old new kept gone fresh) (free : Free new kept fresh)
    (follows : Follows old new kept)
    (plan : Plan new gone fresh trap clears image.length)
    (stamp : ∀ s ∈ new.stamp, s.stop ≤ image.length)
    (alloc : Allocated inst ctx rooms image calls)
    (matched : List.Forall₂ (Sends inst ctx rooms) calls (requests trap gone fresh))
    (puts : PutBytes.Puts inst ctx calls (rooms,empty) (last.val,pending))
    (finish : bald_elf_replace_placed.finish last pending = ok result)
    {out : List Std.U8} (delivery : Delivery image result out) :
    out.length = image.length ∧
    Did new gone fresh (bytes (file image)) (bytes (file out)) ∧
    Writes old new (file image) (Production.publish new.zero new.stamp (file out)) ∧
    ∀ j, (∀ p ∈ gone, ¬p.Has j) → (∀ p ∈ fresh, ¬p.Has j) →
      (∀ s ∈ new.stamp, ¬(s.start ≤ j ∧ j < s.stop)) →
      bytes (Production.publish new.zero new.stamp (file out)) j = bytes (file image) j := by
  have store : out = ordered image result := by
    cases delivery with
    | logical => rfl
    | chunks size alone split order => exact scheduled _ _ _ size _ alone _ split _ order
  have run := finished alloc matched plan.bounds puts finish
  change (ordered image result).map decode = _ at run
  rw [← store] at run
  have fits : ∀ w ∈ (requests trap gone fresh).map Prod.snd, w.1 + w.2.length ≤ (image.map decode).length := by
    intro w h
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
    rw [List.length_map]; exact (plan.bounds _ m).2
  have len := AnyOrder.put_length fits
  rw [← run,List.length_map,List.length_map] at len
  have d : Did new gone fresh (bytes (file image)) (bytes (file out)) := by
    simp only [file,run]
    exact did _ moves free (by simpa using plan)
  have final := Production.publish_exact new.zero new.stamp (file out) (by simpa [file,len] using stamp)
  refine ⟨len,d,.move moves free follows d final,fun j g f s => ?_⟩
  rw [final,← d.nothing j g f s]
  cases h : new.stamp with
  | none => rfl
  | some t => exact ite_eq_right (s t h)

#print axioms noCopies
#print axioms finished
#print axioms scheduled
#print axioms move
end IncrementalElf.Moving
