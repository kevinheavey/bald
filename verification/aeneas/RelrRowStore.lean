import RelrRowPlan

/-! Read the selected word and the encoded table back from the bytes that
Replay.advance actually saves. Tag writes must avoid the application word.
The table is written last, and may be empty. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode Reader Replay History

private theorem saved (s : Bytes) (q : Queue) (p : Nat) (bs : List Nat)
    (fits : p + bs.length ≤ s.val.length) (valid : ∀ b ∈ bs, b < 256)
    (eq : Store.read (Store.queue (file s) (writes q)) p bs.length = bs) :
    Store.read (file (save s q)) p bs.length = bs := by
  apply List.ext_getElem (Store.read_length ..)
  intro i hi hj
  have h : bs[i] = Store.queue (file s) (writes q) (p + i) := by
    have atByte := congrArg (fun xs => xs[i]?) eq
    simp only [List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (show i < (Store.read (Store.queue (file s) (writes q))
        p bs.length).length by simpa using hj), Store.read_at, Option.some.injEq] at atByte
    exact atByte.symm
  have lt : p + i < (save s q).val.length := by rw [savedLength]; omega
  rw [Store.read_at, file, List.getElem?_eq_getElem lt]
  simp only [save, Slice.from_val, List.getElem_ofFn, Option.map_some, Option.getD_some]
  change Store.queue (file s) (writes q) (p + i) % 256 = _
  rw [← h, Nat.mod_eq_of_lt (valid _ (List.getElem_mem hj))]

def Away (pos : Nat) (q : Queue) :=
  ∀ w ∈ writes q, w.offset + w.bytes.length ≤ pos ∨ pos + 8 ≤ w.offset

theorem savedAddend (s : Bytes) (prior tail : Queue) (loc : Locate) (k : Std.U32)
    (rs : List Rela) (q pos x : Nat) (fits : pos + 8 ≤ s.val.length)
    (disjoint : Separated loc k rs q pos) (away : Away pos tail)
    (before : Store.read (Store.queue (file s) (writes prior)) pos 8 = octets 8 x)
    (small : x < modulus 8) :
    field (save s (prior ++ adds loc k rs ++ tail)) pos 8 =
      rs.foldl (update loc k q) x := by
  let y := rs.foldl (update loc k q) x
  have staged := stagedBytes loc k q pos rs disjoint _ x before
  have eq : Store.read
      (Store.queue (file s) (writes (prior ++ adds loc k rs ++ tail))) pos 8 = octets 8 y := by
    simp only [writes, List.map_append, Store.queue_append]
    exact (Store.read_frame _ _ _ _ away).trans staged
  have read := saved s _ pos (octets 8 y) fits (validOctets 8 y) eq
  rw [fieldEq _ _ _ (by simpa using fits)]
  exact (congrArg value read).trans (octetsValue 8 y (foldBound loc k rs q x small))

/-- No bound on the offset is needed for an empty table. Otherwise the
write-range check for the final queued write supplies the bound. -/
private theorem savedLast (s : Bytes) (prior : Queue) (p : Nat) (bs : List Nat)
    (valid : ∀ b ∈ bs, b < 256) (allowed : Allowed s (prior ++ put p bs)) :
    Store.read (file (save s (prior ++ put p bs))) p bs.length = bs := by
  by_cases empty : bs = []
  · subst bs; rfl
  let last : Store.Write := ⟨p, bs⟩
  have queueEq : writes (prior ++ put p bs) = writes prior ++ [last] := by
    simp [writes, put, empty, last]
  have fits := (allowed last (by rw [queueEq]; simp)).1
  apply saved s _ _ bs fits valid
  rw [queueEq, Store.queue_append, Store.queue_cons, Store.queue_nil]
  exact Store.read_write _ last

theorem savedTable (s : Bytes) (prior : Queue) (t : Tags) (a : Area) (sites : List Std.U64)
    (allowed : Allowed s (prior ++ publication t a (data sites))) :
    Store.read (file (save s (prior ++ publication t a (data sites))))
      a.offset.val (data sites).length = data sites := by
  rw [publication, ← List.append_assoc] at allowed ⊢
  exact savedLast _ _ _ _ (validBytes 8 false _) allowed

#print axioms savedAddend
#print axioms savedTable
end Relr.Extracted.Edit
