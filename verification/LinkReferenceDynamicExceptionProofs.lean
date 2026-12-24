import LinkReferenceDynamicRelrProofs
import LinkReferenceDynamicLibc

/-! A compiler may place a zR FDE after a zPLR FDE and reuse the
earlier ordinary CIE. Relocating the exception records as a group
preserves the function, LSDA, handlers and CFA program of each row. -/
namespace LinkReference.Dynamic.Exceptions
open LinkObjects LinkObjects.Unwind Relr.Elf

variable {rs : List Record} {k : Nat} {r : Record} {bases : LinkPlan.Layout}

theorem positionAt (h : rs[k]? = some r) (p : Nat) :
    (position p rs)[k]? = some {r with off := p+((rs.take k).map recordBytes).sum} := by
  induction rs generalizing k p with
  | nil => simp at h
  | cons a rest ih =>
    cases k with
    | zero => simp at h; simp [position,h]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp [position,ih h,Nat.add_assoc]

private theorem mapAt {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    {x : α} (made : xs.mapM f = .ok ys) (atK : xs[k]? = some x) :
    ∃ y, f x = .ok y ∧ ys[k]? = some y := by
  induction xs generalizing k ys with
  | nil => simp at atK
  | cons a xs ih =>
    rw [List.mapM_cons] at made
    obtain ⟨b,first,made⟩ := bind_read made
    obtain ⟨bs,more,made⟩ := bind_read made
    cases made
    cases k with
    | zero => simp at atK; subst x; exact ⟨b,first,rfl⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at atK ⊢
      exact ih more atK

/-- The physical position of an exception record depends only on
the preceding groups' extent and earlier records of this language.
Its references still identify the original code and table. -/
theorem groupedRecord {lang : Language} {slots : List Slot}
    {plain : List Frames.Record} {start base ordinal : Nat} {e : Expected}
    (ok : place (grouped lang slots plain rs start) base bases ordinal = .ok e)
    (input : rs[k]? = some r) :
    ∃ out code data, e.records[k]? = some out ∧ Frames.retain bases r.frame = some code ∧
      bases.find? (·.id == r.table) = some data ∧
      out.row = ⟨code.span,base+(start+ordinarySize plain+32+((rs.take k).map recordBytes).sum)⟩ ∧
      out.lsda = data.address+r.addend ∧ out.instructions = code.instructions := by
  unfold place grouped at ok
  simp only at ok
  split at ok
  · split at ok
    · obtain ⟨rows,placed,ok⟩ := bind_read ok
      cases ok
      obtain ⟨out,done,idx⟩ := mapAt placed (positionAt input _)
      unfold placeRecord at done
      simp only at done
      split at done
      · next code body =>
        split at done
        · next data table =>
          obtain ⟨_,_,done⟩ := bind_read done
          obtain ⟨_,_,done⟩ := bind_read done
          cases done
          exact ⟨_,code,data,idx,body,table,rfl,rfl,rfl⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end LinkReference.Dynamic.Exceptions
