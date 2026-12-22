import LinkCandidateOrdinary

/-! In the ordinary path a drifted section records only changed hashes.
Hash offsets are relative to the original patch blob. An absent slot
requests no update, even when the newly computed hash is nonzero. -/
namespace LinkPatch.Builder.Row
open Aeneas Aeneas.Std Result PatchPolicy Admission Cache

def note (base : Nat) (v : Option Std.Usize) (prior now : Std.U64) : List Stored.Note :=
  ((v.filter fun _ => now != prior).map fun pos => ⟨base + pos.val,now.val⟩).toList

theorem matched (base : Nat) (v : Option Std.Usize) (a : Std.U64) : note base v a a = [] := by
  cases v <;> simp [note]

def refresh (base : Nat) (f : PatchCache.PatchHashFieldOffsets)
    (p : Previous) (r : Row) :=
  note base f.section p.sechash r.sec.sechash ++
    note base f.relocation_window p.winhash r.sec.winhash

variable {r : Row} {c : Columns} {o : Locations}

def changed (r : Row) (c : Columns) (o : Locations) :=
  Stored.updates o.base ⟨c.hash.val,addressOf r.blob.sechash_off o.hash⟩ r.sec.sechash.val

theorem field (bound : Bound r c o) (stable : r.sec.winhash = c.window) :
    ∃ f, PatchCache.PatchBlobView.impl.hash_field_offsets r.blob r.id = ok (some f) ∧
      refresh o.base f c.previous r = changed r c o := by
  obtain ⟨f,call,offset,_⟩ := Cache.fields bound.left bound.right bound.fits bound.room
  refine ⟨f,call,?_⟩
  have positive := bound.relative
  simp only [refresh,Columns.previous,stable,matched,List.append_nil,changed,Stored.updates,addressOf]
  unfold note
  cases pick : f.section <;> cases slot : o.hash <;>
    simp [pick,slot] at offset positive
  · simp
  · rename_i a s
    have ne := Nat.ne_of_gt positive
    by_cases hit : r.sec.sechash = c.hash
    · simp [hit]
    · have other : c.hash.val ≠ r.sec.sechash.val :=
        fun h => hit (UScalar.eq_of_val_eq h.symm)
      simp [hit,ne,other,offset]

theorem bounded (ok : Bound r c o) {n} (mem : n ∈ changed r c o) :
    n.offset ≤ Std.Usize.max := by
  have limit := ok.absolute
  unfold changed Stored.updates addressOf at mem
  cases h : o.hash with
  | none => simp [h] at mem
  | some s =>
    simp only [h,Option.map_some,Option.getD_some] at mem
    split at mem
    · contradiction
    · cases List.mem_singleton.mp mem
      exact limit s (by simp [h])

theorem updated (ok : Bound r c o) {pair}
    (placed : r.job = some pair) (stored : c.flag.val &&& 128 = 0)
    (stable : r.sec.winhash = c.window) :
    (r.project c o).notes = changed r c o := by
  by_cases kind : Stored.mode c.flag.val = 0
  · by_cases hit : r.sec.sechash.val = c.hash.val
    · simp [Stored.Input.notes,project,record,changed,hit,Stored.updates]
    · simp [Stored.Input.notes,project,record,changed,Stored.updates,placed,kind,hit,stored,stable]
  · simp [Stored.Input.notes,project,record,kind,changed,ok.sparse kind,Stored.updates,addressOf]

theorem quietNotes (c : Columns) (r : Row) (o : Locations)
    (skip : quiet c.previous r.sec) : (r.project c o).notes = [] := by
  simp only [Stored.Input.notes]
  split
  · rename_i h
    simp only [project,record,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Stored.mode] at h
    obtain ⟨⟨⟨_,kind⟩,miss⟩,stored⟩ := h
    simp [quiet,Columns.previous,stored,Cache.translate,Cache.mode,kind,UScalar.eq_equiv] at skip
    exact absurd skip.2.2 miss
  · rfl

end LinkPatch.Builder.Row
#print axioms LinkPatch.Builder.Row.field
#print axioms LinkPatch.Builder.Row.bounded
#print axioms LinkPatch.Builder.Row.updated
#print axioms LinkPatch.Builder.Row.quietNotes
