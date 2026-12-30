import MachoKnown

/-! What the table of known addresses says is true if each of its cells is. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
open bald_macho_known_addresses (KnownAddresses moved_to UNKNOWN)
namespace MachoKnownCells
open MachoTargets MachoKnown
set_option linter.unusedSimpArgs false

abbrev Place := bald_macho_core.Placement
abbrev Out := bald_macho_core.OutSec

/-- `m` is how far the section `s` moves to `p`. -/
def Moves (outs : List Out) (s : Sect) (p : Place) (m : Std.U64) : Prop :=
  ∃ out a, outs[p.out_sec.val]? = some out ∧ a.val = out.addr.val + p.offset.val ∧ a.val < 2^62 ∧ m = core.num.U64.wrapping_sub a s.addr

private theorem same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := Result.ok_injective h

/-- A cell says how far its section moved, or where its name is, or that it doesn't know. -/
structure Cells (K : KnownAddresses) (T : RelocTargetContext) : Prop where
  row : ∀ (o : bald_macho_ids.ObjectId) x, T.objects.val[o.val]? = some x → ∃ (r : Slice Std.U64) (places : Slice (Option Place)),
    bald_ragged_table.RaggedTable.get T.placements.entries (UScalar.cast .Usize o) = ok (some places) ∧
      bald_ragged_table.RaggedTable.get K.atoms (UScalar.cast .Usize o) = ok (some r) ∧
      ∀ (i : Nat) (m : Std.U64), r.val[i]? = some m → m = UNKNOWN ∨ ∃ s p, x.sections.val[i]? = some s ∧ places.val[i]? = some (some p) ∧ Moves T.out_secs.val s p m
  past : ∀ o : bald_macho_ids.ObjectId, T.objects.val[o.val]? = none → bald_ragged_table.RaggedTable.get K.atoms (UScalar.cast .Usize o) = ok none
  tag : ∀ (id : bald_macho_names.NameId) (a : Std.U64), (K.names.val : List Std.U64)[id.val]? = some a → a ≠ UNKNOWN →
    ∃ d, lookup T id = some d ∧ Put T d a.val

variable {K : KnownAddresses} {T : RelocTargetContext}

theorem moved_total (filled : Cells K T) (o k v) : ∃ a, moved_to K.atoms o k v = ok a := by
  cases x : T.objects.val[o.val]? with
  | none =>
    simp only [moved_to,bald_macho_ids.ObjectId.index,bind_ok,filled.past o x,core.option.Try.branch]
    exact ⟨_,rfl⟩
  | some y =>
    obtain ⟨r,places,_,got,_⟩ := filled.row o y x
    simp only [moved_to,bald_macho_ids.ObjectId.index,bind_ok,got,core.option.Try.branch,bald_macho_ids.InputSectionId.index,
      core.slice.Slice.get,core.slice.index.Usize.get]
    cases r[(UScalar.cast .Usize k : Std.Usize)]? with
    | none => simp only [bind_ok]; exact ⟨_,rfl⟩
    | some m => simp only [bind_ok,lift]; split <;> exact ⟨_,rfl⟩

theorem moved_is (filled : Cells K T) {o k s v u} (has : Has T o.val k.val s) (low : s.addr.val ≤ v.val) (small : v.val < 2^62)
    (run : moved_to K.atoms o k v = ok (some u)) : Put T (.Section o k v) u.val := by
  obtain ⟨x,obj,sect⟩ := has
  obtain ⟨r,places,there,got,cells⟩ := filled.row o x obj
  simp only [moved_to,bald_macho_ids.ObjectId.index,bind_ok,got,core.option.Try.branch,bald_macho_ids.InputSectionId.index,
    core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,wide] at run
  cases cell : r.val[k.val]? with
  | none => rw [cell] at run; simp [core.option.FromResidual.from_residual] at run
  | some m =>
    rw [cell] at run
    simp only [bind_ok] at run
    split at run
    · simp at run
    · rename_i known
      have is : core.num.U64.wrapping_add m v = u := by simpa [lift] using run
      rcases cells k.val m cell with old | ⟨s',p,sect',place,out,a,at_,va,fits,moves⟩
      · exact absurd old known
      · obtain rfl : s' = s := by
          rw [sect] at sect'
          exact (Option.some.inj sect').symm
        refine ⟨s',a.val,⟨x,obj,sect⟩,⟨p,out,?_,at_,va,fits⟩,low,small,?_⟩
        · simp only [bald_macho_core.MachoPlacements.get,bald_macho_ids.AtomId.impl.object,bald_macho_ids.AtomId.impl.section,
            bald_macho_ids.ObjectId.index,bald_macho_ids.InputSectionId.index,bind_ok,there,core.option.Try.branch,core.slice.Slice.get,
            core.slice.index.Usize.get,Slice.getElem?_Usize_eq,wide,place,core.option.Option.copied,core.option.OptionOption.flatten]
          rfl
        · rw [← is,moves]
          have one := UScalar.wrapping_add_val_eq (core.num.U64.wrapping_sub a s'.addr) v
          have two := UScalar.wrapping_sub_val_eq a s'.addr
          simp only [UScalar.size_def] at one two
          change (core.num.U64.wrapping_add _ _).val = _
          rw [show (core.num.U64.wrapping_add (core.num.U64.wrapping_sub a s'.addr) v).val = _ from one,
            show (core.num.U64.wrapping_sub a s'.addr).val = _ from two]
          change (_ % 2^64 + _) % 2^64 = _
          have : s'.addr.val < 2^64 := s'.addr.bv.isLt
          change ((a.val + (2^64 - s'.addr.val)) % 2^64 + v.val) % 2^64 = _
          omega

/-- So the table tells the truth. -/
theorem tells (filled : Cells K T) : Tells K T where
  moved _ _ _ _ _ has low small run := moved_is filled has low small run
  moves := moved_total filled
  named id := by
    simp only [KnownAddresses.name,bald_macho_names.NameId.index,bind_ok,core.slice.Slice.get,core.slice.index.Usize.get]
    cases (alloc.vec.Vec.deref K.names)[(UScalar.cast .Usize id : Std.Usize)]? with
    | none => simp only [core.option.Option.map,core.option.Option.filter,bind_ok]; exact ⟨_,rfl⟩
    | some a =>
      simp only [bind_ok,core.option.Option.map,core.option.Option.filter,core.sync.atomic.AtomicU64Align8U64.load,
        bald_macho_known_addresses.KnownAddresses.name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1AtomicU64Align8U64U64.call_once,
        bald_macho_known_addresses.KnownAddresses.name.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once]
      exact ⟨if ((a : Std.U64) != UNKNOWN) = true then some a else none,by simp⟩
  names id u run := by
    have cell : (K.names.val : List Std.U64)[id.val]? = some u ∧ u ≠ UNKNOWN := by
      simp only [KnownAddresses.name,bald_macho_names.NameId.index,bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq,wide,show (alloc.vec.Vec.deref K.names).val = K.names.val by simp [alloc.vec.Vec.deref]] at run
      cases at_ : K.names.val[id.val]? with
      | none => rw [at_] at run; simp [core.option.Option.map,core.option.Option.filter] at run
      | some a =>
        rw [at_] at run
        simp only [bind_ok,core.option.Option.map,core.option.Option.filter,core.sync.atomic.AtomicU64Align8U64.load,
          bald_macho_known_addresses.KnownAddresses.name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1AtomicU64Align8U64U64.call_once,
          bald_macho_known_addresses.KnownAddresses.name.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once] at run
        by_cases no : a = UNKNOWN
        · simp [no] at run
        · have : a = u := (by simpa using run : _ ∧ a = u).2
          exact ⟨by rw [this],this ▸ no⟩
    exact filled.tag id u cell.1 cell.2

#print axioms tells

end MachoKnownCells
