import IpltTable
import Straight

/-! The table that gives each indirect function a slot in `.igot` and `.iplt`. Every target has one slot, and every slot has one target. -/
open Aeneas Aeneas.Std Result
open bald_iplt_table bald_got_key
namespace IpltSlots

deriving instance DecidableEq for GotTarget

theorem eq_exact (a b : GotTarget) : GotTarget.Insts.CoreCmpPartialEqGotTarget.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b
  case Local.Local f x g y =>
    by_cases c : f = g <;>
      simp [c,GotTarget.Insts.CoreCmpPartialEqGotTarget.eq,bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq,
        bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,Discriminant.read_discriminant,GotTarget.read_discriminant]
  all_goals
    simp [GotTarget.Insts.CoreCmpPartialEqGotTarget.eq,bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq,
      Discriminant.read_discriminant,GotTarget.read_discriminant]

/-- The number of a target's slot. -/
def slot (t : IpltTable) (k : GotTarget) : Option Nat := ((t.slots.entries.find? fun e => decide (k = e.1)).map Prod.snd).map (·.val)

/-- The slots are the places of the targets in `keys`, from which the writer takes the resolvers. -/
structure Numbered (t : IpltTable) : Prop where
  once : t.keys.val.Nodup
  place : ∀ k i, slot t k = some i ↔ t.keys.val[i]? = some k

theorem numbered_default : Numbered ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩ := ⟨by simp,by simp [slot]⟩

/-- Adding a target gives it the next slot, unless it has one. The others keep theirs. -/
theorem try_add_exact {t : IpltTable} (h : Numbered t) (k : GotTarget) (room : t.keys.val.length < 2^32-1) :
    ∃ u, IpltTable.try_add t k = ok (true,u) ∧ Numbered u ∧ u.keys.val = (if k ∈ t.keys.val then t.keys.val else t.keys.val ++ [k]) ∧
      u.canonical = t.canonical ∧ u.resolver_words = t.resolver_words := by
  obtain ⟨⟨entries⟩,keys,canonical,words⟩ := t
  have known : (∃ i, slot ⟨⟨entries⟩,keys,canonical,words⟩ k = some i) ↔ k ∈ keys.val := by
    simp only [h.place,List.mem_iff_getElem?]
  have find := std.collections.hash.map.place.spec GotTarget.Insts.CoreCmpEq k entries (eq_exact k)
  cases at_ : entries.findIdx? (fun e => decide (k = e.1)) with
  | some n =>
    have mem : k ∈ keys.val := known.mp (by
      obtain ⟨lt,here,_⟩ := List.findIdx?_eq_some_iff_getElem.mp at_
      cases f : entries.find? fun e => decide (k = e.1) with
      | none => exact absurd here (by simpa using List.find?_eq_none.mp f _ (List.getElem_mem lt))
      | some e => exact ⟨e.2.val,by simp [slot,f]⟩)
    refine ⟨⟨⟨entries⟩,keys,canonical,words⟩,?_,h,by simp [mem],rfl,rfl⟩
    simp [IpltTable.try_add,std.collections.hash.map.HashMap.entry,find,at_,std.collections.hash.map.Entry.entries]
  | none =>
    have none_ : entries.find? (fun e => decide (k = e.1)) = none := by simpa using at_
    have fresh : k ∉ keys.val := fun mem => by
      obtain ⟨i,is⟩ := known.mpr mem
      simp [slot,none_] at is
    change keys.val.length < 2^32-1 at room
    have len_ : (alloc.vec.Vec.len keys).val = keys.val.length := by simp
    obtain ⟨r,cast_,spec⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (alloc.vec.Vec.len keys))
    obtain ⟨i,rfl,is⟩ := spec.1 (by rw [len_]; scalar_tac)
    obtain ⟨more,push,grown⟩ := Straight.result (alloc.vec.Vec.push_spec keys k (by scalar_tac))
    refine ⟨⟨⟨(k,i) :: entries⟩,more,canonical,words⟩,?_,⟨?_,?_⟩,by simp [fresh,grown],rfl,rfl⟩
    · simp [IpltTable.try_add,std.collections.hash.map.HashMap.entry,find,at_,std.collections.hash.map.Entry.entries,IpltSlotId.try_from_usize,cast_,
        core.result.Result.ok,core.option.Try.branch,std.collections.hash.map.VacantEntry.insert,push]
    · rw [grown]
      exact List.nodup_append.mpr ⟨h.once,by simp,fun a m b n => by simp at n; subst n; exact fun e => fresh (e ▸ m)⟩
    · intro j n
      have old := h.place j n
      change ((entries.find? fun e => decide (j = e.1)).map Prod.snd).map (·.val) = some n ↔ keys.val[n]? = some j at old
      simp only [slot,List.find?_cons]
      rw [grown]
      by_cases same : j = k
      · subst same
        simp only [decide_true,Option.map_some,Option.some.injEq,is,len_]
        constructor
        · rintro rfl; simp
        · intro found
          rcases Nat.lt_trichotomy n keys.val.length with lt | rfl | gt
          · rw [List.getElem?_append_left lt] at found
            exact absurd (List.mem_of_getElem? found) fresh
          · rfl
          · rw [List.getElem?_eq_none (by simp; omega)] at found; cases found
      · simp only [same,decide_false]
        rw [old]
        rcases Nat.lt_or_ge n keys.val.length with lt | ge
        · rw [List.getElem?_append_left lt]
        · rw [List.getElem?_eq_none ge,List.getElem?_append_right ge]
          constructor
          · intro x; cases x
          · intro x
            cases d : n-keys.val.length with
            | zero => rw [d] at x; exact absurd (Option.some.inj x).symm same
            | succ _ => rw [d] at x; simp at x

theorem byte_offset_exact (i : IpltSlotId) (size : Std.U64) (small : size.val ≤ 16) : ∃ n, IpltSlotId.byte_offset i size = ok n ∧ n.val = i.val*size.val := by
  have : i.val < 2^32 := i.bv.isLt
  have cast_ : (UScalar.cast .U64 i).val = i.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change i.val < 2^64; omega)
  have fits : (UScalar.cast .U64 i).val*size.val ≤ Std.U64.max := by
    rw [cast_]
    calc _ ≤ 2^32*16 := Nat.mul_le_mul (by omega) small
      _ ≤ _ := by scalar_tac
  obtain ⟨n,run,wrap,is⟩ := Straight.times64 (UScalar.cast .U64 i) size fits
  have both := And.intro run wrap
  refine ⟨n,?_,by rw [is,cast_]⟩
  simp only [IpltSlotId.byte_offset,IpltSlotId.get,bind_ok,lift,both]

#print axioms try_add_exact
#print axioms byte_offset_exact
end IpltSlots
