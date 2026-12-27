import CommonPack
import LinkStorageLoop
import LinkSlotLookup

/-! Install a block of ordinary COMMON addresses in the value column.
A slot update changes only its own global and preserves every other
address, including ones installed by earlier blocks. -/
open Aeneas Aeneas.Std Result ControlFlow Relr.Dynamic.Place
open CommonPack CommonPack.bald_input_types
namespace LinkReference.Storage
set_option maxHeartbeats 3000000

abbrev Values := Slice Std.U64
abbrev Offset := Std.U32 × Std.U64

def read (v : Values) (n : Nat) := v.val[n]?.map UScalar.val

def applyOffsets (base : Nat) (os : List Offset) (n : Nat) (old : Option Nat) :=
  os.foldl (fun r p => if p.1.val = n then some (base+p.2.val) else r) old

theorem resolved (b o : Std.U64) (small : b.val + o.val < bound) :
    ∃ y, CommonPack.value b o = ok y ∧ y.val = b.val + o.val := by
  obtain ⟨y,run,val⟩ := LinkRepair.Extracted.returns (UScalar.add_spec (x := b) (y := o)
    (by unfold bound at small; scalar_tac))
  have sum := UScalar.add_equiv b o
  rw [run] at sum
  have both : b + o = ok y ∧ lift (Std.U64.wrapping_add b o) = ok y :=
    ⟨run,congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr sum.2.2.symm)⟩
  exact ⟨y,by simp [CommonPack.value,both,SymbolValue.impl.resolved],val⟩

private theorem installed (it : core.slice.iter.Iter Offset) (os : List Offset)
    (trace : IteratorStream.Reads core.slice.iter.IteratorSliceIter.next it os)
    (v : Values) (b : Std.U64)
    (room : ∀ p ∈ os, p.1.val < v.val.length ∧ b.val + p.2.val < bound) :
    ∃ w, assign_values_loop it v b = ok w ∧ w.val.length = v.val.length ∧
      ∀ n, read w n = applyOffsets b.val os n (read v n) := by
  induction trace generalizing v with
  | nil stop =>
    refine ⟨v,?_,rfl,fun _ => rfl⟩
    unfold assign_values_loop
    rw [loop.eq_def]
    simp [assign_values_loop.body,stop]
  | @cons i j p ps step _ ih =>
    obtain ⟨g,o⟩ := p
    obtain ⟨inside,small⟩ := room _ List.mem_cons_self
    change g.val < v.val.length at inside
    change b.val + o.val < bound at small
    obtain ⟨y,run,val⟩ := resolved b o small
    let k := UScalar.cast .Usize g
    have id : k.val = g.val := by simp [k]
    have store : assign_values_loop.body b i v = ok (cont (j,v.set k y)) := by
      simp [assign_values_loop.body,step,run,GlobalId.impl.index,
        Slice.update,k,inside,Slice.set,Slice.setAtNat]
    obtain ⟨w,tail,len,view⟩ := ih (v.set k y) (fun q h => by simpa using room q (List.mem_cons_of_mem _ h))
    refine ⟨w,?_,by simpa using len,?_⟩
    · unfold assign_values_loop at tail ⊢
      rw [loop.eq_def]
      simp only [store,bind_ok]
      exact tail
    · intro n
      rw [view]
      by_cases hit : g.val = n
      · subst n
        simp [read,applyOffsets,id,inside,val]
      · simp [read,applyOffsets,id,hit]

theorem assigned (v : Values) (b : Std.U64) (os : Slice Offset)
    (room : ∀ p ∈ os.val, p.1.val < v.val.length ∧ b.val + p.2.val < bound) :
    ∃ w, assign_values v b os = ok w ∧ w.val.length = v.val.length ∧
      ∀ n, read w n = applyOffsets b.val os.val n (read v n) := by
  simp only [assign_values,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact installed _ _ (IteratorStream.slice os) v b room

private theorem stores {g : Std.U32} {o : Nat} {os : List Offset}
    (consistent : ∀ p ∈ os, p.1 = g → p.2.val = o) (base : Nat) (old : Option Nat)
    (hit : (∃ p ∈ os, p.1 = g) ∨ old = some (base+o)) :
    applyOffsets base os g.val old = some (base+o) := by
  induction os generalizing old with
  | nil => simpa [applyOffsets] using hit
  | cons p ps ih =>
    have rest : ∀ q ∈ ps, q.1 = g → q.2.val = o := fun _ m => consistent _ (List.mem_cons_of_mem p m)
    by_cases matchId : p.1 = g
    · simp only [applyOffsets,List.foldl_cons,matchId,ite_true,consistent p List.mem_cons_self matchId]
      exact ih rest _ (.inr rfl)
    · have ne : p.1.val ≠ g.val := fun eq => matchId (UScalar.eq_of_val_eq eq)
      simp only [applyOffsets,List.foldl_cons,ite_eq_right ne]
      apply ih rest
      simpa [matchId] using hit

/-- Read the newly installed address through the actual lookup used by
the eager symbol loop. No hypothesis is needed on the old contents. -/
theorem fetched {v w : Values} {b : Std.U64} {os : Slice Offset} {g : Std.U32} {o : Nat}
    (run : assign_values v b os = ok w)
    (room : ∀ p ∈ os.val, p.1.val < v.val.length ∧ b.val + p.2.val < bound)
    (hit : ∃ p ∈ os.val, p.1 = g)
    (consistent : ∀ p ∈ os.val, p.1 = g → p.2.val = o) :
    ∃ y, _root_.Slots.bald_resolve_types.GlobalValues.impl.get ⟨w⟩ g = ok y ∧ y.val = b.val + o := by
  obtain ⟨u,call,_,view⟩ := assigned v b os room
  rw [run,Result.ok.injEq] at call
  subst u
  have eq := (view g.val).trans (stores consistent _ _ (.inl hit))
  obtain ⟨y,slot,value⟩ := Option.map_eq_some_iff.mp eq
  refine ⟨y,?_,value⟩
  rw [Slots.get]
  simp [Slots.index,alloc.vec.Vec.val,slot]

end LinkReference.Storage
