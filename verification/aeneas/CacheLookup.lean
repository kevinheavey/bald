import InputCacheStore
import Straight

/-! When a link takes the tables of an object from the cache: only if the entry has the size, the times, the counts
and the hash of the symbol table that the link read, and only if each name stays inside the string table. The path is
the one that the index was asked for, and `CacheStage` says what the checksum of the tables adds. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
namespace CacheLookup
open bald_input_cache_store bald_input_cache_lookup
variable {σ : Type} [Foreign σ]

private theorem cast_val (v : Std.U32) : (UScalar.cast .Usize v).val = v.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

/-- **An entry about another object is refused.** -/
theorem belongs_exact (e : bald_input_cache_format.EntryView (σ := σ)) (key : bald_input_cache_format.Key) (o : Object) :
    ∃ b, belongs e key o = ok b ∧ (b = true ↔ e.size = o.size ∧ e.mtime_ns = key.mtime_ns ∧ e.stamp = key.stamp ∧ e.nsyms.val = o.count.val ∧
      e.first_global.val = o.first_global.val ∧ e.strtab_len = o.strtab_len ∧ e.symtab_hash = o.symtab_hash) := by
  have same : ∀ (a : Std.U32) (b : Std.Usize), UScalar.cast .Usize a = b ↔ a.val = b.val := fun a b =>
    ⟨fun h => by rw [← h,cast_val],fun h => UScalar.eq_of_val_eq (by rw [cast_val,h])⟩
  simp only [belongs,lift,bind_ok,same]
  split_ifs <;> exact ⟨_,rfl,by simp_all⟩

private theorem saturated (a b : Std.Usize) : (core.num.Usize.saturating_add a b).val = min Std.Usize.max (a.val + b.val) := by
  have top : UScalar.max .Usize = Std.Usize.max := by scalar_tac
  have : (core.num.Usize.saturating_add a b).val = (BitVec.ofNat UScalarTy.Usize.numBits (min (UScalar.max .Usize) (a.val + b.val))).toNat := rfl
  rw [this,BitVec.toNat_ofNat,top]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by scalar_tac))

private theorem zipped {A B : Type} (a : Slice A) (b : Slice B) : ∀ (r n : Nat), n + r = a.val.length → a.val.length = b.val.length →
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair (IteratorSliceIter A) (IteratorSliceIter B)).Yields
      ⟨⟨a,n⟩,⟨b,n⟩⟩ ((a.val.drop n).zip (b.val.drop n)) := by
  intro r
  induction r with
  | zero =>
    intro n total len
    rw [List.drop_eq_nil_of_le (by omega),List.zip_nil_left]
    refine .nil (t := ⟨⟨a,n⟩,⟨b,n⟩⟩) ?_
    change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
    have : ¬ n < a.len.val := by simp; omega
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,dite_eq_right this,bind_ok]
    rfl
  | succ r ih =>
    intro n total len
    have ha : n < a.val.length := by omega
    have hb : n < b.val.length := by omega
    rw [List.drop_eq_getElem_cons ha,List.drop_eq_getElem_cons hb,List.zip_cons_cons]
    refine .cons (t := ⟨⟨a,n+1⟩,⟨b,n+1⟩⟩) ?_ (ih (n+1) (by omega) len)
    change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
    have ta : n < a.len.val := ha
    have tb : n < b.len.val := hb
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,dite_eq_left ta,dite_eq_left tb,bind_ok]
    rfl

/-- A name of `len` bytes at `at_` and the byte after it are inside a string table. An empty name is always inside. -/
def Inside (table : Std.Usize) (at_ : Nat) (len : Std.U32) : Prop := len = 0#u32 ∨ min Std.Usize.max (at_ + len.val) < table.val

/-- **Cached name lengths are taken only if every name is inside the string table.** `place` says where a symbol's name is. -/
theorem bounds_exact {T F : Type} (fn : core.ops.function.Fn F T Std.U32) (f : F) (place : T → Std.U32) (globals : Slice bald_input_facts.member.GsymMeta)
    (symbols : Slice T) (table : Std.Usize) (call : ∀ s ∈ symbols.val, fn.call f s = ok (place s)) :
    ∃ b, names_in_bounds fn globals symbols f table = ok b ∧
      (b = true ↔ globals.val.length = symbols.val.length ∧ ∀ p ∈ globals.val.zip symbols.val, Inside table (place p.2).val p.1.len) := by
  by_cases len : globals.val.length = symbols.val.length
  swap
  · have : ¬ globals.len = symbols.len := fun h => len (by have := congrArg UScalar.val h; simpa using this)
    exact ⟨false,by simp only [names_in_bounds,this,ite_false],by simp [len]⟩
  have same : globals.len = symbols.len := UScalar.eq_of_val_eq (by simpa using len)
  let ok_ : bald_input_facts.member.GsymMeta × T → Bool := fun p => decide (p.1.len = 0#u32 ∨ (core.num.Usize.saturating_add (UScalar.cast .Usize (place p.2)) (UScalar.cast .Usize p.1.len)) < table)
  have asked : ∀ p ∈ globals.val.zip symbols.val,
      (names_in_bounds.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2GsymMetaShared3TBool fn).negate.call_mut (f,table) p = ok (!ok_ p,(f,table)) := by
    rintro ⟨m,s⟩ mem
    have run := call s (List.of_mem_zip mem).2
    simp only [core.ops.function.FnMut.negate,names_in_bounds.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2GsymMetaShared3TBool.call_mut,ok_]
    by_cases zero : m.len = 0#u32
    · simp [zero]; rfl
    · simp [zero,run,lift]; rfl
  have all := zipped globals symbols globals.val.length 0 (by omega) len
  rw [List.drop_zero,List.drop_zero] at all
  obtain ⟨j,found,_⟩ := all.find _ (f,table) (fun p => !ok_ p) asked
  refine ⟨((globals.val.zip symbols.val).find? fun p => !ok_ p).isNone,?_,?_⟩
  · have start : core.slice.Slice.iter globals = ok ⟨globals,0⟩ := rfl
    have pair : Iterator.zip.trait_default (IteratorSliceIter bald_input_facts.member.GsymMeta) (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter T)
        ⟨globals,0⟩ symbols = ok ⟨⟨globals,0⟩,⟨symbols,0⟩⟩ := by
      simp only [Iterator.zip.trait_default,Iterator.zip.default,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    simp only [names_in_bounds,same,ite_true,start,pair,bind_ok]
    have all_ : Iterator.all.default (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair (IteratorSliceIter bald_input_facts.member.GsymMeta) (IteratorSliceIter T))
        (names_in_bounds.closure.Insts.CoreOpsFunctionFnMutTuplePairShared2GsymMetaShared3TBool fn) ⟨⟨globals,0⟩,⟨symbols,0⟩⟩ (f,table) =
          ok (((globals.val.zip symbols.val).find? fun p => !ok_ p).isNone,j) :=
      (Straight.pass found _).trans rfl
    exact (Straight.pass all_ _).trans rfl
  · simp only [Option.isNone_iff_eq_none,List.find?_eq_none,Bool.not_eq_true',Bool.not_eq_false,len,true_and,ok_,decide_eq_true_eq]
    refine forall₂_congr fun p _ => or_congr Iff.rfl ?_
    change (core.num.Usize.saturating_add _ _).val < table.val ↔ _
    rw [show (core.num.Usize.saturating_add (UScalar.cast .Usize (place p.2)) (UScalar.cast .Usize p.1.len)).val = min Std.Usize.max ((place p.2).val + p.1.len.val) by
      rw [← cast_val (place p.2),← cast_val p.1.len]; exact saturated _ _]

#print axioms belongs_exact
#print axioms bounds_exact
end CacheLookup
