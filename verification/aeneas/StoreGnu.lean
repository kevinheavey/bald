import StoreLink

/-! GNU mode keeps to `StoreLink.Rule`: the name of an input decides its section, and its class too if GNU ld's own script
does not write the section. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open OutputLookup
open StoreInput StoreLink
namespace StoreGnu

/-- GNU mode's lookup. No GNU_MBIND section gets here. -/
noncomputable def gnu : Lookup where
  Key := Slice Std.U8 × Option Class
  same := inferInstance
  lld := false
  get := fun out x => out.get_or_add true x.called x.look x.kind
  key := fun x => key true x.called (cls x.look (typed x.called x.kind))
  keyOf := keyOf true
  kind := fun x => typed x.called x.kind
  Fit := fun x => x.look.val &&& 16777216 = 0 ∧ x.look.bv &&& spread.bv ||| x.flags.bv &&& spread.bv = x.flags.bv &&& spread.bv ∧
    (statement x.called = true ∨ x.flags.bv &&& 2#64 ||| x.look.bv &&& 2#64 = x.look.bv &&& 2#64)

theorem typed_empty {n : Slice Std.U8} {k : Std.U32} (h : typed n k = 8#u32) : k = 8#u32 := by
  unfold typed at h
  split at h
  · exact absurd h (by decide)
  split at h
  · exact absurd h (by decide)
  split at h
  · exact absurd h (by decide)
  · exact h

private theorem took_key {old new : OutputSection} {x : Item} {offset : Std.U64} (t : Took false old new x offset)
    (fit : statement x.called = true ∨ x.flags.bv &&& 2#64 ||| x.look.bv &&& 2#64 = x.look.bv &&& 2#64) (same : keyOf true old = gnu.key x) : keyOf true new = keyOf true old := by
  unfold keyOf gnu key at same
  obtain ⟨called,classes⟩ := Prod.mk.inj same
  unfold keyOf key
  rw [t.called]
  cases st : statement old.name with
  | true => simp
  | false =>
    rw [← show old.name = x.called from called,st] at classes
    replace fit := fit.resolve_left (by rw [← show old.name = x.called from called,st]; simp)
    simp only [Bool.and_false,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at classes ⊢
    refine congrArg (fun c => (old.name,some c)) ?_
    unfold cls at classes ⊢
    obtain ⟨fl,no,em⟩ := Class.mk.inj classes
    have flags : new.flags &&& apart = old.flags &&& apart := by
      have cut : ∀ y : BitVec 64, y &&& apart.bv = (y &&& ~~~48#64) &&& apart.bv := fun y => by rw [BitVec.and_assoc]; congr 1
      have fl' : old.flags.bv &&& apart.bv = x.look.bv &&& apart.bv := (UScalar.eq_equiv_bv_eq _ _).mp fl
      rw [UScalar.eq_equiv_bv_eq]
      show new.flags.bv &&& apart.bv = old.flags.bv &&& apart.bv
      rw [cut new.flags.bv,show new.flags.bv &&& ~~~48#64 = lasting old.flags ||| lasting (x.flags &&& gain false) from t.flags]
      show ((old.flags.bv &&& ~~~48#64) ||| ((x.flags.bv &&& spread.bv) &&& ~~~48#64)) &&& apart.bv = _
      rw [BitVec.and_comm _ apart.bv,BitVec.and_or_distrib_left,BitVec.and_comm apart.bv,BitVec.and_comm apart.bv,← cut,← cut,fl',
        BitVec.and_assoc,show spread.bv &&& apart.bv = 2#64 by decide]
      have two : x.look.bv &&& 2#64 = (x.look.bv &&& apart.bv) &&& 2#64 := by rw [BitVec.and_assoc]; congr 1
      have small : (x.flags.bv &&& 2#64) ||| (x.look.bv &&& apart.bv) = ((x.flags.bv &&& 2#64) ||| (x.look.bv &&& 2#64)) ||| (x.look.bv &&& apart.bv) := by
        rw [BitVec.or_assoc]; congr 1; rw [two]
        ext i h; simp only [BitVec.getElem_or,BitVec.getElem_and]; cases x.look.bv[i] <;> cases apart.bv[i] <;> simp
      rw [BitVec.or_comm,small,fit,two]
      ext i h; simp only [BitVec.getElem_or,BitVec.getElem_and]; cases x.look.bv[i] <;> cases apart.bv[i] <;> simp
    have kind : new.sh_type = old.sh_type := by
      rw [t.kind]; split
      · rename_i e
        rw [e] at em; rw [e]
        exact typed_empty (n := old.name) (UScalar.eq_of_val_eq (by simpa using em.symm))
      · rfl
    rw [flags,kind]

theorem gnu_rule : Rule gnu := by
  refine ⟨fun out past x st room fit => ?_,fun _ _ _ _ fit t h => took_key t fit.2.2 h,fun _ _ h => typed_empty h⟩
  obtain ⟨i,mid,run,table,order,_,size⟩ := step true out ⟨x.called,x.look,x.kind,fit.1⟩ st.table room
  have pick := get_exact true out x.called x.look x.kind st.table room
  unfold Picks at pick
  split at pick
  · rename_i k found
    obtain ⟨i',call,rfl⟩ := pick
    rw [show out.get_or_add true x.called x.look x.kind = ok (i,mid) from run] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using call)
    obtain ⟨low,hit,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    obtain ⟨h,m,mem,_⟩ := st.holds i.val _ (List.getElem?_eq_getElem low)
    refine ⟨i,mid,_,run,st.table,rfl,Nat.le_succ _,order,List.getElem?_eq_getElem low,
      ⟨h.packed,h.align,h.empty,fun all _ => h.stored ?_ all,by rw [h.flags]⟩,(takes_iff _ _ _ _).mp hit,fun _ _ _ e => e,
      fun _ s h => ⟨s,h,rfl⟩,fun t h => ?_,fun h => by rw [List.getElem?_eq_getElem low] at h; cases h⟩
    · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem,by simpa⟩)
    · rw [List.getElem?_eq_getElem low] at h; cases h; exact ⟨rfl,rfl⟩
  · obtain ⟨i',mid',call,here,mode,⟨s,secs,fresh⟩,table⟩ := pick
    rw [show out.get_or_add true x.called x.look x.kind = ok (i,mid) from run] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using call)
    refine ⟨i,mid,s,run,table,mode,size,order,by rw [secs,here]; simp,new_awaits st here ?_ fresh.size fresh.align (fun h => by rw [fresh.kind]; exact h),?_,
      only_new secs here,grows_new secs,fun t h => (by rw [here,List.getElem?_eq_none (Nat.le_refl _)] at h; cases h),fun _ => ?_⟩
    · refine Eq.trans (congrArg (· ||| (x.flags.bv &&& spread.bv)) ?_) fit.2.1
      rcases fresh.flags with f | f
      · have : s.flags.bv = x.look.bv &&& 0x90000407#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
        rw [this,BitVec.and_assoc]; rfl
      · have : s.flags.bv = x.look.bv &&& 0x90000607#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
        rw [this,BitVec.and_assoc]; rfl
    · show keyOf true s = _
      unfold keyOf; rw [fresh.called,fresh_class fresh fit.1]; rfl
    · rcases fresh.flags with f | f
      · have : s.flags.bv = x.look.bv &&& 0x90000407#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
        rw [this,BitVec.and_assoc]; rfl
      · have : s.flags.bv = x.look.bv &&& 0x90000607#64 := by apply BitVec.eq_of_toNat_eq; simpa using f
        rw [this,BitVec.and_assoc]; rfl

/-- The sections of every x86-64 link in GNU mode without a linker script. -/
theorem gnu_laid {out last : OutSecs} {xs : List Item} {ps : List (OutputSectionId × Std.U64)} (f : Filled gnu (Serial false) out xs ps last)
    (start : Start out) (room : xs.length < 2^32) (fit : ∀ x ∈ xs, x.look = x.flags ∧ x.flags.val &&& 16777216 = 0) : Laid gnu last (places xs ps) :=
  filled_laid gnu_rule f start room (fun x m => by
    obtain ⟨same,plain⟩ := fit x m
    exact ⟨by rw [same]; exact plain,by rw [same]; simp,.inr (by rw [same]; simp)⟩) fun _ _ _ _ _ => serial_puts _ _ _ _

#print axioms gnu_rule
#print axioms gnu_laid
end StoreGnu
