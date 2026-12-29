import PartialLoop
import UnwindFields

/-! The personality function that a compact record names. Bald keeps the symbols that it has found by their place, since most records of an object name the
same one. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open UnwindFinish (step_eq)
open UnwindRecord UnwindFields
open bald_macho_input (PointerSymbols MachoObject)
namespace UnwindPerson

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ]

/-- What was found before is right. -/
structure Valid (σ : Type) [Foreign σ] (m : MachoObject) (ps : PointerSymbols) : Prop where
  first : ∀ p, ps.first = some p → MachoObject.symbol_at (σ := σ) m p.1.1 p.1.2 = ok p.2
  others : ∀ h, ps.others = some h → ∀ e ∈ h.entries, MachoObject.symbol_at (σ := σ) m e.1.1 e.1.2 = ok e.2

theorem pair_eq {a b : bald_macho_ids.InputSectionId × Std.U64} (h : core.tuple.PartialEqPair.eq bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId
    core.cmp.PartialEqU64 a b = ok true) : a = b := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  simp only [core.tuple.PartialEqPair.eq,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId,
    bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,step_eq,bind_ok] at h
  split at h
  · next yes =>
    have one : a1 = b1 := of_decide_eq_true yes
    have two : a2 = b2 := by simpa [core.cmp.PartialEqU64] using h
    rw [one,two]
  · simp at h

theorem known_run {m : MachoObject} {ps ps' : PointerSymbols} (valid : Valid σ m ps) {k a s} (h : PointerSymbols.known (σ := σ) ps m k a = ok (s,ps')) :
    Valid σ m ps' ∧ MachoObject.symbol_at (σ := σ) m k a = ok s := by
  unfold PointerSymbols.known at h
  obtain ⟨⟨⟨initial,symbol⟩,back⟩,first,h⟩ := bound h
  have firsts : MachoObject.symbol_at (σ := σ) m initial.1 initial.2 = ok symbol ∧ ∀ x, back x = some x := by
    unfold core.option.Option.get_or_insert_with at first
    split at first
    · next x is =>
      simp only [ok.injEq,Prod.mk.injEq] at first
      obtain ⟨rfl,rfl⟩ := first
      exact ⟨valid.first _ is,fun _ => rfl⟩
    · obtain ⟨x,made,first⟩ := bound first
      simp only [ok.injEq,Prod.mk.injEq] at first
      obtain ⟨rfl,rfl⟩ := first
      simp only [PointerSymbols.known.closure.Insts.CoreOpsFunctionFnOnceTuplePairPairInputSectionIdU64OptionSymbolId,
        PointerSymbols.known.closure.Insts.CoreOpsFunctionFnOnceTuplePairPairInputSectionIdU64OptionSymbolId.call_once] at made
      obtain ⟨_,at_,made⟩ := bound made
      simp only [ok.injEq,Prod.mk.injEq] at made
      obtain ⟨rfl,rfl⟩ := made
      exact ⟨at_,fun _ => rfl⟩
  obtain ⟨b,test,h⟩ := bound h
  split at h
  · next yes =>
    have same := pair_eq (yes ▸ test)
    simp only [ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨⟨fun p is => ?_,valid.others⟩,by rw [← same] at firsts; exact firsts.1⟩
    simp only [firsts.2,Option.some.injEq] at is
    subst is; exact firsts.1
  · obtain ⟨⟨known,back1⟩,table,h⟩ := bound h
    have tables : (∀ e ∈ known.entries, MachoObject.symbol_at (σ := σ) m e.1.1 e.1.2 = ok e.2) ∧ ∀ x, back1 x = some x := by
      unfold core.option.Option.get_or_insert_with at table
      split at table
      · next x is =>
        simp only [ok.injEq,Prod.mk.injEq] at table
        obtain ⟨rfl,rfl⟩ := table
        exact ⟨valid.others _ is,fun _ => rfl⟩
      · obtain ⟨x,made,table⟩ := bound table
        simp only [ok.injEq,Prod.mk.injEq] at table
        obtain ⟨rfl,rfl⟩ := table
        simp only [P.Insts.CoreOpsFunctionFnOnceTupleHashMapKVRandomStateGlobal,P.Insts.CoreOpsFunctionFnOnceTupleHashMapKVRandomStateGlobal.call_once,
          std.collections.hash.map.HashMapKVRandomStateGlobal.new,ok.injEq] at made
        subst made
        exact ⟨by simp,fun _ => rfl⟩
    obtain ⟨⟨e,entry_back⟩,entry,h⟩ := bound h
    obtain ⟨⟨symbol1,insert_back⟩,insert,h⟩ := bound h
    have h := ok_injective h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    unfold std.collections.hash.map.HashMap.entry at entry
    obtain ⟨n,placed,entry⟩ := bound entry
    simp only [ok.injEq,Prod.mk.injEq] at entry
    obtain ⟨rfl,rfl⟩ := entry
    suffices MachoObject.symbol_at (σ := σ) m k a = ok symbol1 ∧ ∀ g ∈ (insert_back symbol1).entries, MachoObject.symbol_at (σ := σ) m g.1.1 g.1.2 = ok g.2 by
      refine ⟨⟨fun p is => ?_,fun t is => ?_⟩,this.1⟩
      · simp only [firsts.2,Option.some.injEq] at is
        subst is; exact firsts.1
      · simp only [tables.2,Option.some.injEq] at is
        subst is; exact this.2
    cases n with
    | none =>
      simp only [std.collections.hash.map.Entry.or_insert_with] at insert
      obtain ⟨v,at_,insert⟩ := bound insert
      simp only [ok.injEq,Prod.mk.injEq] at insert
      obtain ⟨rfl,rfl⟩ := insert
      have at_ : MachoObject.symbol_at (σ := σ) m k a = ok v := at_
      refine ⟨at_,fun g mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact at_
      · exact tables.1 g mem
    | some n =>
      have here : ∀ (l : List ((bald_macho_ids.InputSectionId × Std.U64) × Option bald_macho_ids.SymbolId)) (n : Nat), std.collections.hash.map.place
          (Pair.Insts.CoreCmpEq bald_macho_ids.InputSectionId.Insts.CoreCmpEq core.cmp.EqU64) (k,a) l = ok (some n) → ∃ v, l[n]? = some ((k,a),v) := by
        intro l
        induction l with
        | nil => intro n h; simp [std.collections.hash.map.place] at h
        | cons x l ih =>
          intro n h
          obtain ⟨key,v⟩ := x
          unfold std.collections.hash.map.place at h
          obtain ⟨yes,test,h⟩ := bound h
          split at h
          · next is =>
            subst is
            obtain rfl : 0 = n := by simpa using h
            have same : (k,a) = key := pair_eq test
            exact ⟨v,by rw [same]; rfl⟩
          · obtain ⟨m,more,h⟩ := bound h
            cases m with
            | none => simp at h
            | some m =>
              obtain rfl : m+1 = n := by simpa using h
              obtain ⟨w,is⟩ := ih m more
              exact ⟨w,by simpa using is⟩
      obtain ⟨v,at_⟩ := here _ _ placed
      simp only [std.collections.hash.map.Entry.or_insert_with,at_,ok.injEq,Prod.mk.injEq] at insert
      obtain ⟨rfl,rfl⟩ := insert
      have old := tables.1 _ (List.mem_of_getElem? at_)
      refine ⟨old,fun g mem => ?_⟩
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact tables.1 g mem
      · exact old

/-- The symbol that the field of `r` names: by its number, or as the one at an address of a section. -/
def Names (σ : Type) [Foreign σ] (m : MachoObject) (d : Slice Std.U8) (r : bald_macho_types.RelocationInfo) (s : bald_macho_ids.SymbolId) : Prop :=
  if external r then UScalar.val s = number r else ∃ p, MachoObject.pointed d r = ok (some p) ∧ MachoObject.symbol_at (σ := σ) m p.1 p.2 = ok (some s)

theorem find_run {m : MachoObject} {d : Slice Std.U8} {r} {ps ps' : PointerSymbols} (valid : Valid σ m ps) {s} (h : PointerSymbols.find (σ := σ) ps m d r = ok (s,ps')) :
    Valid σ m ps' ∧ ∀ y, s = some y → Names σ m d r y := by
  obtain ⟨b,isExt,ext⟩ := extern_is r
  obtain ⟨n,num,isn⟩ := number_is r
  unfold PointerSymbols.find at h
  simp only [isExt,num,step_eq,bind_ok] at h
  split at h
  · next yes =>
    simp only [bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,step_eq,bind_ok,ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨valid,fun y is => ?_⟩
    obtain rfl := Option.some.inj is
    unfold Names; rw [ite_eq_left (ext.mp yes)]; exact isn
  · next no =>
    obtain ⟨o,pointed,h⟩ := bound h
    cases o with
    | none =>
      simp only [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq,bind_ok,ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨valid,by simp⟩
    | some p =>
      simp only [core.option.Try.branch,step_eq,bind_ok] at h
      obtain ⟨valid',at_⟩ := known_run valid h
      refine ⟨valid',fun y is => ?_⟩
      subst is
      unfold Names; rw [ite_eq_right fun e => no (ext.mpr e)]; exact ⟨p,pointed,at_⟩

/-- The key of the personality function that the field at `i` names: its name, or the symbol itself if no other object sees it. -/
def Keyed (σ : Type) [Foreign σ] (self : CuResolver) (names : bald_macho_names.ObjectNames) (i : Nat) (key : bald_macho_names.SymbolKey) : Prop :=
  ∃ m r s y, self.objects.val[UScalar.val self.object_index]? = some m ∧ (∃ i' : Std.Usize, i'.val = i ∧ CuResolver.relocation self i' = ok (some r)) ∧
    Names σ m self.bytes r s ∧ m.symbols.val[UScalar.val s]? = some y ∧
    key = if y.n_type.val%2 = 1 then .Name (names ⟨self.object_index,s⟩) else .Local ⟨self.object_index,s⟩

/-- **The personality function of a record** at `i`: none if it names none, or else its number, counted from one. -/
theorem personality_run {self : CuResolver} {i : Std.Usize} {indices names} {ps ps' : PointerSymbols} {p : Std.U32} (near : i.val+32 ≤ Std.Usize.max)
    (valid : ∀ m, self.objects.val[UScalar.val self.object_index]? = some m → Valid σ m ps)
    (h : CuResolver.personality (σ := σ) self i indices names ps = ok (.Ok p,ps')) :
    (∀ m, self.objects.val[UScalar.val self.object_index]? = some m → Valid σ m ps') ∧
      ((∃ j : Std.Usize, j.val = i.val+16 ∧ CuResolver.relocation self j = ok none) ∧ p.val = 0 ∨
        ∃ key, Keyed σ self names (i.val+16) key ∧ ∃ o, std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_macho_names.SymbolKey)
          bald_macho_names.SymbolKey.Insts.CoreCmpEq indices key = ok o ∧ p.val = o.elim 0 (UScalar.val ·+1)) := by
  unfold CuResolver.personality at h
  obtain ⟨j,add,wrap,isj⟩ := Straight.plusSize i 16#usize (by change i.val+16 ≤ _; omega)
  have isj : j.val = i.val+16 := isj
  obtain ⟨j',run,h⟩ := bound h
  obtain rfl : j = j' := (ok_injective (run.symm.trans (by first | exact add | simp only [lift,wrap]))).symm
  obtain ⟨o,rel,h⟩ := bound h
  cases o with
  | none =>
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨valid,.inl ⟨⟨j,isj,rel⟩,rfl⟩⟩
  | some r =>
    simp only [bald_macho_ids.ObjectId.index,step_eq,bind_ok] at h
    obtain ⟨m,at_,h⟩ := bound h
    have at_ := at_slice at_
    rw [wide] at at_
    obtain ⟨⟨s,ps1⟩,found,h⟩ := bound h
    obtain ⟨valid',named⟩ := find_run (valid m at_) found
    have valids : ∀ m', self.objects.val[UScalar.val self.object_index]? = some m' → Valid σ m' ps1 := fun m' is => by
      rw [at_] at is; obtain rfl := Option.some.inj is; exact valid'
    cases s with
    | none => obtain ⟨_,_,h⟩ := bound h; simp at h
    | some s =>
      simp only [bald_macho_ids.InputSymbolId.new,bald_macho_ids.SymbolId.index,step_eq,bind_ok] at h
      obtain ⟨y,row,h⟩ := bound h
      have row := PartialLoop.got y row
      rw [wide] at row
      obtain ⟨ex,isExt,h⟩ := bound h
      simp only [bald_macho_types.Nlist64.is_ext,lift,step_eq,bind_ok,ok.injEq] at isExt
      subst isExt
      simp only [bald_macho_names.ObjectNames.get,step_eq,bind_ok] at h
      obtain ⟨key,made,h⟩ := bound h
      have bit : ∀ b : BitVec 8, (b &&& 1#8 ≠ 0#8 ↔ b.toNat % 2 = 1) := by decide
      have isKey : key = if y.n_type.val%2 = 1 then .Name (names ⟨self.object_index,s⟩) else .Local ⟨self.object_index,s⟩ := by
        have := bit y.n_type.bv
        unfold bald_macho_names.SymbolKey.new at made
        split at made
        · next yes =>
          have one : y.n_type.val%2 = 1 := this.mp (by simpa [bald_macho_types.N_EXT,UScalar.eq_equiv_bv_eq] using yes)
          rw [ite_eq_left one]; exact (ok_injective made).symm
        · next no =>
          have one : ¬ y.n_type.val%2 = 1 := fun one => no (by have := this.mpr one; simpa [bald_macho_types.N_EXT,UScalar.eq_equiv_bv_eq] using this)
          rw [ite_eq_right one]; exact (ok_injective made).symm
      have keyed : Keyed σ self names (i.val+16) key := ⟨m,r,s,y,at_,⟨j,isj,rel⟩,named s rfl,row,isKey⟩
      obtain ⟨o,get,h⟩ := bound h
      cases o with
      | none =>
        simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨valids,.inr ⟨key,keyed,_,get,rfl⟩⟩
      | some n =>
        simp only [bald_macho_ids.PersonalityId.get,step_eq,bind_ok] at h
        obtain ⟨top,shift,h⟩ := bound h
        have most : top.val = 3 := by
          rw [UnwindEncoding.personalityBits,UnwindEncoding.personalityShift] at shift
          have shift : ok top = ok 3#u32 := shift.symm.trans (by rfl)
          rw [ok_injective shift]; rfl
        split at h
        · obtain ⟨_,_,h⟩ := bound h
          obtain ⟨_,_,h⟩ := bound h
          simp at h
        · next few =>
          have few : UScalar.val n < 3 := by rw [← most]; exact Nat.lt_of_not_le few
          obtain ⟨q,add,wrap,isq⟩ := Straight.plus32 n 1#u32 (by change UScalar.val n+1 ≤ _; scalar_tac)
          simp only [add,wrap,lift,step_eq,bind_ok,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          exact ⟨valids,.inr ⟨key,keyed,_,get,isq⟩⟩

#print axioms personality_run
end UnwindPerson
