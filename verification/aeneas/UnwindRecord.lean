import UnwindEncoding

/-! The encoding of a function's entry, with the place of its record in `__eh_frame` if that has the rules. These theorems are about what Bald accepts. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindMerge (Item)
open UnwindFinish (step_eq)
namespace UnwindRecord

set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

theorem bound {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by rwa [bind_ok] at h⟩
  | vis e k => simp at h
  | div => simp at h

/-- The first round of a loop that ends. -/
theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    body x = ok (.done y) ∨ ∃ x', body x = ok (.cont x') ∧ loop body x' = ok y := by
  rw [loop.eq_1] at h
  obtain ⟨c,run,h⟩ := bound h
  cases c with
  | done z => simp only [ok.injEq] at h; subst h; exact .inl run
  | cont x' => exact .inr ⟨x',run,h⟩

/-- The value of `Result`'s `?` when it goes on. -/
theorem continues {α E : Type} {r : core.result.Result α E} {cf} (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ x, r = .Ok x ∧ cf = .Continue x) ∨ ∃ e, r = .Err e ∧ cf = .Break (.Err e) := by
  cases r with
  | Ok x => simp only [core.result.Result.Insts.CoreOpsTry.branch,ok.injEq] at h; exact .inl ⟨x,rfl,h.symm⟩
  | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,ok.injEq] at h; exact .inr ⟨e,rfl,h.symm⟩

/-- And when it stops: the error stays one. -/
theorem stops {α E S T : Type} {e : E} {s s' : S} {t t' : T} {x : α}
    (h : Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame E) (.Err e))
      (fun r => ok (r,s,t)) = ok (.Ok x,s',t')) : False := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq] at h

/-! ## The search for a frame -/

private abbrev byAddress := core.slice.Slice.binary_search_by_key.compare
  Frames.offset.closure.Insts.CoreOpsFunctionFnMutTupleShared2FdeU64 core.cmp.OrdU64

theorem compared (address : Std.U64) (f : bald_macho_unwind.Fde) :
    (byAddress address).call_mut () f = ok (compare f.address.val address.val,()) := by
  change (do let (k,s) ← ok (f.address,()); let c ← core.cmp.OrdU64.cmp k address; ok (c,s)) = _
  simp only [uncurry,step_eq,bind_ok,core.cmp.OrdU64]

/-- What the bisection finds has the address. -/
theorem searched {s : Slice bald_macho_unwind.Fde} {address : Std.U64} {i : Std.Usize} : ∀ (size base : Nat) (b : base+size ≤ s.val.length),
    core.slice.Slice.binary_search_by.search (byAddress address) s () base size b = ok (.Ok i) →
    ∃ h : i.val < s.val.length, s.val[i.val].address = address := by
  intro size
  induction size using Nat.strong_induction_on with
  | ind size ih =>
    intro base b h
    unfold core.slice.Slice.binary_search_by.search at h
    split at h
    · next more =>
      obtain ⟨⟨c,u⟩,_,h⟩ := bound h
      exact ih _ (by omega) _ _ h
    · split at h
      · next last =>
        obtain ⟨⟨c,u⟩,run,h⟩ := bound h
        have is := (compared address _).symm.trans run
        simp only [ok.injEq,Prod.mk.injEq] at is
        simp only [uncurry] at h
        cases c with
        | eq =>
          simp only [ok.injEq,core.result.Result.Ok.injEq] at h
          subst h
          exact ⟨by simp; omega,UScalar.eq_of_val_eq (by simpa [Nat.compare_eq_eq] using is.1)⟩
        | lt => simp at h
        | gt => simp at h
      · simp at h

/-- It finds the address if a record has it. -/
theorem missed {s : Slice bald_macho_unwind.Fde} (sorted : s.val.Pairwise fun f g => f.address.val ≤ g.address.val) {address : Std.U64} {i : Std.Usize} :
    ∀ (size base : Nat) (b : base+size ≤ s.val.length), core.slice.Slice.binary_search_by.search (byAddress address) s () base size b = ok (.Err i) →
    ∀ j (h : j < s.val.length), base ≤ j → j < base+size → s.val[j].address ≠ address := by
  have order : ∀ i j (hi : i < s.val.length) (hj : j < s.val.length), i ≤ j → s.val[i].address.val ≤ s.val[j].address.val := fun i j hi hj le => by
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact List.pairwise_iff_getElem.mp sorted i j hi hj lt
    · exact Nat.le_refl _
  intro size
  induction size using Nat.strong_induction_on with
  | ind size ih =>
    intro base b h j hj low high is
    unfold core.slice.Slice.binary_search_by.search at h
    split at h
    · next more =>
      obtain ⟨⟨c,u⟩,run,h⟩ := bound h
      have cs := (compared address _).symm.trans run
      simp only [ok.injEq,Prod.mk.injEq] at cs
      obtain ⟨rfl,_⟩ := cs
      have mid : base+size/2 < s.val.length := by omega
      by_cases gt : compare s.val[base+size/2].address.val address.val = .gt
      · simp only [gt,ite_true] at h
        have := Nat.compare_eq_gt.mp gt
        refine ih _ (by omega) _ _ h j hj low ?_ is
        rcases Nat.lt_or_ge j (base+size/2) with lt | ge
        · omega
        · have := order _ _ mid hj ge; rw [is] at this; omega
      · simp only [gt,ite_false] at h
        have le : s.val[base+size/2].address.val ≤ address.val := Nat.le_of_not_lt fun lt => gt (Nat.compare_eq_gt.mpr lt)
        rcases Nat.lt_or_ge j (base+size/2) with lt | ge
        · have := order _ _ hj mid (by omega)
          rw [is] at this
          exact ih _ (by omega) _ _ h _ mid (by omega) (by omega) (UScalar.eq_of_val_eq (by omega))
        · exact ih _ (by omega) _ _ h j hj ge (by omega) is
    · split at h
      · next last =>
        obtain ⟨⟨c,u⟩,run,h⟩ := bound h
        have cs := (compared address _).symm.trans run
        simp only [ok.injEq,Prod.mk.injEq] at cs
        obtain rfl : j = base := by omega
        have : c = .eq := by rw [← cs.1,is]; exact Nat.compare_eq_eq.mpr rfl
        subst this
        simp [uncurry] at h
      · omega

/-- The search finds a record of the address, and only fails if there is none. -/
theorem offset_run {fr fr' : Frames} {address : Std.U64} {r : Option Std.U32} (h : Frames.offset fr address = ok (r,fr')) :
    fr'.fdes = fr.fdes ∧ (∀ o, r = some o → ∃ f ∈ fr.fdes.val, f.address = address ∧ f.offset = o) ∧
      (r = none → fr.fdes.val.Pairwise (fun f g => f.address.val ≤ g.address.val) → ∀ f ∈ fr.fdes.val, f.address ≠ address) := by
  have search : ∀ (next : Std.Usize → Result Std.Usize) {k : Result (Option Std.U32 × Frames)}, k = (do
      let r ← core.slice.Slice.binary_search_by_key Frames.offset.closure.Insts.CoreOpsFunctionFnMutTupleShared2FdeU64 core.cmp.OrdU64 fr.fdes address ()
      let o1 ← core.result.Result.ok r
      let cf ← core.option.Try.branch o1
      match cf with
      | .Continue val => do
        let i ← next val
        let f ← Slice.index_usize fr.fdes val
        ok (some f.offset,{ fr with next := i })
      | .Break residual => do
        let o2 ← core.option.FromResidual.from_residual Std.U32 residual
        ok (o2,fr)) → k = ok (r,fr') → fr'.fdes = fr.fdes ∧ (∀ o, r = some o → ∃ f ∈ fr.fdes.val, f.address = address ∧ f.offset = o) ∧
      (r = none → fr.fdes.val.Pairwise (fun f g => f.address.val ≤ g.address.val) → ∀ f ∈ fr.fdes.val, f.address ≠ address) := by
    rintro next k rfl h
    obtain ⟨found,run,h⟩ := bound h
    cases found with
    | Err _ =>
      simp only [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,step_eq,bind_ok,ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨rfl,by simp,fun _ sorted f mem => ?_⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
      exact missed sorted _ _ _ run j hj (Nat.zero_le _) (by omega)
    | Ok i =>
      obtain ⟨inside,at_⟩ := searched _ _ _ run
      simp only [core.result.Result.ok,core.option.Try.branch,step_eq,bind_ok] at h
      obtain ⟨n,_,h⟩ := bound h
      have index : Slice.index_usize fr.fdes i = ok fr.fdes.val[i.val] := by
        simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem inside]
      simp only [index,step_eq,bind_ok,ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,fun o is => ⟨_,List.getElem_mem inside,at_,Option.some.inj is⟩,by simp⟩
  unfold Frames.offset at h
  obtain ⟨first,get,h⟩ := bound h
  cases first with
  | none => exact search _ rfl h
  | some f =>
    simp only at h
    split at h
    · next same =>
      obtain ⟨n,_,h⟩ := bound h
      obtain ⟨g,index,h⟩ := bound h
      simp only [ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have at_ : ∀ {f : bald_macho_unwind.Fde}, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_macho_unwind.Fde) fr.fdes fr.next = ok (some f) →
          fr.fdes.val[fr.next.val]? = some f := fun h => by
        simpa [core.slice.Slice.get,Slice.getElem?_Usize_eq] using h
      have at_ := at_ get
      have : g = f := by
        simp only [Slice.index_usize,Slice.getElem?_Usize_eq,at_,ok.injEq] at index; exact index.symm
      subst this
      exact ⟨rfl,fun o is => ⟨_,List.mem_of_getElem? at_,same,Option.some.inj is⟩,by simp⟩
    · exact search _ rfl h

/-! ## The encoding -/

/-- The mode that leads to `__eh_frame`. -/
def dwarf (arch : bald_macho_core.Arch64) : Nat := match arch with | .Arm64 => 3 | .X86_64 => 4

theorem mode_run (arch : bald_macho_core.Arch64) : ∃ m, dwarf_mode arch = ok m ∧ m.val = dwarf arch*2^24 := by
  cases arch
  · exact ⟨_,rfl,by simp [bald_macho_types.UNWIND_ARM64_MODE_DWARF,dwarf]⟩
  · exact ⟨_,rfl,by simp [bald_macho_types.UNWIND_X86_64_MODE_DWARF,dwarf]⟩

/-- What an entry's encoding says: the personality, whether there is an exception table, and either the compiler's bits or the place of a frame. -/
structure Coded (arch : bald_macho_core.Arch64) (enc person : Nat) (lsda : Bool) (fdes : List bald_macho_unwind.Fde) (address : Nat) (code : Nat) : Prop where
  small : code < 2^31
  person : code/2^28%4 = person
  lsda : code/2^30%2 = lsda.toNat
  /-- A record without rules leads to the function's frame, if there is one and the entry would say anything else. -/
  rule : (code/2^24%16 = dwarf arch ∧ (enc/2^24%16 = dwarf arch ∨ enc%2^28 = 0) ∧ ∃ f ∈ fdes, f.address.val = address ∧
      code%2^24 = if f.offset.val < 2^24 then f.offset.val else 0) ∨
    (code%2^28 = enc%2^28 ∧ enc/2^24%16 ≠ dwarf arch ∧ (enc%2^28 = 0 → code ≠ 0 →
      fdes.Pairwise (fun f g => f.address.val ≤ g.address.val) → ∀ f ∈ fdes, f.address.val ≠ address))

theorem without_run {self : CuResolver} {arch : bald_macho_core.Arch64} {c d : Std.U32} {off : Std.U64} {fr fr' : Frames} (none_ : c.val%2^28 = 0)
    (h : CuResolver.without_rules self arch c off fr = ok (d,fr')) : fr'.fdes = fr.fdes ∧ d.val/2^28 = c.val/2^28 ∧
      ((d.val/2^24%16 = dwarf arch ∧ ∃ f ∈ fr.fdes.val, f.address.val = off.val+self.base.val ∧
          d.val%2^24 = if f.offset.val < 2^24 then f.offset.val else 0) ∨
        (d.val = c.val ∧ (fr.fdes.val.Pairwise (fun f g => f.address.val ≤ g.address.val) → ∀ f ∈ fr.fdes.val, f.address.val ≠ off.val+self.base.val))) := by
  have sum := U64.checked_add_bv_spec off self.base
  obtain ⟨m,isMode,ism⟩ := mode_run arch
  unfold CuResolver.without_rules at h
  cases add : Std.U64.checked_add off self.base with
  | none =>
    rw [add] at sum
    simp only [lift,step_eq,bind_ok,add,ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨rfl,rfl,.inr ⟨rfl,fun _ f _ is => ?_⟩⟩
    have := f.address.hBounds
    simp only at sum
    scalar_tac
  | some address =>
    rw [add] at sum
    simp only [lift,step_eq,bind_ok,add] at h
    obtain ⟨⟨o,fr2⟩,searched,h⟩ := bound h
    obtain ⟨keeps,finds,misses⟩ := offset_run searched
    cases o with
    | none =>
      simp only [uncurry,ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨keeps,rfl,.inr ⟨rfl,fun sorted f mem is => misses rfl sorted f mem (UScalar.eq_of_val_eq (by simp only at sum; omega))⟩⟩
    | some o =>
      obtain ⟨m',again,h⟩ := bound h
      obtain rfl : m = m' := by rw [isMode] at again; simpa using again
      have both : (c ||| m).val = c.val+m.val := by
        have mode : m.val < 2^28 := by rw [ism]; cases arch <;> simp [dwarf]
        have eq : c.val = 2^28*(c.val/2^28) := by omega
        rw [UScalar.val_or,eq,← Nat.two_pow_add_eq_or_of_lt mode]
      obtain ⟨d',defer,high,low,_⟩ := UnwindEncoding.deferred_finds (c ||| m) o
      simp only [uncurry,lift,defer,step_eq,bind_ok,ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨f,mem,at_,rfl⟩ := finds o rfl
      rw [both,ism] at high
      have modes : dwarf arch = 3 ∨ dwarf arch = 4 := by cases arch <;> simp [dwarf]
      exact ⟨keeps,by omega,.inl ⟨by omega,f,mem,by rw [at_]; simp only at sum; omega,low⟩⟩

theorem encoding_run {self : CuResolver} {arch : bald_macho_core.Arch64} {enc person code : Std.U32} {lsda : Bool} {off : Std.U64} {fr fr' : Frames}
    (three : person.val ≤ 3) (h : CuResolver.encoding self arch enc person lsda off fr = ok (.Ok code,fr')) :
    fr'.fdes = fr.fdes ∧ Coded arch enc.val person.val lsda fr.fdes.val (off.val+self.base.val) code.val := by
  obtain ⟨c,link,isc⟩ := UnwindEncoding.linked_value enc person lsda three
  obtain ⟨m,isMode,ism⟩ := mode_run arch
  have mask : (c &&& bald_macho_types.UNWIND_MODE_MASK).val = c.val/2^24%16*2^24 := by
    have value : bald_macho_types.UNWIND_MODE_MASK.val = (2^4-1)*2^24 := by simp [bald_macho_types.UNWIND_MODE_MASK]
    rw [UScalar.val_and,value]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow,
      show (16 : Nat) = 2^4 from rfl,Nat.testBit_mod_two_pow]
    by_cases low : 24 ≤ i
    · simp only [low,decide_true,Bool.true_and,Nat.sub_add_cancel low]; rw [Bool.and_comm]
    · simp [low]
  have cs : c.val/2^24%16 = enc.val/2^24%16 := by rw [isc]; omega
  have one := Bool.toNat_le lsda
  unfold CuResolver.encoding at h
  rw [show (linked enc person lsda) = ok c from link] at h
  simp only [lift,step_eq,bind_ok,isMode] at h
  have sum := U64.checked_add_bv_spec off self.base
  split at h
  · next other =>
    have other : enc.val/2^24%16 ≠ dwarf arch := fun same => by
      have : c &&& bald_macho_types.UNWIND_MODE_MASK = m := UScalar.eq_of_val_eq (by rw [mask,ism,cs,same])
      simp [this] at other
    have rules : (c &&& RULES).val = c.val%2^28 := by rw [UnwindEncoding.rules_value]; exact UnwindEncoding.low28 c
    split at h
    · next none_ =>
      have none_ : enc.val%2^28 = 0 := by rw [none_] at rules; rw [isc] at rules; simp at rules; omega
      split at h
      · -- The search for a frame.
        obtain ⟨⟨d,fr1⟩,run,h⟩ := bound h
        simp only [uncurry,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨keeps,high,⟨mode,f,mem,at_,low⟩ | ⟨same,misses⟩⟩ := without_run (by rw [isc]; omega) run
        · exact ⟨keeps,by omega,by omega,by omega,.inl ⟨mode,.inr none_,f,mem,at_,low⟩⟩
        · rw [same]
          exact ⟨keeps,by omega,by omega,by omega,.inr ⟨by omega,other,fun _ _ => misses⟩⟩
      · next zero =>
        simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨rfl,by rw [isc]; omega,by rw [isc]; omega,by rw [isc]; omega,.inr ⟨by rw [isc]; omega,other,fun _ some_ => absurd (by simpa using zero) some_⟩⟩
    · next some_ =>
      simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,by rw [isc]; omega,by rw [isc]; omega,by rw [isc]; omega,.inr ⟨by rw [isc]; omega,other,fun none_ => absurd (UScalar.eq_of_val_eq (by rw [rules,isc]; simp; omega)) some_⟩⟩
  · next same =>
    have same : enc.val/2^24%16 = dwarf arch := by
      have : c &&& bald_macho_types.UNWIND_MODE_MASK = m := UScalar.eq_of_val_eq (by simpa using same)
      have := congrArg UScalar.val this
      rw [mask,ism,cs] at this
      omega
    cases add : Std.U64.checked_add off self.base with
    | none =>
      rw [add] at h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      simp at h
    | some address =>
      rw [add] at h sum
      obtain ⟨⟨o,fr1⟩,searched,h⟩ := bound h
      obtain ⟨keeps,finds,_⟩ := offset_run searched
      cases o with
      | none =>
        obtain ⟨_,_,h⟩ := bound h
        simp at h
      | some o =>
        obtain ⟨d,defer,high,low,_⟩ := UnwindEncoding.deferred_finds c o
        simp only [uncurry,defer,step_eq,bind_ok,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨f,mem,at_,rfl⟩ := finds o rfl
        refine ⟨keeps,by rw [isc] at high; omega,by rw [isc] at high; omega,by rw [isc] at high; omega,
          .inl ⟨by rw [isc] at high; omega,.inl same,f,mem,by rw [at_]; simp only at sum; omega,low⟩⟩

/-! ## The personality -/

theorem personality_small {self : CuResolver} {at_ : Std.Usize} {indices names} {ps ps' : bald_macho_input.PointerSymbols} {p : Std.U32}
    (h : CuResolver.personality (σ := σ) self at_ indices names ps = ok (.Ok p,ps')) : p.val ≤ 3 := by
  unfold CuResolver.personality at h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨o,_,h⟩ := bound h
  cases o with
  | none =>
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
    rw [← h.1]; simp
  | some r =>
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨⟨o,_⟩,_,h⟩ := bound h
    cases o with
    | none => obtain ⟨_,_,h⟩ := bound h; simp at h
    | some _ =>
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨_,_,h⟩ := bound h
      obtain ⟨o,_,h⟩ := bound h
      cases o with
      | none =>
        simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
        rw [← h.1]; simp
      | some i =>
        obtain ⟨n,_,h⟩ := bound h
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
          have few : n.val < 3 := by rw [← most]; exact Nat.lt_of_not_le few
          obtain ⟨q,add,wrap,isq⟩ := Straight.plus32 n 1#u32 (by scalar_tac)
          simp only [add,wrap,lift,step_eq,bind_ok,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
          rw [← h.1,isq]; simp; omega

#print axioms encoding_run
end UnwindRecord
