import TocWords

/-! ppc64 code finds its TOC pointer with `addis r2,r12,ha; addi r2,r2,lo` or `lis r2,ha; addi r2,r2,lo`. For a TOC
at an absolute address the first instruction becomes `lis r2`. Both halves' relocations see the same pair. -/
open Aeneas Aeneas.Std Result bald_ppc64_toc_setup RelocFields TocWords
namespace TocSetup
set_option linter.unusedSimpArgs false

/-- The pair whose high half is relocation `high` starts at byte `first`. -/
def Pair (big : Bool) (bytes : List Std.U8) (rows : Rows) (toc : Nat → Bool) (high first : Nat) : Prop :=
  ∃ ha lo, row rows high = some ha ∧ row rows (high + 1) = some lo ∧
    ha.kind = 252 ∧ lo.kind = 250 ∧ ha.sym = lo.sym ∧ lo.offset = (ha.offset + 4) % 2 ^ 64 ∧
    ha.addend = 0 ∧ lo.addend = 4 ∧ toc ha.sym = true ∧ first = place ha.offset ∧ first + 8 ≤ bytes.length ∧
    (word big bytes first / 65536 = 0x3c4c ∨ word big bytes first / 65536 = 0x3c40) ∧
    word big bytes (first + 4) / 65536 = 0x3842

variable {A T : Type} {abi : bald_elf_ppc64.Abi A} {big : Bool} (fields : Fields abi big)
  (inst : core.ops.function.Fn T Std.U32 Bool) (is_toc : T) (toc : Nat → Bool)
  (call : ∀ s, inst.call is_toc s = ok (toc s.val))

theorem ok_same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

include fields call in
theorem pair_at_exact (bytes : Slice Std.U8) (rows : Rows) (high : Std.Usize) :
    ∃ o, pair_at abi inst bytes rows high is_toc = ok o ∧
      ∀ f, o.map UScalar.val = some f ↔ Pair big bytes.val rows toc high.val f := by
  unfold pair_at
  obtain ⟨o,get,ov⟩ := get_exact rows high
  cases o with
  | none =>
    refine ⟨none,?_,fun f => ⟨fun h => by simp at h,fun ⟨ha,_,r,_⟩ => by rw [r] at ov; simp at ov⟩⟩
    simp only [get,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some ha =>
  have hr : row rows high.val = some (native ha) := ov.symm
  have top := inside rows _ hr
  obtain ⟨next,add,wadd,nv⟩ := Straight.plusSize high 1#usize (by change high.val + 1 ≤ _; omega)
  have nv : next.val = high.val + 1 := nv
  obtain ⟨o,get',ov⟩ := get_exact rows next
  rw [nv] at ov
  simp only [get,add,wadd,lift,bind_ok,core.option.Try.branch,get']
  cases o with
  | none =>
    refine ⟨none,?_,fun f => ⟨fun h => by simp at h,fun ⟨_,_,_,r,_⟩ => by rw [r] at ov; simp at ov⟩⟩
    simp only [bind_ok,core.option.FromResidual.from_residual]
  | some lo =>
  have lr : row rows (high.val + 1) = some (native lo) := ov.symm
  obtain ⟨hk,hkind,hkv⟩ := kind_exact ha
  obtain ⟨lk,lkind,lkv⟩ := kind_exact lo
  obtain ⟨hs,hsym,hsv⟩ := sym_exact ha
  obtain ⟨ls,lsym,lsv⟩ := sym_exact lo
  obtain ⟨first,insn,fv⟩ := insn_exact ha.r_offset
  have adj : (core.num.U64.wrapping_sub lo.r_offset ha.r_offset = 4#u64) ↔ (native lo).offset = ((native ha).offset + 4) % 2 ^ 64 := by
    have v : (core.num.U64.wrapping_sub lo.r_offset ha.r_offset).val = (lo.r_offset.val + (2 ^ 64 - ha.r_offset.val)) % 2 ^ 64 := by
      have := core.num.U64.wrapping_sub_val_eq lo.r_offset ha.r_offset
      rw [this,show UScalar.size .U64 = 2 ^ 64 by simp [UScalar.size,U64.size,U64.numBits]]
    have a := lo.r_offset.hmax
    have b := ha.r_offset.hmax
    change lo.r_offset.val < 2 ^ 64 at a
    change ha.r_offset.val < 2 ^ 64 at b
    change _ ↔ lo.r_offset.val = (ha.r_offset.val + 4) % 2 ^ 64
    constructor
    · intro h; rw [h] at v; change 4 = _ at v; omega
    · intro h; apply UScalar.eq_of_val_eq; rw [v]; change _ = 4; omega
  have ha0 : ha.r_addend = 0#i64 ↔ (native ha).addend = 0 :=
    ⟨fun h => by change ha.r_addend.val = 0; rw [h]; rfl,fun h => IScalar.eq_of_val_eq h⟩
  have lo4 : lo.r_addend = 4#i64 ↔ (native lo).addend = 4 :=
    ⟨fun h => by change lo.r_addend.val = 4; rw [h]; rfl,fun h => IScalar.eq_of_val_eq h⟩
  have k1 : hk = bald_elf_ppc64.R_PPC64_REL16_HA ↔ (native ha).kind = 252 := by
    rw [← hkv]; simp only [bald_elf_ppc64.R_PPC64_REL16_HA]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have k2 : lk = bald_elf_ppc64.R_PPC64_REL16_LO ↔ (native lo).kind = 250 := by
    rw [← lkv]; simp only [bald_elf_ppc64.R_PPC64_REL16_LO]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have k3 : hs = ls ↔ (native ha).sym = (native lo).sym := by
    rw [← hsv,← lsv]; exact ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩
  have named (f : Nat) : Pair big bytes.val rows toc high.val f ↔
      (native ha).kind = 252 ∧ (native lo).kind = 250 ∧ (native ha).sym = (native lo).sym ∧
      (native lo).offset = ((native ha).offset + 4) % 2 ^ 64 ∧ (native ha).addend = 0 ∧ (native lo).addend = 4 ∧
      toc (native ha).sym = true ∧ f = first.val ∧ f + 8 ≤ bytes.val.length ∧
      (word big bytes.val f / 65536 = 0x3c4c ∨ word big bytes.val f / 65536 = 0x3c40) ∧
      word big bytes.val (f + 4) / 65536 = 0x3842 := by
    rw [fv]
    constructor
    · rintro ⟨a,b,ra,rb,rest⟩
      obtain rfl : a = native ha := Option.some.inj (ra.symm.trans hr)
      obtain rfl : b = native lo := Option.some.inj (rb.symm.trans lr)
      exact rest
    · exact fun h => ⟨_,_,hr,lr,h⟩
  have none_ {m : Result (Option Std.Usize)} (run : m = ok none) (no : ∀ f, ¬ Pair big bytes.val rows toc high.val f) :
      ∃ o, m = ok o ∧ ∀ f, o.map UScalar.val = some f ↔ Pair big bytes.val rows toc high.val f :=
    ⟨none,run,fun f => ⟨fun h => by simp at h,fun h => absurd h (no f)⟩⟩
  simp only [hkind,lkind,hsym,lsym,bind_ok,call,insn,core.tuple.PartialEqPair.ne,bne_iff_ne,ne_eq]
  by_cases c1 : hk = bald_elf_ppc64.R_PPC64_REL16_HA
  swap
  · exact none_ (by rw [ite_eq_left c1]) fun f h => c1 (k1.mpr ((named f).mp h).1)
  rw [ite_eq_right (not_not.mpr c1)]
  by_cases c2 : lk = bald_elf_ppc64.R_PPC64_REL16_LO
  swap
  · exact none_ (by rw [ite_eq_left c2]) fun f h => c2 (k2.mpr ((named f).mp h).2.1)
  rw [ite_eq_right (not_not.mpr c2)]
  by_cases c3 : hs = ls
  swap
  · exact none_ (by rw [ite_eq_left c3]) fun f h => c3 (k3.mpr ((named f).mp h).2.2.1)
  rw [ite_eq_right (not_not.mpr c3)]
  by_cases c4 : core.num.U64.wrapping_sub lo.r_offset ha.r_offset = 4#u64
  swap
  · exact none_ (by rw [ite_eq_left c4]) fun f h => c4 (adj.mpr ((named f).mp h).2.2.2.1)
  rw [ite_eq_right (not_not.mpr c4)]
  have ne (x y : Std.I64) : liftFun2 core.cmp.impls.PartialEqI64.ne x y = ok (decide (x ≠ y)) := by
    simp [liftFun2,core.cmp.impls.PartialEqI64.ne]
  simp only [ne,bind_ok]
  by_cases c5 : ha.r_addend = 0#i64
  swap
  · exact none_ (by simp [c5]) fun f h => c5 (ha0.mpr ((named f).mp h).2.2.2.2.1)
  by_cases c6 : lo.r_addend = 4#i64
  swap
  · exact none_ (by simp [c5,c6]) fun f h => c6 (lo4.mpr ((named f).mp h).2.2.2.2.2.1)
  simp only [c5,c6,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,hsym,bind_ok,bind_tc_ok,call]
  cases c7 : toc hs.val with
  | false =>
    exact none_ (by simp only [Bool.false_eq_true,ite_false]) fun f h => by
      have := ((named f).mp h).2.2.2.2.2.2.1; rw [← hsv,c7] at this; simp at this
  | true =>
  have known : ∀ f, Pair big bytes.val rows toc high.val f ↔ f = first.val ∧ f + 8 ≤ bytes.val.length ∧
      (word big bytes.val f / 65536 = 0x3c4c ∨ word big bytes.val f / 65536 = 0x3c40) ∧
      word big bytes.val (f + 4) / 65536 = 0x3842 := fun f => (named f).trans
    ⟨fun h => h.2.2.2.2.2.2.2,fun h => ⟨k1.mp c1,k2.mp c2,k3.mp c3,adj.mp c4,ha0.mp c5,lo4.mp c6,by rw [← hsv]; exact c7,h⟩⟩
  simp only [ite_true,insn,bind_ok]
  have room := Std.Usize.checked_sub_bv_spec (Slice.len bytes) 8#usize
  have size : (Slice.len bytes).val = bytes.val.length := by simp
  cases sub : Std.Usize.checked_sub (Slice.len bytes) 8#usize with
  | none =>
    rw [sub] at room
    have : (Slice.len bytes).val < 8 := room
    exact none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f h => by have := ((known f).mp h).2.1; omega
  | some last =>
  rw [sub] at room
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  have lv : last.val + 8 = bytes.val.length := by have := room.1; have := room.2.1; omega
  simp only [bind_ok]
  by_cases c8 : first.val ≤ last.val
  swap
  · exact none_ (by rw [ite_eq_left (show first > last by change last.val < first.val; omega)])
      fun f h => by have := (known f).mp h; omega
  rw [ite_eq_right (show ¬ first > last by change ¬ last.val < first.val; omega)]
  have limit : bytes.val.length ≤ Std.Usize.max := bytes.property
  obtain ⟨second,add2,wadd2,sv⟩ := Straight.plusSize first 4#usize (by change first.val + 4 ≤ _; omega)
  have sv : second.val = first.val + 4 := sv
  obtain ⟨one,read1,v1⟩ := read_exact fields bytes first (by omega)
  obtain ⟨two,read2,v2⟩ := read_exact fields bytes second (by omega)
  rw [sv] at v2
  simp only [read1,add2,wadd2,read2,bind_ok]
  have top_is (w c : Std.U32) (h : c.val % 65536 = 0) : (w &&& 4294901760#u32) = c ↔ w.val / 65536 = c.val / 65536 := by
    have u := upper w
    exact ⟨fun e => by rw [e] at u; omega,fun e => UScalar.eq_of_val_eq (by omega)⟩
  have t1 := top_is one 1011613696#u32 (by decide)
  have t2 := top_is one 1010827264#u32 (by decide)
  have t3 := top_is two ADDI_R2_R2 (by simp [ADDI_R2_R2])
  have a3 : (ADDI_R2_R2).val / 65536 = 0x3842 := by simp [ADDI_R2_R2]
  rw [a3] at t3
  have t1 : (one &&& 4294901760#u32) = 1011613696#u32 ↔ one.val / 65536 = 0x3c4c := t1
  have t2 : (one &&& 4294901760#u32) = 1010827264#u32 ↔ one.val / 65536 = 0x3c40 := t2
  rw [v1] at t1 t2
  rw [v2] at t3
  have final : ∀ b : Bool, (b = true ↔ (word big bytes.val first.val / 65536 = 0x3c4c ∨ word big bytes.val first.val / 65536 = 0x3c40) ∧
      word big bytes.val (first.val + 4) / 65536 = 0x3842) →
      ∃ o, core.bool.Bool.then_some b first = ok o ∧ ∀ f, o.map UScalar.val = some f ↔ Pair big bytes.val rows toc high.val f := by
    intro b hb
    refine ⟨_,rfl,fun f => ?_⟩
    rw [known f]
    cases b with
    | true =>
      have := hb.mp rfl
      constructor
      · intro h; obtain rfl : first.val = f := by simpa using h
        exact ⟨rfl,by omega,this⟩
      · rintro ⟨rfl,_⟩; rfl
    | false =>
      constructor
      · intro h; simp at h
      · rintro ⟨rfl,_,h⟩; exact absurd (hb.mpr h) (by simp)
  split
  · rename_i e
    simp only [bind_ok,ite_true]
    exact final (decide (two &&& 4294901760#u32 = ADDI_R2_R2)) (by rw [decide_eq_true_iff,t3]; exact ⟨fun h => ⟨.inl (t1.mp e),h⟩,fun h => h.2⟩)
  · rename_i e
    simp only [bind_ok,ite_true]
    exact final (decide (two &&& 4294901760#u32 = ADDI_R2_R2)) (by rw [decide_eq_true_iff,t3]; exact ⟨fun h => ⟨.inr (t2.mp e),h⟩,fun h => h.2⟩)
  · rename_i e1 e2
    simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    exact final false (by
      constructor
      · intro h; simp at h
      · rintro ⟨h | h,_⟩
        · exact absurd (t1.mpr h) e1
        · exact absurd (t2.mpr h) e2)

/-- Relocation `index` is a half of the pair at `first`; `high` says which. -/
def Half (big : Bool) (bytes : List Std.U8) (rows : Rows) (toc : Nat → Bool) (index first : Nat) (high : Bool) : Prop :=
  if high = true then Pair big bytes rows toc index first else ∃ h, index = h + 1 ∧ Pair big bytes rows toc h first

include fields call in
theorem matching_exact (bytes : Slice Std.U8) (rows : Rows) (index : Std.Usize) :
    ∃ o, matching_pair abi inst bytes rows index is_toc = ok o ∧
      ∀ f high, (∃ p, o = some p ∧ p.1.val = f ∧ p.2 = high) ↔ Half big bytes.val rows toc index.val f high := by
  unfold matching_pair
  obtain ⟨o,get,ov⟩ := get_exact rows index
  have none_ {m : Result (Option (Std.Usize × Bool))} (run : m = ok none) (no : ∀ f high, ¬ Half big bytes.val rows toc index.val f high) :
      ∃ o, m = ok o ∧ ∀ f high, (∃ p, o = some p ∧ p.1.val = f ∧ p.2 = high) ↔ Half big bytes.val rows toc index.val f high :=
    ⟨none,run,fun f high => ⟨fun ⟨_,h,_⟩ => by simp at h,fun h => absurd h (no f high)⟩⟩
  -- The halves are told apart by their types.
  have kinds : ∀ f high, Half big bytes.val rows toc index.val f high →
      ∃ r, row rows index.val = some r ∧ r.kind = if high = true then 252 else 250 := by
    intro f high h
    cases high with
    | true => obtain ⟨a,_,ra,_,k,_⟩ := h; exact ⟨a,ra,k⟩
    | false =>
      simp only [Half,Bool.false_eq_true,ite_false] at h
      obtain ⟨i,e,_,b,_,rb,_,k,_⟩ := h
      exact ⟨b,by rw [e]; exact rb,k⟩
  simp only [get,bind_ok,core.option.Try.branch]
  cases o with
  | none =>
    refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f high h => ?_
    obtain ⟨_,r,_⟩ := kinds f high h
    rw [r] at ov; simp at ov
  | some r =>
  have hr : row rows index.val = some (native r) := ov.symm
  obtain ⟨k,run,kv⟩ := kind_exact r
  have kind : ∀ f high, Half big bytes.val rows toc index.val f high → k.val = if high = true then 252 else 250 := by
    intro f high h
    obtain ⟨r',a,b⟩ := kinds f high h
    obtain rfl := Option.some.inj (hr.symm.trans a)
    rw [kv]; exact b
  simp only [run,bind_ok]
  split
  · obtain ⟨o,ran,is⟩ := pair_at_exact fields inst is_toc toc call bytes rows index
    have off : ∀ f, ¬ Half big bytes.val rows toc index.val f false := fun f h => by exact absurd (kind f false h) (by decide)
    simp only [ran,bind_ok]
    cases o with
    | none =>
      refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f high h => ?_
      cases high with
      | false => exact off f h
      | true => have := (is f).mpr h; simp at this
    | some first =>
      refine ⟨_,by simp only [bind_ok]; rfl,fun f high => ?_⟩
      cases high with
      | false => exact ⟨fun ⟨p,e,_,b⟩ => by cases e; simp at b,fun h => absurd h (off f)⟩
      | true =>
        refine Iff.trans ?_ (is f)
        exact ⟨fun ⟨p,e,a,_⟩ => by cases e; exact congrArg some a,fun h => ⟨_,rfl,Option.some.inj h,by simp⟩⟩
  · have off : ∀ f, ¬ Half big bytes.val rows toc index.val f true := fun f h => by exact absurd (kind f true h) (by decide)
    by_cases pos : 0 < index.val
    swap
    · refine none_ (by rw [ite_eq_right (show ¬ index > 0#usize by change ¬ 0 < index.val; exact pos)]) fun f high h => ?_
      cases high with
      | true => exact off f h
      | false => simp only [Half,Bool.false_eq_true,ite_false] at h; obtain ⟨_,e,_⟩ := h; omega
    rw [ite_eq_left (show index > 0#usize from pos)]
    obtain ⟨high,sub,wsub,hv⟩ := Straight.minusSize index 1#usize (by change 1 ≤ index.val; omega)
    have hv : high.val = index.val - 1 := hv
    obtain ⟨o,ran,is⟩ := pair_at_exact fields inst is_toc toc call bytes rows high
    have low (f : Nat) : Half big bytes.val rows toc index.val f false ↔ Pair big bytes.val rows toc high.val f := by
      simp only [Half,Bool.false_eq_true,ite_false]
      exact ⟨fun ⟨h,e,p⟩ => by rwa [show high.val = h by omega],fun p => ⟨high.val,by omega,p⟩⟩
    simp only [sub,wsub,lift,ran,bind_ok]
    cases o with
    | none =>
      refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f half h => ?_
      cases half with
      | true => exact off f h
      | false => have := (is f).mpr ((low f).mp h); simp at this
    | some first =>
      have apart : index ≠ high := fun e => by have := congrArg UScalar.val e; omega
      refine ⟨_,by simp only [bind_ok]; rfl,fun f half => ?_⟩
      cases half with
      | true => exact ⟨fun ⟨p,e,_,b⟩ => by cases e; simp [apart] at b,fun h => absurd h (off f)⟩
      | false =>
        rw [low f]
        refine Iff.trans ?_ (is f)
        exact ⟨fun ⟨p,e,a,_⟩ => by cases e; exact congrArg some a,fun h => ⟨_,rfl,Option.some.inj h,by simp [apart]⟩⟩
  · rename_i n1 n2
    refine none_ rfl fun f high h => ?_
    have := kind f high h
    cases high with
    | true => exact n1 (UScalar.eq_of_val_eq this)
    | false => exact n2 (UScalar.eq_of_val_eq this)

include fields call in
/-- `rewritten` says whether the relocation is either half of a pair. -/
theorem rewritten_exact (bytes : Slice Std.U8) (rows : Rows) (index : Std.Usize) :
    ∃ b, rewritten abi inst bytes rows index is_toc = ok b ∧ (b = true ↔ ∃ f high, Half big bytes.val rows toc index.val f high) := by
  obtain ⟨o,run,is⟩ := matching_exact fields inst is_toc toc call bytes rows index
  refine ⟨o.isSome,(Straight.pass run _).trans rfl,?_⟩
  cases o with
  | none => exact ⟨fun h => by simp at h,fun ⟨f,high,h⟩ => by obtain ⟨_,e,_⟩ := (is f high).mpr h; simp at e⟩
  | some p => exact ⟨fun _ => ⟨_,_,(is p.1.val p.2).mp ⟨p,rfl,rfl,rfl⟩⟩,fun _ => rfl⟩

theorem replaced (l new : List Std.U8) (k : Nat) (room : k + 4 ≤ l.length) (four : new.length = 4) :
    l.setSlice! k new = l.take k ++ new ++ l.drop (k + 4) := by
  have : min 4 (l.length - k) = 4 := by omega
  simp [List.setSlice!,four,this,List.take_of_length_le (Nat.le_of_eq four)]

include fields call in
/-- At the high half the first instruction becomes `lis r2` with the same immediate and nothing else changes.
At the low half, or without a pair, all bytes stay. The result says whether there is a pair. -/
theorem absolute_pair_exact (bytes : Slice Std.U8) (rows : Rows) (index : Std.Usize) :
    ∃ b out, absolute_pair abi inst bytes rows index is_toc = ok (b,out) ∧
      (b = true ↔ ∃ f high, Half big bytes.val rows toc index.val f high) ∧ out.val.length = bytes.val.length ∧
      (∀ f, Pair big bytes.val rows toc index.val f → word big out.val f = 0x3c400000 + word big bytes.val f % 65536 ∧
        ∀ i, i < f ∨ f + 4 ≤ i → out.val[i]? = bytes.val[i]?) ∧
      ((∀ f, ¬ Pair big bytes.val rows toc index.val f) → out = bytes) := by
  obtain ⟨o,run,is⟩ := matching_exact fields inst is_toc toc call bytes rows index
  unfold absolute_pair
  simp only [run,bind_ok]
  cases o with
  | none =>
    have no : ∀ f high, ¬ Half big bytes.val rows toc index.val f high := fun f high h => by
      obtain ⟨_,e,_⟩ := (is f high).mpr h; simp at e
    exact ⟨_,_,rfl,⟨fun h => by simp at h,fun ⟨f,high,h⟩ => absurd h (no f high)⟩,rfl,fun f h => absurd h (no f true),fun _ => rfl⟩
  | some p =>
    obtain ⟨first,high⟩ := p
    have found := (is first.val high).mp ⟨_,rfl,rfl,rfl⟩
    cases high with
    | false =>
      have no : ∀ f, ¬ Pair big bytes.val rows toc index.val f := fun f h => by
        obtain ⟨_,e,_,b⟩ := (is f true).mpr h; cases e; simp at b
      simp only [Bool.false_eq_true,ite_false]
      exact ⟨_,_,rfl,⟨fun _ => ⟨_,_,found⟩,fun _ => rfl⟩,rfl,fun f h => absurd h (no f),fun _ => rfl⟩
    | true =>
      have pair : Pair big bytes.val rows toc index.val first.val := found
      have room : first.val + 4 ≤ bytes.val.length := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,r,_⟩ := pair; omega
      obtain ⟨one,read,v⟩ := read_exact fields bytes first room
      have made : (LIS_R2 ||| (one &&& 65535#u32)).val = 0x3c400000 + word big bytes.val first.val % 65536 := by
        rw [UScalar.val_or,lower,v]
        have : (LIS_R2).val = 0x3c40 <<< 16 := by simp [LIS_R2]
        have shift : 0x3c40 <<< 16 = 0x3c400000 := rfl
        rw [this,← Nat.shiftLeft_add_eq_or_of_lt (by omega),shift]
      obtain ⟨out,new,write,ov,four,nv⟩ := write_exact fields bytes first (LIS_R2 ||| (one &&& 65535#u32)) room
      rw [replaced _ _ _ room four] at ov
      have before : (bytes.val.take first.val).length = first.val := by rw [List.length_take]; omega
      refine ⟨true,out,(Straight.pass read _).trans ((Straight.pass (x := one &&& 65535#u32) rfl _).trans
        ((Straight.pass (x := LIS_R2 ||| (one &&& 65535#u32)) rfl _).trans ((Straight.pass write _).trans rfl))),⟨fun _ => ⟨_,_,found⟩,fun _ => rfl⟩,?_,fun f h => ?_,fun no => absurd pair (no _)⟩
      · rw [ov]; simp only [List.length_append,before,four,List.length_drop]; omega
      · obtain ⟨_,e,rfl,_⟩ := (is f true).mpr h
        cases e
        constructor
        · rw [← made,← nv,word]
          congr 1
          rw [ov,Stub.field,List.append_assoc,List.drop_left' before,List.take_left' four]
        · intro i side
          change i < first.val ∨ first.val + 4 ≤ i at side
          rw [ov,List.append_assoc]
          rcases side with lt | ge
          · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
          · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_drop,before,four]
            congr 1; omega

/-- A rewritten pair is still a pair, so its low half finds it afterwards and rewriting it again changes nothing. -/
theorem still_pair (bytes out : List Std.U8) (rows : Rows) (high first : Nat) (pair : Pair big bytes rows toc high first)
    (size : out.length = bytes.length) (head : word big out first = 0x3c400000 + word big bytes first % 65536)
    (rest : ∀ i, i < first ∨ first + 4 ≤ i → out[i]? = bytes[i]?) : Pair big out rows toc high first := by
  obtain ⟨a,b,ra,rb,k1,k2,s,adj,a0,a4,t,at_,room,_,low⟩ := pair
  have same : word big out (first + 4) = word big bytes (first + 4) := by
    have : Stub.field out (first + 4) 4 = Stub.field bytes (first + 4) 4 := by
      apply List.ext_getElem?
      intro i
      simp only [Stub.field,List.getElem?_take,List.getElem?_drop]
      rw [rest _ (by omega)]
    rw [word,this,word]
  exact ⟨a,b,ra,rb,k1,k2,s,adj,a0,a4,t,at_,by omega,.inr (by rw [head]; omega),by rw [same]; exact low⟩

/-- `absolute_pair_exact` and `rewritten_exact` hold for both ABIs that bald links. -/
theorem abis : Fields bald_elf_ppc64.V2.Insts.Bald_elf_ppc64Abi false ∧ Fields bald_elf_ppc64.V2Be.Insts.Bald_elf_ppc64Abi true :=
  ⟨v2,v2_big⟩

#print axioms rewritten_exact
#print axioms absolute_pair_exact
#print axioms still_pair
#print axioms abis

end TocSetup
