import PageBranch

/-! The scan for branches which the Cortex-A8 erratum can affect, against a
walk over the instructions of any piece of Thumb code. -/
open Aeneas Aeneas.Std Result ControlFlow bald_arm_a8
namespace PageScan

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The halfword at byte `i`, in either byte order. -/
def half (bytes : List Std.U8) (big : Bool) (i : Nat) : BitVec 16 :=
  if big then (bytes.getD i 0#u8).bv ++ (bytes.getD (i + 1) 0#u8).bv
  else (bytes.getD (i + 1) 0#u8).bv ++ (bytes.getD i 0#u8).bv

private theorem little (a b : Std.U8) :
    (core.num.U16.from_le_bytes (Array.make 2#usize [a,b])).bv = b.bv ++ a.bv := by
  change (BitVec.fromLEBytes [a.bv,b.bv]).cast (by rfl) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 16 at hi
  simp only [BitVec.getLsbD_cast,BitVec.fromLEBytes,BitVec.getLsbD_append]
  interval_cases i <;> simp

private theorem big_ (a b : Std.U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [a,b])).bv = a.bv ++ b.bv := by
  exact little b a

private theorem widen (x : Std.U16) : core.convert.num.FromU32U16.from x = ⟨x.bv.setWidth 32⟩ :=
  (UScalar.eq_equiv_bv_eq _ _).mpr rfl

theorem half_run (s : Slice Std.U8) (big : Bool) (i : Std.Usize) (room : i.val + 2 ≤ s.val.length) :
    halfword s i big = ok ⟨(half s.val big i.val).setWidth 32⟩ := by
  have cap : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨j,add,wadd,isj⟩ := Straight.plusSize i 1#usize (by simp; omega)
  have isj : j.val = i.val + 1 := by simpa using isj
  have get (k : Std.Usize) (h : k.val < s.val.length) : Slice.index_usize s k = ok (s.val.getD k.val 0#u8) := by
    obtain ⟨v,run,isv⟩ := Straight.result (Slice.index_usize_spec s k h)
    rw [run,isv]; simp [List.getD_eq_getElem?_getD,h]
  rw [halfword]
  simp only [add,wadd,lift,bind_ok,get i (by omega),get j (by omega),isj]
  cases big
  · simp only [Bool.false_eq_true,ite_false,bind_ok]
    rw [widen,little]; rfl
  · simp only [ite_true,bind_ok]
    rw [widen,big_]; rfl

theorem join (a b : BitVec 16) : a.setWidth 32 <<< 16 ||| b.setWidth 32 = a ++ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem word_run (s : Slice Std.U8) (big : Bool) (i : Std.Usize) (room : i.val + 4 ≤ s.val.length) :
    thumb32 s i big = ok ⟨half s.val big i.val ++ half s.val big (i.val + 2)⟩ := by
  have cap : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨j,add,wadd,isj⟩ := Straight.plusSize i 2#usize (by simp; omega)
  have isj : j.val = i.val + 2 := by simpa using isj
  rw [thumb32]
  have first := half_run s big i (by omega)
  have second := half_run s big j (by omega)
  rw [isj] at second
  have shl := Straight.shl (⟨(half s.val big i.val).setWidth 32⟩ : Std.U32) 16#i32 (by decide)
  have wshl := Straight.shlU32 (⟨(half s.val big i.val).setWidth 32⟩ : Std.U32) 16#i32 (by decide)
  simp only [first,shl,wshl,add,wadd,second,lift,bind_ok]
  refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
  exact join _ _

/-- Prefixes 0b11101, 0b11110 and 0b11111 start a 32-bit instruction. -/
theorem is_wide (h : BitVec 16) : is_32bit ⟨h.setWidth 32⟩ = ok (decide (0xe800 ≤ h.toNat)) := by
  have bit (k : Nat) : h.getLsbD k = decide (h.toNat / 2 ^ k % 2 = 1) := by
    rw [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]
  have small := h.isLt
  have a : ((⟨h.setWidth 32⟩ : Std.U32) &&& 57344#u32) = 57344#u32 ↔ h.getLsbD 15 ∧ h.getLsbD 14 ∧ h.getLsbD 13 := by
    rw [UScalar.eq_equiv_bv_eq]
    change h.setWidth 32 &&& 57344#32 = 57344#32 ↔ _
    constructor
    · intro e
      refine ⟨?_,?_,?_⟩
      · simpa using congrArg (fun z => z.getLsbD 15) e
      · simpa using congrArg (fun z => z.getLsbD 14) e
      · simpa using congrArg (fun z => z.getLsbD 13) e
    · rintro ⟨x,y,z⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp_all
  have b : ((⟨h.setWidth 32⟩ : Std.U32) &&& 6144#u32) = 0#u32 ↔ h.getLsbD 12 = false ∧ h.getLsbD 11 = false := by
    rw [UScalar.eq_equiv_bv_eq]
    change h.setWidth 32 &&& 6144#32 = 0#32 ↔ _
    constructor
    · intro e
      refine ⟨?_,?_⟩
      · simpa using congrArg (fun z => z.getLsbD 12) e
      · simpa using congrArg (fun z => z.getLsbD 11) e
    · rintro ⟨x,y⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp_all
  simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not] at a b
  rw [is_32bit]
  simp only [lift,bind_ok]
  by_cases p : ((⟨h.setWidth 32⟩ : Std.U32) &&& 57344#u32) = 57344#u32
  · rw [ite_eq_left p]
    have p' := a.mp p
    by_cases q : ((⟨h.setWidth 32⟩ : Std.U32) &&& 6144#u32) = 0#u32
    · have q' := b.mp q
      simp only [q,bne_self_eq_false,ok.injEq]
      symm; rw [decide_eq_false_iff_not]; omega
    · have q' := mt b.mpr q
      rw [show (_ != 0#u32) = true from by simpa using q]
      refine congrArg ok ?_
      symm; rw [decide_eq_true_eq]; omega
  · rw [ite_eq_right p]
    have p' := mt a.mpr p
    refine congrArg ok ?_
    symm; rw [decide_eq_false_iff_not]; omega

/-- Whether a complete 32-bit instruction starts at `i`. -/
def wide (bytes : List Std.U8) (big : Bool) (stop i : Nat) : Bool :=
  decide (0xe800 ≤ (half bytes big i).toNat ∧ i + 4 ≤ stop)

/-- Whether it is a branch. -/
def branches (bytes : List Std.U8) (big : Bool) (stop i : Nat) : Bool :=
  wide bytes big stop i && (PageBranch.kind (half bytes big i ++ half bytes big (i + 2))).isSome

/-- The branches from `i` on whose first halfword ends a page, after a 32-bit
instruction which is no branch. `previous` says that such a one precedes `i`. -/
def hits (bytes : List Std.U8) (big : Bool) (address stop : Nat) (i : Nat) (previous : Bool) : List Nat :=
  if i + 2 ≤ stop then
    (if (address + i) % 4096 = 4094 ∧ branches bytes big stop i ∧ previous then [i] else []) ++
      hits bytes big address stop (i + if wide bytes big stop i then 4 else 2)
        (wide bytes big stop i && !branches bytes big stop i)
  else []
termination_by stop - i
decreasing_by split <;> omega

/-- Give a visitor some offsets in order. -/
def visit {F : Type} (inst : core.ops.function.FnMut F Std.Usize Unit) (f : F) : List Std.Usize → Result Unit
  | [] => ok ()
  | i :: rest => do
    let (_,f) ← inst.call_mut f i
    visit inst f rest

theorem widened (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by decide) ?_))
  change System.Platform.numBits ≤ 64
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem page_end (x : Std.U64) : (x &&& 4095#u64 : Std.U64) = 4094#u64 ↔ x.val % 4096 = 4094 := by
  rw [UScalar.eq_equiv]
  change (x.bv &&& 4095#64).toNat = 4094 ↔ _
  rw [BitVec.toNat_and]
  change x.val &&& (2 ^ 12 - 1) = 4094 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem page_of (x y : Std.U64) : (x &&& ~~~4095#u64 : Std.U64) = (y &&& ~~~4095#u64 : Std.U64) ↔ x.val / 4096 = y.val / 4096 := by
  have cut (z : Std.U64) : (z &&& ~~~4095#u64 : Std.U64).val = z.val / 4096 * 4096 := by
    change (z.bv &&& ~~~4095#64).toNat = _
    have : z.bv &&& ~~~4095#64 = (z.bv >>> 12) <<< 12 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp
    rw [this,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    have := z.hBounds
    change z.val / 2 ^ 12 * 2 ^ 12 % 2 ^ 64 = _
    change z.val < 2 ^ 64 at this
    omega
  rw [UScalar.eq_equiv,cut,cut]; omega

deriving instance DecidableEq for Previous

/-- What the scan remembers of the instruction before. -/
def after (w b : Bool) : Previous := if w then if b then .WideBranch else .Wide else .Narrow

variable {F : Type} (inst : core.ops.function.FnMut F Std.Usize Unit)

theorem body_run (s : Slice Std.U8) (address : Std.U64) (big : Bool) (stop i : Std.Usize) (f : F) (previous : Previous)
    (inside : stop.val ≤ s.val.length) (cap : s.val.length + 4 ≤ Std.Usize.max) (fits : address.val + s.val.length ≤ Std.U64.max)
    (go : i.val + 2 ≤ stop.val) (next : Std.Usize) (isn : next.val = i.val + if wide s.val big stop.val i.val then 4 else 2) :
    scan_loop.body inst s address big stop f previous i =
      (if (address.val + i.val) % 4096 = 4094 ∧ branches s.val big stop.val i.val ∧ previous = .Wide then
        (do let (_,g) ← inst.call_mut f i
            ok (cont (g,after (wide s.val big stop.val i.val) (branches s.val big stop.val i.val),next)))
      else ok (cont (f,after (wide s.val big stop.val i.val) (branches s.val big stop.val i.val),next))) := by
  obtain ⟨i2,add2,wadd2,is2⟩ := Straight.plusSize i 2#usize (by simp; omega)
  obtain ⟨i4,add4,wadd4,is4⟩ := Straight.plusSize i 4#usize (by simp; omega)
  have is2 : i2.val = i.val + 2 := by simpa using is2
  have is4 : i4.val = i.val + 4 := by simpa using is4
  obtain ⟨a,adda,wadda,isa⟩ := Straight.plus64 address (UScalar.cast .U64 i) (by rw [widened]; omega)
  rw [widened] at isa
  have first := half_run s big i (by omega)
  have le2 : i2 ≤ stop := by change i2.val ≤ _; omega
  have le4 : i4 ≤ stop ↔ i.val + 4 ≤ stop.val := by change i4.val ≤ _ ↔ _; omega
  have page : ((a &&& 4095#u64 : Std.U64) = 4094#u64) = ((address.val + i.val) % 4096 = 4094) := by rw [page_end,isa]
  have prior : Previous.Insts.CoreCmpPartialEqPrevious.eq previous .Wide = ok (decide (previous = .Wide)) := by
    cases previous <;> simp [Previous.Insts.CoreCmpPartialEqPrevious.eq,Discriminant.read_discriminant,Previous.read_discriminant]
  have closed (room : i.val + 4 ≤ stop.val) :
      scan.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBranch.call_once inst
        (⟨(half s.val big i.val).setWidth 32⟩,s,i,big) () =
      ok (PageBranch.kind (half s.val big i.val ++ half s.val big (i.val + 2))) := by
    have second := half_run s big i2 (by omega)
    rw [is2] at second
    have shl := Straight.shl (⟨(half s.val big i.val).setWidth 32⟩ : Std.U32) 16#i32 (by decide)
    have wshl := Straight.shlU32 (⟨(half s.val big i.val).setWidth 32⟩ : Std.U32) 16#i32 (by decide)
    simp only [scan.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBranch.call_once,uncurry,shl,wshl,add2,wadd2,second,lift,bind_ok,PageBranch.branch_kind]
    exact congrArg (fun z => ok (PageBranch.kind z)) (join _ _)
  rw [scan_loop.body]
  simp only [add2,wadd2,bind_ok,lift,le2,ite_true,first,is_wide,core.option.OptionOption.flatten,adda,wadda,page,prior,
    core.bool.Bool.then,add4,wadd4]
  by_cases w : 0xe800 ≤ (half s.val big i.val).toNat ∧ i.val + 4 ≤ stop.val
  · have isw : wide s.val big stop.val i.val = true := decide_eq_true w
    obtain rfl : i4 = next := (UScalar.eq_equiv _ _).mpr (by rw [isn,isw,is4]; rfl)
    simp only [w.1,le4.mpr w.2,decide_true,ite_true,bind_ok,closed w.2,Option.join,isw,branches,Bool.true_and]
    cases PageBranch.kind (half s.val big i.val ++ half s.val big (i.val + 2)) <;>
      by_cases p : (address.val + i.val) % 4096 = 4094 <;> by_cases q : previous = .Wide <;>
      simp [p,q,after,add4,wadd4,core.option.Option.is_some]
    congr 1; funext x; obtain ⟨_,g⟩ := x; simp
  · have isw : wide s.val big stop.val i.val = false := decide_eq_false w
    obtain rfl : i2 = next := (UScalar.eq_equiv _ _).mpr (by rw [isn,isw,is2]; rfl)
    have no : (if decide (0xe800 ≤ (half s.val big i.val).toNat) = true then ok (decide (i4 ≤ stop)) else ok false : Result Bool) = ok false := by
      by_cases h : 0xe800 ≤ (half s.val big i.val).toNat
      · simp [h,mt le4.mp (fun r => w ⟨h,r⟩)]
      · simp [h]
    simp only [no,bind_ok,Bool.false_eq_true,ite_false,Option.join,isw,branches,Bool.false_and]
    simp [after,add2,wadd2,core.option.Option.is_some]

/-- The loop visits exactly the hits, whatever the visitor does with them. -/
theorem loop_run (s : Slice Std.U8) (address : Std.U64) (big : Bool) (stop : Std.Usize)
    (inside : stop.val ≤ s.val.length) (cap : s.val.length + 4 ≤ Std.Usize.max) (fits : address.val + s.val.length ≤ Std.U64.max) :
    ∀ n (i : Std.Usize) previous, stop.val - i.val ≤ n → i.val ≤ s.val.length →
    ∃ l : List Std.Usize, l.map (·.val) = hits s.val big address.val stop.val i.val (decide (previous = .Wide)) ∧
      ∀ f, scan_loop inst s address big f stop previous i = visit inst f l := by
  intro n
  induction n with
  | zero => 
    intro i previous near low
    obtain ⟨i2,add2,wadd2,is2⟩ := Straight.plusSize i 2#usize (by simp; omega)
    have is2 : i2.val = i.val + 2 := by simpa using is2
    have done_ : ¬ i2 ≤ stop := by change ¬ i2.val ≤ _; omega
    refine ⟨[],by rw [hits,ite_eq_right (by omega)]; rfl,fun f => ?_⟩
    rw [scan_loop,loop.eq_def]
    simp only [scan_loop.body,add2,wadd2,lift,bind_ok,done_,ite_false,visit]
  | succ n ih =>
    intro i previous near low
    by_cases go : i.val + 2 ≤ stop.val
    · obtain ⟨next,isn⟩ : ∃ next : Std.Usize, next.val = i.val + if wide s.val big stop.val i.val then 4 else 2 := by
        by_cases w : wide s.val big stop.val i.val = true
        · obtain ⟨z,_,_,e⟩ := Straight.plusSize i 4#usize (by simp; omega)
          exact ⟨z,by rw [e,w]; rfl⟩
        · obtain ⟨z,_,_,e⟩ := Straight.plusSize i 2#usize (by simp; omega)
          exact ⟨z,by rw [e,ite_eq_right w]; rfl⟩
      have bound : i.val + 2 ≤ next.val ∧ next.val ≤ stop.val := by
        rw [isn]
        by_cases w : wide s.val big stop.val i.val = true
        · have := of_decide_eq_true w
          rw [ite_eq_left w]; omega
        · rw [ite_eq_right w]; omega
      obtain ⟨l,isl,run⟩ := ih next (after (wide s.val big stop.val i.val) (branches s.val big stop.val i.val)) (by omega) (by omega)
      have state : decide (after (wide s.val big stop.val i.val) (branches s.val big stop.val i.val) = .Wide) =
          (wide s.val big stop.val i.val && !branches s.val big stop.val i.val) := by
        cases wide s.val big stop.val i.val <;> cases branches s.val big stop.val i.val <;> rfl
      rw [state,isn] at isl
      have body := fun f => body_run inst s address big stop i f previous inside cap fits go next isn
      by_cases hit : (address.val + i.val) % 4096 = 4094 ∧ branches s.val big stop.val i.val ∧ previous = .Wide
      · refine ⟨i :: l,?_,fun f => ?_⟩
        · rw [hits,ite_eq_left go,ite_eq_left (by simpa using hit),List.map_cons,isl]; rfl
        · rw [scan_loop,loop.eq_def]
          simp only [body,ite_eq_left hit,visit]
          refine (Std.bind_assoc _ _ _).trans ?_
          congr 1; funext x
          obtain ⟨_,g⟩ := x
          simp only [uncurry,bind_ok]
          exact run g
      · refine ⟨l,?_,fun f => ?_⟩
        · rw [hits,ite_eq_left go,ite_eq_right (by simpa using hit),isl]; rfl
        · rw [scan_loop,loop.eq_def]
          simp only [body,ite_eq_right hit,bind_ok]
          exact run f
    · obtain ⟨i2,add2,wadd2,is2⟩ := Straight.plusSize i 2#usize (by simp; omega)
      have is2 : i2.val = i.val + 2 := by simpa using is2
      have done_ : ¬ i2 ≤ stop := by change ¬ i2.val ≤ _; omega
      refine ⟨[],by rw [hits,ite_eq_right go]; rfl,fun f => ?_⟩
      rw [scan_loop,loop.eq_def]
      simp only [scan_loop.body,add2,wadd2,lift,bind_ok,done_,ite_false,visit]

/-- Code within one page has no hit: a hit's second halfword is in the next one. -/
theorem same_page (bytes : List Std.U8) (big : Bool) (address stop start : Nat)
    (page : (address + start) / 4096 = (address + stop) / 4096) :
    ∀ n i previous, stop - i ≤ n → start ≤ i → hits bytes big address stop i previous = [] := by
  intro n
  induction n with
  | zero => intro i previous near _; rw [hits,ite_eq_right (by omega)]
  | succ n ih =>
    intro i previous near low
    rw [hits]
    by_cases go : i + 2 ≤ stop
    · have miss : ¬ ((address + i) % 4096 = 4094 ∧ branches bytes big stop i ∧ previous) := by
        rintro ⟨edge,branch,_⟩
        have := of_decide_eq_true (Bool.and_eq_true_iff.mp branch).1
        omega
      rw [ite_eq_left go,ite_eq_right miss,List.nil_append]
      exact ih _ _ (by split <;> omega) (by omega)
    · rw [ite_eq_right go]

/-- The scan gives its visitor the branches which the erratum can affect, once each and in order. -/
theorem scanned (s : Slice Std.U8) (address : Std.U64) (big : Bool) (start stop : Std.Usize)
    (low : start.val ≤ s.val.length) (cap : s.val.length + 4 ≤ Std.Usize.max) (fits : address.val + s.val.length ≤ Std.U64.max) :
    ∃ l : List Std.Usize, l.map (·.val) = hits s.val big address.val (min stop.val s.val.length) start.val false ∧
      ∀ f, scan inst s address (start,stop) big f = visit inst f l := by
  obtain ⟨e,least,ise⟩ : ∃ e : Std.Usize, core.cmp.impls.OrdUsize.min stop (Slice.len s) = e ∧
      e.val = min stop.val s.val.length := by
    refine ⟨_,rfl,?_⟩
    simp only [core.cmp.impls.OrdUsize.min]
    split_ifs with h
    · have : s.val.length < stop.val := by simpa using h
      simp; omega
    · have : ¬ s.val.length < stop.val := by simpa using h
      omega
  obtain ⟨a,adda,wadda,isa⟩ := Straight.plus64 address (UScalar.cast .U64 start) (by rw [widened]; omega)
  obtain ⟨b,addb,waddb,isb⟩ := Straight.plus64 address (UScalar.cast .U64 e) (by rw [widened]; omega)
  rw [widened] at isa isb
  rw [← ise]
  have total (f : F) : scan inst s address (start,stop) big f =
      if a.val / 4096 = b.val / 4096 then ok () else scan_loop inst s address big f e .Narrow start := by
    rw [scan]
    simp only [uncurry,least,lift,bind_ok,adda,wadda,addb,waddb,page_of]
  by_cases one : a.val / 4096 = b.val / 4096
  · refine ⟨[],?_,fun f => by rw [total,ite_eq_left one]; rfl⟩
    rw [same_page _ _ _ _ start.val (by rw [← isa,← isb]; exact one) _ _ _ (Nat.le_refl _) (Nat.le_refl _)]; rfl
  · obtain ⟨l,isl,run⟩ := loop_run inst s address big e (by omega) cap fits _ start .Narrow (Nat.le_refl _) low
    exact ⟨l,isl,fun f => by rw [total,ite_eq_right one]; exact run f⟩

#print axioms word_run
#print axioms scanned

end PageScan
