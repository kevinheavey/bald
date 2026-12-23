import PeIncrCommon
import Straight
import DynPlaceBits

/-! Storage for a COMMON symbol that an edit changes. It stays in the space it owns if it still fits there. If not, it gets
the first aligned space past the allocation cursor, with half its size and 64 bytes to spare. -/
open Aeneas Aeneas.Std Result bald_pe_incr_common bald_pe_incr_model
open Relr.Dynamic.Place Relr.Dynamic.Place.Extracted
namespace CommonArena
set_option linter.unusedSimpArgs false

/-- An arena that describes space of the output, before the cursor or past the reserve. No sum wraps. -/
def Owned (a : Arena) (o : OutputState) : Prop :=
  a.capacity.val ≠ 0 ∧ o.reserve.1.val ≤ o.cursor.val ∧ o.cursor.val ≤ o.reserve.2.val ∧ o.reserve.2.val ≤ o.size.val ∧ o.rva.val ≠ 0 ∧
    a.alignment.val.isPowerOfTwo ∧ (o.rva.val + a.offset.val) % a.alignment.val = 0 ∧
    o.rva.val + a.offset.val + a.capacity.val < 2 ^ 64 ∧ a.offset.val + a.capacity.val ≤ o.size.val ∧
    (a.offset.val + a.capacity.val ≤ o.cursor.val ∨ o.reserve.2.val ≤ a.offset.val)

/-- The next aligned address, and how much an arena there gets. -/
def start (o : OutputState) (align : Std.U64) : Nat := Mir.up (o.rva.val + o.cursor.val) align.val
def share (o : OutputState) (size align : Std.U64) : Nat :=
  min (size.val + size.val / 2 + 64) (min o.reserve.2.val o.size.val - (start o align - o.rva.val))

/-- There is room for a new arena. -/
def Room (o : OutputState) (size align : Std.U64) : Prop :=
  o.rva.val ≠ 0 ∧ o.reserve.1.val ≤ o.cursor.val ∧ o.cursor.val ≤ o.reserve.2.val ∧
    start o align - o.rva.val + size.val ≤ min o.reserve.2.val o.size.val ∧ start o align + share o size align < 2 ^ 64

private theorem power {p : Std.U64} (h : p.val.isPowerOfTwo) : valid p.val = true := by
  obtain ⟨k,e⟩ := h
  have lt : p.val < 2 ^ 64 := p.bv.isLt
  unfold valid bound
  rw [e,Nat.log2_two_pow]
  rw [e] at lt
  simpa using lt

private theorem refused (s : Str) : ∃ e, core.convert.IntoFrom.into bald_relink_reason.Decline.Insts.CoreConvertFromShared0Str s = ok e := ⟨_,rfl⟩

private theorem declined (k : bald_relink_reason.Kind) (s : Str) :
    ∃ e, bald_relink_reason.Decline.new (core.convert.IntoFrom alloc.string.String.Insts.CoreConvertFromShared0Str) k s = ok e := ⟨_,rfl⟩

private theorem down (x y : Std.U64) (h : y.val ≤ x.val) : ∃ z, Std.U64.checked_sub x y = some z ∧ z.val = x.val - y.val := by
  have s := Std.U64.checked_sub_bv_spec x y
  cases e : Std.U64.checked_sub x y with
  | none => rw [e] at s; have s : x.val < y.val := s; omega
  | some z => rw [e] at s; exact ⟨z,rfl,by have := s.2.1; omega⟩

private theorem short (x y : Std.U64) (h : x.val < y.val) : Std.U64.checked_sub x y = none := by
  have s := Std.U64.checked_sub_bv_spec x y
  cases e : Std.U64.checked_sub x y with
  | none => rfl
  | some z => rw [e] at s; have := s.1; omega

private theorem sum (x y : Std.U64) (h : x.val + y.val < 2 ^ 64) : ∃ z, Std.U64.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have s := check x y
  rw [ite_eq_left (show _ < bound from h)] at s
  cases e : Std.U64.checked_add x y with
  | none => rw [e] at s; simp at s
  | some z => rw [e] at s; exact ⟨z,rfl,by simpa using s⟩

private theorem over (x y : Std.U64) (h : ¬ x.val + y.val < 2 ^ 64) : Std.U64.checked_add x y = none := by
  have s := check x y
  rw [ite_eq_right (show ¬ _ < bound from h)] at s
  cases e : Std.U64.checked_add x y with
  | none => rfl
  | some z => rw [e] at s; simp at s

theorem fresh_exact (i : Std.U32) (o : OutputState) (size align : Std.U64) (small : size.val < 2 ^ 32) (pos : 0 < size.val) (pow : align.val.isPowerOfTwo) :
    ∃ r o', fresh i o size align = ok (r,o') ∧
      match r with
      | .Err _ => o' = o ∧ ¬ Room o size align
      | .Ok a => Room o size align ∧ a.size = size ∧ a.rva.val = start o align ∧ a.arena.output = i ∧ a.arena.alignment = align ∧
          a.arena.offset.val = start o align - o.rva.val ∧ a.arena.capacity.val = share o size align ∧
          o' = {o with cursor := o'.cursor} ∧ o'.cursor.val = a.arena.offset.val + a.arena.capacity.val := by
  have hp := power pow
  have ap := valid_pos hp
  have az : (1#u64 : Std.U64).val = 1 := rfl
  obtain ⟨e1,r1⟩ := refused (toStr "COMMON output has no valid allocation cursor")
  obtain ⟨e2,r2⟩ := refused (toStr "COMMON alignment overflows")
  obtain ⟨e3,r3⟩ := declined .Capacity (toStr "COMMON output reserve is exhausted")
  have late : ∀ m, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Allocation
      bald_relink_reason.Decline.Insts.CoreConvertFromShared0Str (.Err m) = ok (.Err ⟨.Proof,.Other,default⟩) := by
    intro m
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bald_relink_reason.Decline.Insts.CoreConvertFromShared0Str,
      bald_relink_reason.Decline.Insts.CoreConvertFromShared0Str.from,bind_ok,bind_tc_ok]
  obtain ⟨lo,hi,rs⟩ : ∃ lo hi, o.reserve = (lo,hi) := ⟨_,_,rfl⟩
  have r1' : o.reserve.1.val = lo.val := by rw [rs]
  have r2' : o.reserve.2.val = hi.val := by rw [rs]
  have zero : (o.rva = 0#u64) = (o.rva.val = 0) := propext (UScalar.eq_equiv _ _)
  unfold fresh
  by_cases a : o.rva.val = 0
  · simp only [zero,a,ite_true,r1,bind_ok,bind_tc_ok]
    exact ⟨_,_,rfl,rfl,fun h => h.1 a⟩
  by_cases b : o.cursor.val < o.reserve.1.val
  · simp only [zero,a,ite_false,rs,uncurry,show o.cursor < lo by rw [r1'] at b; exact b,ite_true,r1,bind_ok,bind_tc_ok]
    exact ⟨_,_,rfl,rfl,fun h => by have := h.2.1; omega⟩
  by_cases c : o.reserve.2.val < o.cursor.val
  · simp only [zero,a,ite_false,rs,uncurry,show ¬ o.cursor < lo by rw [r1'] at b; exact b,show o.cursor > hi by rw [r2'] at c; exact c,ite_true,r1,bind_ok,bind_tc_ok]
    exact ⟨_,_,rfl,rfl,fun h => by have := h.2.2.1; omega⟩
  simp only [zero,a,ite_false,rs,uncurry,show ¬ o.cursor < lo by rw [r1'] at b; exact b,show ¬ o.cursor > hi by rw [r2'] at c; exact c,lift,bind_ok,bind_tc_ok]
  obtain ⟨m,mr,mw,mv⟩ := Straight.minus64 align 1#u64 ap
  have mv : m.val = align.val - 1 := mv
  have least := aligned (o.rva.val + o.cursor.val) align.val ap
  -- The sum that rounding needs fits exactly when the rounded address does.
  have fits := alignBound (o.rva.val + o.cursor.val) align.val hp
  unfold bound at fits
  by_cases d : start o align < 2 ^ 64
  swap
  · have : core.option.Option.and_then fresh.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64 (Std.U64.checked_add o.rva o.cursor) align =
        ok none := by
      by_cases k : o.rva.val + o.cursor.val < 2 ^ 64
      · obtain ⟨x,xr,xv⟩ := sum _ _ k
        have : ¬ x.val + m.val < 2 ^ 64 := by rw [xv,mv]; exact fun h => d (fits.mp h)
        simp only [xr,core.option.Option.and_then,fresh.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,mr,mw,lift,bind_ok,bind_tc_ok,over _ _ this]
      · simp only [over _ _ k,core.option.Option.and_then]
    simp only [this,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,late]
    exact ⟨_,_,rfl,rfl,fun h => by have := h.2.2.2.2; omega⟩
  have k := fits.mpr d
  obtain ⟨x,xr,xv⟩ := sum o.rva o.cursor (by omega)
  obtain ⟨y,yr,yv⟩ := sum x m (by rw [xv,mv]; exact k)
  have round : (y &&& ~~~m).val = start o align := by
    rw [lower y m align.val hp mv,yv,xv,mv]
    exact padded _ _ ap
  have first : core.option.Option.and_then fresh.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64 (Std.U64.checked_add o.rva o.cursor) align =
      ok (some y) := by
    simp only [xr,core.option.Option.and_then,fresh.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,mr,mw,lift,bind_ok,bind_tc_ok,yr]
  generalize named : y &&& ~~~m = at_ at round
  have low : o.rva.val + o.cursor.val ≤ at_.val := by rw [round]; exact least.1
  obtain ⟨off,offr,offv⟩ := down at_ o.rva (by omega)
  obtain ⟨half,hr,hv⟩ := UScalar.div_spec size (y := 2#u64) (by decide)
  have hv : half.val = size.val / 2 := hv
  obtain ⟨more,morer,morev⟩ := sum size half (by omega)
  obtain ⟨want,wantr,wantv⟩ := sum more 64#u64 (by change more.val + 64 < _; omega)
  have wantv : want.val = more.val + 64 := wantv
  have second : core.option.Option.and_then fresh.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64 (Std.U64.checked_add size half) () =
      ok (some want) := by
    simp only [morer,core.option.Option.and_then,fresh.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,wantr]
  have hr' : size / 2#u64 = ok half := hr
  simp only [first,mr,mw,named,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,offr,hr',second]
  have limit : (core.cmp.impls.OrdU64.min hi o.size).val = min o.reserve.2.val o.size.val := by rw [r2']; exact core.cmp.impls.OrdU64.min_val ..
  generalize core.cmp.impls.OrdU64.min hi o.size = last at limit
  by_cases f : off.val ≤ last.val
  swap
  · simp only [short last off (by omega),core.option.Option.ok_or_else,fresh.closure_2.Insts.CoreOpsFunctionFnOnceTupleDecline.call_once,r3,bind_ok,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
    exact ⟨_,_,rfl,rfl,fun h => by have := h.2.2.2.1; omega⟩
  obtain ⟨free,freer,freev⟩ := down last off f
  have cap : (core.cmp.impls.OrdU64.min want free).val = share o size align := by
    rw [core.cmp.impls.OrdU64.min_val,wantv,morev,hv,freev,limit,offv,round]; rfl
  simp only [freer,core.option.Option.ok_or_else,bind_ok,bind_tc_ok]
  generalize core.cmp.impls.OrdU64.min want free = room at cap ⊢
  have most : room.val ≤ free.val := by
    rw [cap,freev,limit,offv,round]; exact Nat.min_le_right ..
  have lastlt : last.val < 2 ^ 64 := last.bv.isLt
  obtain ⟨stop,stopr,stopv⟩ := sum off room (by omega)
  simp only [stopr,bind_ok,bind_tc_ok]
  by_cases g : room.val < size.val
  · simp only [show room < size from g,ite_true,r3,bind_ok,bind_tc_ok]
    refine ⟨_,_,rfl,rfl,fun h => ?_⟩
    have h := h.2.2.2.1
    rw [← round,← offv,← limit] at h
    have : room.val = min (size.val + size.val / 2 + 64) (last.val - off.val) := by rw [cap,limit,offv,round]; rfl
    omega
  simp only [show ¬ room < size from g,ite_false,show ¬ stop > hi by change ¬ hi.val < stop.val; omega,
    show ¬ stop > o.size by change ¬ o.size.val < stop.val; omega]
  by_cases top : at_.val + room.val < 2 ^ 64
  swap
  · simp only [over at_ room top,core.option.Option.is_none,Option.isNone,ite_true,r3,bind_ok,bind_tc_ok]
    refine ⟨_,_,rfl,rfl,fun h => ?_⟩
    have := h.2.2.2.2
    rw [← round,← cap] at this
    exact top this
  obtain ⟨z,zr,_⟩ := sum at_ room top
  simp only [zr,core.option.Option.is_none,Option.isNone,Bool.false_eq_true,ite_false]
  refine ⟨_,_,rfl,⟨a,by omega,by omega,?_,by rw [← round,← cap]; exact top⟩,rfl,round,rfl,rfl,by rw [← round]; exact offv,cap,rfl,stopv⟩
  rw [← round,← offv,← limit]; omega

/-- The arena is reused as it is: it is big enough and its address has the new alignment. -/
def Reusable (a : Arena) (o : OutputState) (size align : Std.U64) : Prop :=
  size.val ≤ a.capacity.val ∧ (o.rva.val + a.offset.val) % align.val = 0

/-- What `allocate` needs. -/
def Sound (i : Std.U32) (o : OutputState) (prior : Option Arena) (size align : Std.U64) : Prop :=
  0 < size.val ∧ size.val < 2 ^ 32 ∧ align.val.isPowerOfTwo ∧ ∀ a ∈ prior, a.output = i ∧ Owned a o

theorem valid_exact (a : Arena) (o : OutputState) : ∃ b, Arena.valid a o = ok b ∧ (b = true ↔ Owned a o) := by
  have nz : ∀ x : Std.U64, (x != 0#u64) = !decide (x.val = 0) := by
    intro x
    by_cases h : x = 0#u64
    · subst h; rfl
    · have : x.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
      simp [h,this]
  unfold Arena.valid Owned
  simp only [uncurry,nz,Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases a1 : a.capacity.val = 0
  · exact ⟨false,by simp [a1],by simp [a1]⟩
  by_cases a2 : o.reserve.1.val ≤ o.cursor.val
  swap
  · exact ⟨false,by simp [a1,show ¬ o.reserve.1 ≤ o.cursor from a2],by simp [a2]⟩
  by_cases a3 : o.cursor.val ≤ o.reserve.2.val
  swap
  · exact ⟨false,by simp [a1,show o.reserve.1 ≤ o.cursor from a2,show ¬ o.cursor ≤ o.reserve.2 from a3],by simp [a3]⟩
  by_cases a4 : o.reserve.2.val ≤ o.size.val
  swap
  · exact ⟨false,by simp [a1,show o.reserve.1 ≤ o.cursor from a2,show o.cursor ≤ o.reserve.2 from a3,show ¬ o.reserve.2 ≤ o.size from a4],by simp [a4]⟩
  by_cases a5 : o.rva.val = 0
  · exact ⟨false,by simp [a1,show o.reserve.1 ≤ o.cursor from a2,show o.cursor ≤ o.reserve.2 from a3,show o.reserve.2 ≤ o.size from a4,a5],by simp [a5]⟩
  by_cases a6 : a.alignment.val.isPowerOfTwo
  swap
  · exact ⟨false,by simp [a1,show o.reserve.1 ≤ o.cursor from a2,show o.cursor ≤ o.reserve.2 from a3,show o.reserve.2 ≤ o.size from a4,a5,
      core.num.U64.is_power_of_two,UScalar.is_power_of_two,a6],by simp [a6]⟩
  simp only [a1,a5,not_false_eq_true,ite_true,ite_false,show o.reserve.1 ≤ o.cursor from a2,show o.cursor ≤ o.reserve.2 from a3,show o.reserve.2 ≤ o.size from a4,
    core.num.U64.is_power_of_two,UScalar.is_power_of_two,a6,decide_true,lift,bind_ok,bind_tc_ok]
  by_cases b1 : o.rva.val + a.offset.val < 2 ^ 64
  swap
  · exact ⟨false,by simp [over _ _ b1,core.option.Option.is_some_and],by simp; omega⟩
  obtain ⟨x,xr,xv⟩ := sum _ _ b1
  have first : core.option.Option.is_some_and Arena.valid.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool (some x) (a.capacity,a.alignment) =
      ok (decide ((o.rva.val + a.offset.val) % a.alignment.val = 0 ∧ o.rva.val + a.offset.val + a.capacity.val < 2 ^ 64)) := by
    simp only [core.option.Option.is_some_and,Arena.valid.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,uncurry]
    have even : core.num.U64.is_multiple_of x a.alignment = ok (decide (x.val % a.alignment.val = 0)) := rfl
    simp only [even,bind_ok,bind_tc_ok]
    rw [← xv]
    by_cases h : x.val % a.alignment.val = 0
    · by_cases k : x.val + a.capacity.val < 2 ^ 64
      · obtain ⟨z,zr,_⟩ := sum _ _ k
        simp [h,k,zr,lift,core.option.Option.is_some]
        omega
      · simp [h,k,over _ _ k,lift,core.option.Option.is_some]
        omega
    · simp [h]
  simp only [xr,first,bind_ok,bind_tc_ok]
  by_cases b2 : (o.rva.val + a.offset.val) % a.alignment.val = 0 ∧ o.rva.val + a.offset.val + a.capacity.val < 2 ^ 64
  swap
  · exact ⟨false,by rw [decide_eq_false b2]; rfl,by simp only [Bool.false_eq_true,false_iff]; exact fun h => b2 ⟨h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩⟩
  obtain ⟨y,yr,yv⟩ := sum a.offset a.capacity (by omega)
  refine ⟨decide (a.offset.val + a.capacity.val ≤ o.size.val ∧ (a.offset.val + a.capacity.val ≤ o.cursor.val ∨ o.reserve.2.val ≤ a.offset.val)),?_,?_⟩
  · simp only [b2,and_self,decide_true,ite_true,yr,core.option.Option.is_some_and,Arena.valid.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,uncurry]
    rw [← yv]
    by_cases h : y.val ≤ o.size.val
    · by_cases k : y.val ≤ o.cursor.val
      · simp [show y ≤ o.size from h,show y ≤ o.cursor from k,h,k]
      · simp [show y ≤ o.size from h,show ¬ y ≤ o.cursor from k,h,k]
    · simp [show ¬ y ≤ o.size from h,h]
  · simp [a2,a3,a4,b2]
    omega

theorem allocate_exact (i : Std.U32) (o : OutputState) (prior : Option Arena) (size align : Std.U64) :
    ∃ r o', allocate i o prior size align = ok (r,o') ∧
      match r with
      | .Err _ => o' = o ∧ ¬ (Sound i o prior size align ∧ ((∃ a ∈ prior, Reusable a o size align) ∨ Room o size align))
      | .Ok n => Sound i o prior size align ∧ n.size = size ∧
          ((∃ a ∈ prior, Reusable a o size align ∧ n.arena = a ∧ n.rva.val = o.rva.val + a.offset.val ∧ o' = o) ∨
            (¬ ∃ a ∈ prior, Reusable a o size align) ∧ Room o size align ∧ n.rva.val = start o align ∧ n.arena.output = i ∧ n.arena.alignment = align ∧
              n.arena.offset.val = start o align - o.rva.val ∧ n.arena.capacity.val = share o size align ∧
              o' = {o with cursor := o'.cursor} ∧ o'.cursor.val = n.arena.offset.val + n.arena.capacity.val) := by
  have unit : ∀ s, core.convert.IntoFrom.into bald_relink_reason.Decline.Insts.CoreConvertFromShared0Str s = ok ⟨.Proof,.Other,default⟩ := fun _ => rfl
  have max32 : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    rw [core.convert.num.FromU64U32.from_val_eq]; simp [core.num.U32.MAX,U32.rMax]
  unfold allocate
  simp only [unit,lift,bind_ok,bind_tc_ok]
  by_cases a : size.val = 0
  · simp only [show size = 0#u64 from UScalar.eq_of_val_eq a,ite_true]
    exact ⟨_,_,rfl,rfl,fun h => by have := h.1.1; have : (0#u64 : Std.U64).val = 0 := rfl; omega⟩
  simp only [show ¬ size = 0#u64 from fun e => a (by rw [e]; rfl),ite_false]
  by_cases b : 2 ^ 32 ≤ size.val
  · simp only [show size > core.convert.num.FromU64U32.from core.num.U32.MAX by change _ < size.val; omega,ite_true]
    exact ⟨_,_,rfl,rfl,fun h => by have := h.1.2.1; omega⟩
  simp only [show ¬ size > core.convert.num.FromU64U32.from core.num.U32.MAX by change ¬ _ < size.val; omega,ite_false,
    core.num.U64.is_power_of_two,UScalar.is_power_of_two,bind_ok,bind_tc_ok]
  by_cases p : align.val.isPowerOfTwo
  swap
  · simp only [p,decide_false,Bool.false_eq_true,ite_false]
    exact ⟨_,_,rfl,rfl,fun h => p h.1.2.2.1⟩
  simp only [p,decide_true,ite_true]
  obtain ⟨r,o',run,are⟩ := fresh_exact i o size align (by omega) (by omega) p
  -- Without a usable arena the answer is that of `fresh`.
  have new : (∀ x ∈ prior, x.output = i ∧ Owned x o) → (¬ ∃ x ∈ prior, Reusable x o size align) →
      ∃ r o', fresh i o size align = ok (r,o') ∧
        match r with
        | .Err _ => o' = o ∧ ¬ (Sound i o prior size align ∧ ((∃ a ∈ prior, Reusable a o size align) ∨ Room o size align))
        | .Ok n => Sound i o prior size align ∧ n.size = size ∧
          ((∃ a ∈ prior, Reusable a o size align ∧ n.arena = a ∧ n.rva.val = o.rva.val + a.offset.val ∧ o' = o) ∨
            (¬ ∃ a ∈ prior, Reusable a o size align) ∧ Room o size align ∧ n.rva.val = start o align ∧ n.arena.output = i ∧ n.arena.alignment = align ∧
              n.arena.offset.val = start o align - o.rva.val ∧ n.arena.capacity.val = share o size align ∧
              o' = {o with cursor := o'.cursor} ∧ o'.cursor.val = n.arena.offset.val + n.arena.capacity.val) := by
    intro mine none_
    refine ⟨r,o',run,?_⟩
    cases r with
    | Err e => exact ⟨are.1,fun h => h.2.elim none_ are.2⟩
    | Ok n =>
      obtain ⟨room,sized,rest⟩ := are
      exact ⟨⟨by omega,by omega,p,mine⟩,sized,.inr ⟨none_,room,rest⟩⟩
  cases prior with
  | none => exact new (by simp) (by simp)
  | some x =>
    by_cases c : x.output = i
    swap
    · simp only [show (x.output != i) = true by simpa using c,ite_true]
      exact ⟨_,_,rfl,rfl,fun h => c (h.1.2.2.2 x rfl).1⟩
    simp only [show (x.output != i) = false by simpa using c,Bool.false_eq_true,ite_false]
    obtain ⟨v,valid_,is⟩ := valid_exact x o
    simp only [valid_,bind_ok,bind_tc_ok]
    cases v with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      exact ⟨_,_,rfl,rfl,fun h => by have := is.mpr (h.1.2.2.2 x rfl).2; simp at this⟩
    | true =>
      have owned := is.mp rfl
      have wide := owned.2.2.2.2.2.2.2.1
      obtain ⟨rva,add,wrap,rv⟩ := Straight.plus64 o.rva x.offset (by rw [U64.max_eq]; omega)
      have even : core.num.U64.is_multiple_of rva align = ok (decide (rva.val % align.val = 0)) := rfl
      simp only [ite_true,add,wrap,bind_ok,bind_tc_ok,even]
      have mine : ∀ y ∈ some x, y.output = i ∧ Owned y o := by intro y hy; cases hy; exact ⟨c,owned⟩
      by_cases d : size.val ≤ x.capacity.val
      · simp only [show size ≤ x.capacity from d,ite_true]
        by_cases e : rva.val % align.val = 0
        · simp only [e,decide_true,ite_true]
          exact ⟨_,_,rfl,⟨by omega,by omega,p,mine⟩,rfl,.inl ⟨x,rfl,⟨d,by rw [← rv]; exact e⟩,rfl,rv,rfl⟩⟩
        · simp only [e,decide_false,Bool.false_eq_true,ite_false]
          exact new mine (by rintro ⟨y,hy,h⟩; cases hy; exact e (by rw [rv]; exact h.2))
      · simp only [show ¬ size ≤ x.capacity from d,ite_false]
        exact new mine (by rintro ⟨y,hy,h⟩; cases hy; exact d h.1)

/-- A new arena is one that a later edit accepts as owned. -/
theorem stays_owned {i : Std.U32} {o o' : OutputState} {size align : Std.U64} {n : Allocation} (pow : align.val.isPowerOfTwo) (pos : 0 < size.val)
    (inside : o.reserve.2.val ≤ o.size.val) (run : fresh i o size align = ok (.Ok n,o')) (small : size.val < 2 ^ 32) :
    Owned n.arena o' := by
  obtain ⟨r,s,same,are⟩ := fresh_exact i o size align small pos pow
  rw [run] at same
  obtain ⟨rfl,rfl⟩ : r = .Ok n ∧ s = o' := by simpa [eq_comm] using same
  obtain ⟨⟨r1,r2,r3,r4,r5⟩,_,_,_,al,ov,cv,rest,stop⟩ := are
  have least := aligned (o.rva.val + o.cursor.val) align.val (valid_pos (power pow))
  have low : o.rva.val + o.cursor.val ≤ start o align := least.1
  have even : start o align % align.val = 0 := least.2.1
  have cap : n.arena.capacity.val = min (size.val + size.val / 2 + 64) (min o.reserve.2.val o.size.val - (start o align - o.rva.val)) := cv
  have e1 : s.rva = o.rva := by rw [rest]
  have e2 : s.reserve = o.reserve := by rw [rest]
  have e3 : s.size = o.size := by rw [rest]
  unfold Owned
  rw [e1,e2,e3,al]
  have back : o.rva.val + n.arena.offset.val = start o align := by omega
  rw [back]
  exact ⟨by omega,by omega,by omega,inside,r1,pow,even,by rw [cv]; exact r5,by omega,.inl (by omega)⟩

/-- Its bytes are apart from those of every arena that the output had. -/
theorem stays_apart {i : Std.U32} {o o' : OutputState} {size align : Std.U64} {n : Allocation} (pow : align.val.isPowerOfTwo) (pos : 0 < size.val)
    (run : fresh i o size align = ok (.Ok n,o')) (small : size.val < 2 ^ 32) (a : Arena) (owned : Owned a o) :
    a.offset.val + a.capacity.val ≤ n.arena.offset.val ∨ n.arena.offset.val + n.arena.capacity.val ≤ a.offset.val := by
  obtain ⟨r,s,same,are⟩ := fresh_exact i o size align small pos pow
  rw [run] at same
  obtain ⟨rfl,rfl⟩ : r = .Ok n ∧ s = o' := by simpa [eq_comm] using same
  obtain ⟨⟨r1,r2,r3,r4,r5⟩,_,_,_,_,ov,cv,_⟩ := are
  have low : o.rva.val + o.cursor.val ≤ start o align := (aligned (o.rva.val + o.cursor.val) align.val (valid_pos (power pow))).1
  have cap : n.arena.capacity.val = min (size.val + size.val / 2 + 64) (min o.reserve.2.val o.size.val - (start o align - o.rva.val)) := cv
  have := owned.2.2.2.2.2.2.2.2.2
  omega


#print axioms allocate_exact
#print axioms stays_owned
#print axioms stays_apart
end CommonArena
