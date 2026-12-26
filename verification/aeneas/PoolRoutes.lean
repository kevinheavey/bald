import Straight
import PoolPolicy

/-! The shipped worker-routing policy, for any workload and capacity. -/
open Aeneas Aeneas.Std Result bald_pool_policy
namespace PoolRoutes
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The estimate, read as zero when unknown. -/
def estimate (w : Workload) : Nat := (w.estimated_bytes.map (·.val)).getD 0

def Large (w : Workload) : Prop := 24 * 2 ^ 20 ≤ estimate w
def Moderate (n : Nat) : Prop := 300 ≤ n ∧ n < 500
/-- The estimate that counts as dense for this many inputs. -/
def density (n : Nat) : Nat := min Std.U64.max (4096 * n)
def Dense (w : Workload) : Prop := 512 ≤ w.command_inputs.val ∧ density w.command_inputs.val ≤ estimate w

instance (w : Workload) : Decidable (Large w) := inferInstanceAs (Decidable (_ ≤ _))
instance (n : Nat) : Decidable (Moderate n) := inferInstanceAs (Decidable (_ ∧ _))
instance (w : Workload) : Decidable (Dense w) := inferInstanceAs (Decidable (_ ∧ _))

/-- Workloads that change width after expansion. -/
def Admitted (w : Workload) : Prop :=
  if Large w then 16 ≤ w.command_inputs.val ∧ ¬ Moderate w.command_inputs.val ∧ ¬ Dense w
  else Moderate w.command_inputs.val

private def shipped : RoutingPolicy :=
  { widths := ⟨4#usize,4#usize,8#usize,12#usize,16#usize,16#usize,24#usize⟩
    pre := ⟨8388608#u64,25165824#u64,512#usize,4096#u64,16#usize,300#usize,500#usize,16#usize⟩
    explicit := ⟨64#usize,300#usize,512#usize,32#usize,64#usize⟩
    expanded := ⟨96#usize,512#usize,67108864#u64⟩
    late := ⟨336#usize,1024#usize,67108864#u64,268435456#u64⟩ }

private theorem production : PRODUCTION = ok shipped := by
  have a : 8#u64 <<< 20#i32 = ok 8388608#u64 := Straight.shl _ _ (by decide)
  have b : 24#u64 <<< 20#i32 = ok 25165824#u64 := Straight.shl _ _ (by decide)
  have c : 64#u64 <<< 20#i32 = ok 67108864#u64 := Straight.shl _ _ (by decide)
  have d : 256#u64 <<< 20#i32 = ok 268435456#u64 := Straight.shl _ _ (by decide)
  simp only [PRODUCTION,a,b,c,d,bind_ok]
  rfl

private theorem large (w : Workload) : RoutingPolicy.byte_large shipped w = ok (decide (Large w)) := by
  obtain ⟨n,bytes⟩ := w
  cases bytes with
  | none => simp [RoutingPolicy.byte_large,Large,estimate]
  | some b => rfl

private theorem moderate (n : Std.Usize) : RoutingPolicy.moderate shipped n = ok (decide (Moderate n.val)) := by
  have lo : core.cmp.impls.PartialOrdUsize.le 300#usize n = decide (300 ≤ n.val) := rfl
  have hi : core.cmp.impls.PartialOrdUsize.lt n 500#usize = decide (n.val < 500) := rfl
  change (do
    let a ← core.cmp.PartialOrdUsize.le 300#usize n
    if !a then ok false else core.cmp.PartialOrdUsize.lt n 500#usize) = _
  by_cases a : 300 ≤ n.val <;> simp [lo,hi,a,Moderate]

private theorem dense_bytes (n : Std.Usize) : ∃ d : Std.U64, RoutingPolicy.dense_bytes shipped n = ok d ∧
    d.val = density n.val := by
  refine ⟨UScalar.saturating_mul (UScalar.cast .U64 n) 4096#u64,by
    simp only [RoutingPolicy.dense_bytes,lift,bind_ok]
    rfl,?_⟩
  change (UScalar.saturating_mul (UScalar.cast .U64 n) 4096#u64).val = _
  rw [UScalar.saturating_mul_val_eq]
  have wide : (UScalar.cast .U64 n).val = n.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    exact lt_of_lt_of_le n.hBounds (Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h|h <;> simp [UScalarTy.numBits,h]))
  rw [wide,density,Nat.mul_comm]
  congr 1
  simp [UScalar.max,Std.U64.max,Std.U64.numBits]

private theorem dense (w : Workload) : RoutingPolicy.dense_fan_in shipped w = ok (decide (Dense w)) := by
  obtain ⟨n,bytes⟩ := w
  obtain ⟨d,run,dv⟩ := dense_bytes n
  simp only [RoutingPolicy.dense_fan_in,Dense,estimate]
  by_cases many : 512 ≤ n.val
  · rw [ite_eq_left (show n ≥ shipped.pre.smt_min_inputs from many)]
    cases bytes with
    | none =>
      have : 0 < density n.val := by
        unfold density
        have : 0 < Std.U64.max := by scalar_tac
        omega
      simp [many,core.option.Option.is_some_and]
      omega
    | some b =>
      simp [many,core.option.Option.is_some_and,run,← dv,
        RoutingPolicy.dense_fan_in.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]
  · rw [ite_eq_right (show ¬ n ≥ shipped.pre.smt_min_inputs from many)]
    simp [many]

private theorem post (w : Workload) : RoutingPolicy.automatic_post_workers shipped w =
    ok (if Dense w ∨ (Large w ∧ Moderate w.command_inputs.val) then none
      else if Moderate w.command_inputs.val then some 8#usize
      else if Large w ∧ 16 ≤ w.command_inputs.val then some 12#usize else none) := by
  have many : (w.command_inputs ≥ shipped.pre.min_byte_route_inputs) = (16 ≤ w.command_inputs.val) := rfl
  simp only [RoutingPolicy.automatic_post_workers,large,moderate,dense,bind_ok,many]
  by_cases a : Dense w <;> by_cases b : Large w <;> by_cases c : Moderate w.command_inputs.val <;>
    by_cases d : 16 ≤ w.command_inputs.val <;> simp [a,b,c,d] <;> rfl

/-- How many expanded bytes widen a route to 16 workers. -/
def volume (w : Workload) : Nat :=
  if Large w then 2 ^ 30 else if 336 ≤ w.command_inputs.val then 64 * 2 ^ 20 else 256 * 2 ^ 20

/-- The automatic route: who gets one, how wide it is, and when it widens. -/
theorem automatic (w : Workload) (cap : Std.Usize) (count : w.command_inputs.val < Std.Usize.max) :
    ∃ p o, PRODUCTION = ok p ∧ RoutingPolicy.automatic_route p w cap = ok o ∧
      (o.isSome = true ↔ 12 ≤ cap.val ∧ Admitted w) ∧
      ∀ plan, o = some plan → plan.bootstrap_workers.val = 8 ∧
        plan.post_workers.val = (if Large w then 12 else 8) ∧
        (plan.late_post.isSome = true ↔ 16 ≤ cap.val) ∧
        ∀ late, plan.late_post = some late → late.workers.val = 16 ∧
          ∀ units bytes, LatePostRoute.applies late w.command_inputs units bytes =
            ok (decide (1024 ≤ units.val ∧ volume w ≤ bytes.val)) := by
  have unmoved : (1#u64 <<< 30#i32 : Result Std.U64) = ok 1073741824#u64 := Straight.shl _ _ (by decide)
  have narrow := core.cmp.impls.OrdUsize.min_val 8#usize cap
  have wide := core.cmp.impls.OrdUsize.min_val 12#usize cap
  have ceiling : (core.num.Usize.MAX).val = Std.Usize.max := by simp
  by_cases room : 12 ≤ cap.val
  swap
  · refine ⟨shipped,none,production,?_,by simp [room],by simp⟩
    rw [RoutingPolicy.automatic_route,ite_eq_left (show cap < shipped.widths.wide from Nat.lt_of_not_le room)]
  have enter : ¬ cap < shipped.widths.wide := Nat.not_lt.mpr room
  have sixteen : decide (cap ≥ shipped.widths.expanded) = decide (16 ≤ cap.val) := rfl
  have opened : ∀ v, RoutingPolicy.automatic_post_workers shipped w = ok (some v) →
      RoutingPolicy.automatic_route shipped w cap = (do
        let least ← (if v = 8#usize then ok 268435456#u64 else ok 1073741824#u64 : Result Std.U64)
        ok (some { bootstrap_workers := core.cmp.impls.OrdUsize.min 8#usize cap
                   post_workers := core.cmp.impls.OrdUsize.min v cap
                   late_post := if 16 ≤ cap.val then some
                     { min_command_inputs := if v = 8#usize then 336#usize else core.num.Usize.MAX
                       min_expanded_units := 1024#usize, min_expanded_bytes := 67108864#u64
                       volume_only_bytes := least, workers := 16#usize } else none })) := by
    intro v h
    rw [RoutingPolicy.automatic_route,ite_eq_right enter]
    simp only [h,bind_ok,core.option.Try.branch,lift,sixteen,core.bool.Bool.then_some]
    have eight : shipped.widths.narrow = 8#usize := rfl
    simp only [eight]
    by_cases a : v = 8#usize <;> by_cases b : 16 ≤ cap.val <;> simp only [a,b,ite_true,ite_false,unmoved,bind_ok,decide_true,decide_false] <;> rfl
  have closed : RoutingPolicy.automatic_post_workers shipped w = ok none →
      RoutingPolicy.automatic_route shipped w cap = ok none := by
    intro h
    rw [RoutingPolicy.automatic_route,ite_eq_right enter]
    simp only [h,bind_ok,core.option.Try.branch]
    rfl
  have chosen := post w
  have v8 : (8#usize).val = 8 := by simp
  have v12 : (12#usize).val = 12 := by simp
  have finish : ∀ (v : Std.Usize) (least : Std.U64) (floor : Std.Usize), v.val = (if Large w then 12 else 8) →
      Admitted w → (∀ bytes : Std.U64, (if floor.val ≤ w.command_inputs.val ∧ 67108864 ≤ bytes.val then true
        else decide (least.val ≤ bytes.val)) = decide (volume w ≤ bytes.val)) →
      RoutingPolicy.automatic_route shipped w cap = ok (some
        { bootstrap_workers := core.cmp.impls.OrdUsize.min 8#usize cap
          post_workers := core.cmp.impls.OrdUsize.min v cap
          late_post := if 16 ≤ cap.val then some
            { min_command_inputs := floor, min_expanded_units := 1024#usize, min_expanded_bytes := 67108864#u64
              volume_only_bytes := least, workers := 16#usize } else none }) →
      ∃ p o, PRODUCTION = ok p ∧ RoutingPolicy.automatic_route p w cap = ok o ∧
        (o.isSome = true ↔ 12 ≤ cap.val ∧ Admitted w) ∧
        ∀ plan, o = some plan → plan.bootstrap_workers.val = 8 ∧
          plan.post_workers.val = (if Large w then 12 else 8) ∧
          (plan.late_post.isSome = true ↔ 16 ≤ cap.val) ∧
          ∀ late, plan.late_post = some late → late.workers.val = 16 ∧
            ∀ units bytes, LatePostRoute.applies late w.command_inputs units bytes =
              ok (decide (1024 ≤ units.val ∧ volume w ≤ bytes.val)) := by
    intro v least floor vv ad test run
    refine ⟨shipped,_,production,run,by simp [room,ad],?_⟩
    rintro _ ⟨⟩
    have := core.cmp.impls.OrdUsize.min_val v cap
    refine ⟨narrow.trans (by omega),this.trans (by rw [vv]; split <;> omega),by simp,?_⟩
    intro late h
    by_cases b : 16 ≤ cap.val
    swap
    · simp [b] at h
    simp only [b,ite_true,Option.some.injEq] at h
    subst h
    refine ⟨by simp,fun units bytes => ?_⟩
    have t := test bytes
    have u1 : (units ≥ 1024#usize) = (1024 ≤ units.val) := rfl
    have u2 : (w.command_inputs ≥ floor) = (floor.val ≤ w.command_inputs.val) := rfl
    have u3 : (bytes ≥ 67108864#u64) = (67108864 ≤ bytes.val) := rfl
    have u4 : (bytes ≥ least) = (least.val ≤ bytes.val) := rfl
    simp only [LatePostRoute.applies,u1,u2,u3,u4]
    by_cases a : 1024 ≤ units.val <;> by_cases c : floor.val ≤ w.command_inputs.val <;>
      by_cases d : 67108864 ≤ bytes.val <;> simp [a,c,d] at t ⊢ <;> exact t
  by_cases ad : Admitted w
  · have ad' := ad
    unfold Admitted at ad'
    by_cases big : Large w
    · rw [ite_eq_left big] at ad'
      simp only [ad',big,true_and,and_false,or_self,ite_false,ite_true] at chosen
      have run := opened _ chosen
      have ne : ¬ (12#usize : Std.Usize) = 8#usize := by decide
      simp only [ne,ite_false,bind_ok] at run
      refine finish 12#usize 1073741824#u64 core.num.Usize.MAX (by simp [big]) ad (fun bytes => ?_) run
      rw [ite_eq_right (by omega)]
      simp [volume,big]
    · rw [ite_eq_right big] at ad'
      have sparse : ¬ Dense w := fun h => by
        have := h.1
        have := ad'.2
        omega
      simp only [ad',big,sparse,false_and,or_self,ite_false,ite_true] at chosen
      have run := opened _ chosen
      simp only [ite_true,bind_ok] at run
      refine finish 8#usize 268435456#u64 336#usize (by simp [big]) ad (fun bytes => ?_) run
      have : (336#usize).val = 336 := by simp
      have : (268435456#u64).val = 268435456 := by simp
      simp only [volume,big,ite_false]
      by_cases many : 336 ≤ w.command_inputs.val
      · by_cases enough : 67108864 ≤ bytes.val <;> simp [many,enough]
        omega
      · simp [many]
  · have shut : RoutingPolicy.automatic_post_workers shipped w = ok none := by
      rw [chosen]
      unfold Admitted at ad
      by_cases big : Large w <;> by_cases mid : Moderate w.command_inputs.val <;>
        by_cases many : 16 ≤ w.command_inputs.val <;> by_cases thick : Dense w <;> simp_all
    exact ⟨shipped,none,production,closed shut,by simp [ad],by simp⟩

private def Bounded (full : Std.Usize) (r : Result Std.Usize) : Prop := ∃ v, r = ok v ∧ 0 < v.val ∧ v.val ≤ full.val

private theorem capped (x full : Std.Usize) (h : 0 < full.val) (hx : 0 < x.val) :
    Bounded full (ok (core.cmp.impls.OrdUsize.min x full)) := by
  have := core.cmp.impls.OrdUsize.min_val x full
  exact ⟨_,rfl,by omega,by omega⟩

/-- A single pool never exceeds the full width or drops to nothing. -/
theorem single (shape : SinglePoolWorkload) (cap siblings : Std.Usize) (some_ : 0 < cap.val) :
    ∃ p full workers, PRODUCTION = ok p ∧ RoutingPolicy.cap_default_workers p cap siblings = ok full ∧
      full.val = (if 1 < siblings.val then min cap.val 24 else cap.val) ∧
      RoutingPolicy.single_workers p shape full = ok workers ∧ 0 < workers.val ∧ workers.val ≤ full.val := by
  have total : ∀ {F : Type} (f : core.ops.function.FnOnce F Std.U64 Bool) (x : Option Std.U64) (c : F),
      (∀ b, ∃ v, f.call_once c b = ok v) → ∃ v, core.option.Option.is_some_and f x c = ok v := by
    intro F f x c h
    cases x with
    | none => exact ⟨false,rfl⟩
    | some b => exact h b
  obtain ⟨full,select,fv⟩ : ∃ full, RoutingPolicy.cap_default_workers shipped cap siblings = ok full ∧
      full.val = (if 1 < siblings.val then min cap.val 24 else cap.val) := by
    by_cases smt : 1 < siblings.val
    · refine ⟨core.cmp.impls.OrdUsize.min cap 24#usize,?_,by rw [ite_eq_left smt]; exact core.cmp.impls.OrdUsize.min_val ..⟩
      rw [RoutingPolicy.cap_default_workers,ite_eq_left (show siblings > 1#usize from smt)]
      rfl
    · refine ⟨cap,?_,by rw [ite_eq_right smt]⟩
      rw [RoutingPolicy.cap_default_workers,ite_eq_right (show ¬ siblings > 1#usize from smt)]
  have pos : 0 < full.val := by split at fv <;> omega
  suffices Bounded full (RoutingPolicy.single_workers shipped shape full) by
    obtain ⟨v,run,lo,hi⟩ := this
    exact ⟨shipped,full,v,production,select,fv,run,lo,hi⟩
  obtain ⟨⟨n,bytes⟩,files,small⟩ := shape
  obtain ⟨half,halve,_⟩ := UScalar.div_spec shipped.pre.small_link_bytes (y := 2#u64) (by decide)
  obtain ⟨share,split_,_⟩ := UScalar.div_spec n (y := shipped.pre.inputs_per_worker) (by decide)
  obtain ⟨d,density,_⟩ := dense_bytes n
  obtain ⟨a,ha⟩ := total RoutingPolicy.single_workers.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool bytes
    shipped.pre.small_link_bytes (fun b => by
      simp [RoutingPolicy.single_workers.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,halve])
  obtain ⟨b,hb⟩ := total RoutingPolicy.single_workers.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64Bool bytes
    shipped.pre.small_link_bytes (fun b => ⟨_,rfl⟩)
  obtain ⟨c,hc⟩ := total RoutingPolicy.single_workers.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64Bool bytes
    shipped.pre.small_link_bytes (fun b => by
      simp [RoutingPolicy.single_workers.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,halve])
  obtain ⟨e,he⟩ := total RoutingPolicy.single_workers.closure_3.Insts.CoreOpsFunctionFnOnceTupleU64Bool bytes
    (shipped,n) (fun b => by
      simp [RoutingPolicy.single_workers.closure_3.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,density])
  have all : Bounded full (ok full) := ⟨_,rfl,pos,le_rfl⟩
  have most := core.cmp.impls.OrdUsize.max_val share shipped.widths.minimum
  have four : shipped.widths.minimum.val = 4 := rfl
  have spread := capped (core.cmp.impls.OrdUsize.max share shipped.widths.minimum) full pos (by omega)
  have thin : Bounded full (ok (core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min
      (core.cmp.impls.OrdUsize.max share shipped.widths.minimum) full) shipped.widths.narrow)) := by
    obtain ⟨v,ve,lo,hi⟩ := spread
    simp only [ok.injEq] at ve
    subst ve
    have := core.cmp.impls.OrdUsize.min_val (core.cmp.impls.OrdUsize.min
      (core.cmp.impls.OrdUsize.max share shipped.widths.minimum) full) shipped.widths.narrow
    have : shipped.widths.narrow.val = 8 := rfl
    exact ⟨_,rfl,by omega,by omega⟩
  have fixed : ∀ x : Std.Usize, 0 < x.val → Bounded full (ok (core.cmp.impls.OrdUsize.min x full)) :=
    fun x => capped x full pos
  have choice : ∀ {p : Prop} [Decidable p] {x y : Result Std.Usize}, Bounded full x → Bounded full y →
      Bounded full (if p then x else y) := by
    intro p _ x y hx hy
    split
    · exact hx
    · exact hy
  by_cases big : Large ⟨n,bytes⟩ <;>
    simp only [RoutingPolicy.single_workers,large,moderate,dense,ha,hb,hc,he,split_,lift,bind_ok,big,decide_true,
      decide_false,Bool.false_eq_true,ite_true,ite_false]
  all_goals repeat' apply choice
  all_goals first
    | exact all
    | exact spread
    | exact thin
    | exact fixed shipped.widths.wide (by decide)
    | exact fixed shipped.widths.minimum (by decide)
    | exact fixed shipped.widths.dense_fan_in (by decide)
    | exact fixed 2#usize (by decide)

/-- Expansion widens only a small pool with enough work. -/
theorem refinement (current cap : Std.Usize) (w : ExpandedWorkload) :
    ∃ p o, PRODUCTION = ok p ∧ RoutingPolicy.expanded_refinement p current w cap = ok o ∧
      ∀ wider, o = some wider → current.val ≤ 4 ∧ current.val < wider.val ∧ wider.val ≤ cap.val ∧
        512 ≤ w.units.val ∧ 64 * 2 ^ 20 ≤ w.bytes.val := by
  suffices ∃ o, RoutingPolicy.expanded_refinement shipped current w cap = ok o ∧
      ∀ wider, o = some wider → current.val ≤ 4 ∧ current.val < wider.val ∧ wider.val ≤ cap.val ∧
        512 ≤ w.units.val ∧ 64 * 2 ^ 20 ≤ w.bytes.val from
    this.imp (fun _ h => h) |>.elim fun o h => ⟨shipped,o,production,h⟩
  have least := fun x => core.cmp.impls.OrdUsize.min_val x cap
  have none_ : ∀ {q : Std.Usize → Prop}, ∃ o : Option Std.Usize, (ok none : Result (Option Std.Usize)) = ok o ∧
      ∀ wider, o = some wider → q wider := ⟨none,rfl,by simp⟩
  have some_ : ∀ x : Std.Usize, ¬ current > shipped.widths.minimum → ¬ w.units < shipped.expanded.min_units →
      ¬ w.bytes < shipped.expanded.min_bytes → ∃ o, core.bool.Bool.then_some
        (decide (core.cmp.impls.OrdUsize.min x cap > current)) (core.cmp.impls.OrdUsize.min x cap) = ok o ∧
      ∀ wider, o = some wider → current.val ≤ 4 ∧ current.val < wider.val ∧ wider.val ≤ cap.val ∧
        512 ≤ w.units.val ∧ 64 * 2 ^ 20 ≤ w.bytes.val := by
    intro x a b c
    have a : current.val ≤ 4 := Nat.not_lt.mp a
    have b : 512 ≤ w.units.val := Nat.not_lt.mp b
    have c : 67108864 ≤ w.bytes.val := Nat.not_lt.mp c
    have := least x
    by_cases more : current.val < (core.cmp.impls.OrdUsize.min x cap).val
    · refine ⟨some _,by rw [decide_eq_true (show core.cmp.impls.OrdUsize.min x cap > current from more)]; rfl,?_⟩
      rintro _ ⟨⟩
      omega
    · exact ⟨none,by rw [decide_eq_false (show ¬ core.cmp.impls.OrdUsize.min x cap > current from more)]; rfl,by simp⟩
  simp only [RoutingPolicy.expanded_refinement,lift,bind_ok]
  repeat' split
  all_goals first
    | exact none_
    | exact some_ _ (by assumption) (by assumption) (by assumption)

set_option maxHeartbeats 1000000 in
/-- An explicit width is staged only when it is far wider than the shape needs. -/
theorem explicit (w : Workload) (cap : Std.Usize) :
    ∃ p o, PRODUCTION = ok p ∧ RoutingPolicy.explicit_wide_route p (some cap) w = ok o ∧
      (o.isSome = true ↔ 64 ≤ w.command_inputs.val ∧ (if w.command_inputs.val < 512 then 64 else 32) < cap.val) ∧
      ∀ plan, o = some plan → 0 < plan.bootstrap_workers.val ∧
        plan.bootstrap_workers.val ≤ plan.post_workers.val ∧ plan.post_workers.val ≤ cap.val ∧
        plan.late_post = none := by
  have least := fun x y => core.cmp.impls.OrdUsize.min_val x y
  obtain ⟨d,density,_⟩ := dense_bytes w.command_inputs
  obtain ⟨light,hl⟩ : ∃ v, core.option.Option.is_some_and
      RoutingPolicy.explicit_wide_route.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool w.estimated_bytes
      (shipped,w.command_inputs) = ok v := by
    cases w.estimated_bytes with
    | none => exact ⟨false,rfl⟩
    | some b =>
      simp [core.option.Option.is_some_and,
        RoutingPolicy.explicit_wide_route.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,density]
  let goal := fun r : Result (Option AutomaticRoute) => ∃ o, r = ok o ∧
      (o.isSome = true ↔ 64 ≤ w.command_inputs.val ∧ (if w.command_inputs.val < 512 then 64 else 32) < cap.val) ∧
      ∀ plan, o = some plan → 0 < plan.bootstrap_workers.val ∧
        plan.bootstrap_workers.val ≤ plan.post_workers.val ∧ plan.post_workers.val ≤ cap.val ∧
        plan.late_post = none
  suffices goal (RoutingPolicy.explicit_wide_route shipped (some cap) w) by
    obtain ⟨o,h⟩ := this
    exact ⟨shipped,o,production,h⟩
  have refuse : ¬ (64 ≤ w.command_inputs.val ∧ (if w.command_inputs.val < 512 then 64 else 32) < cap.val) →
      goal (ok none) := fun h => ⟨none,rfl,by simp only [h,iff_false]; simp,by simp⟩
  have stage : ∀ first_ last : Std.Usize, 64 ≤ w.command_inputs.val →
      (if w.command_inputs.val < 512 then 64 else 32) < cap.val → 0 < first_.val → first_.val ≤ 24 → 0 < last.val →
      last.val ≤ cap.val →
      goal (core.bool.Bool.then_some (decide (core.cmp.impls.OrdUsize.min first_ last < cap))
        { bootstrap_workers := core.cmp.impls.OrdUsize.min first_ last, post_workers := last, late_post := none }) := by
    intro first_ last enough wide lo hi pos cap_
    have m := least first_ last
    have : 32 < cap.val := by split at wide <;> omega
    rw [decide_eq_true (show core.cmp.impls.OrdUsize.min first_ last < cap from (by omega : _ < cap.val))]
    refine ⟨some _,rfl,by simp [enough,wide],?_⟩
    rintro _ ⟨⟩
    exact ⟨by simp only; omega,by simp only; omega,cap_,rfl⟩
  have a : (w.command_inputs < shipped.explicit.min_inputs) = (w.command_inputs.val < 64) := rfl
  have b : (w.command_inputs < shipped.explicit.large_inputs) = (w.command_inputs.val < 512) := rfl
  have c : (w.command_inputs < shipped.explicit.moderate_inputs) = (w.command_inputs.val < 300) := rfl
  have e : (cap ≤ shipped.explicit.moderate_wide_pool) = (cap.val ≤ 64) := rfl
  have f : (cap ≤ shipped.explicit.wide_pool) = (cap.val ≤ 32) := rfl
  have twelve := least shipped.widths.wide cap
  have v12 : shipped.widths.wide.val = 12 := rfl
  have same : ({ shipped with widths := shipped.widths } : RoutingPolicy) = shipped := rfl
  simp only [RoutingPolicy.explicit_wide_route,core.option.Try.branch,bind_ok,a,b,c]
  by_cases few : w.command_inputs.val < 64
  · rw [ite_eq_left few]
    exact refuse (by omega)
  rw [ite_eq_right few]
  by_cases mid : w.command_inputs.val < 512
  · simp only [mid,ite_true,bind_ok,e,lift,same,large]
    by_cases narrow : cap.val ≤ 64
    · rw [ite_eq_left narrow]
      exact refuse (by simp only [mid,ite_true]; omega)
    rw [ite_eq_right narrow]
    have wide : (if w.command_inputs.val < 512 then 64 else 32) < cap.val := by rw [ite_eq_left mid]; omega
    by_cases small : w.command_inputs.val < 300
    · simp only [small,ite_true,bind_ok]
      exact stage shipped.widths.narrow _ (by omega) wide (by decide) (by decide) (by omega) (by omega)
    · simp only [small,ite_false]
      change goal (do
        let i ← do
          let l ← RoutingPolicy.byte_large shipped w
          if l = true then ok shipped.widths.wide else ok shipped.widths.bootstrap
        core.bool.Bool.then_some (decide (core.cmp.impls.OrdUsize.min i
            (core.cmp.impls.OrdUsize.min shipped.widths.wide cap) < cap))
          { bootstrap_workers := core.cmp.impls.OrdUsize.min i (core.cmp.impls.OrdUsize.min shipped.widths.wide cap)
            post_workers := core.cmp.impls.OrdUsize.min shipped.widths.wide cap, late_post := none })
      rw [large]
      by_cases big : Large w <;> simp only [big,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,bind_ok] <;>
        first
          | exact stage shipped.widths.wide (core.cmp.impls.OrdUsize.min shipped.widths.wide cap) (by omega) wide (by decide) (by decide) (by omega) (by omega)
          | exact stage shipped.widths.bootstrap (core.cmp.impls.OrdUsize.min shipped.widths.wide cap) (by omega) wide (by decide) (by decide) (by omega) (by omega)
  · have small : ¬ w.command_inputs.val < 300 := by omega
    simp only [mid,small,ite_false,bind_ok,f,lift,same,hl]
    by_cases narrow : cap.val ≤ 32
    · rw [ite_eq_left narrow]
      exact refuse (by simp only [mid,ite_false]; omega)
    rw [ite_eq_right narrow]
    have wide : (if w.command_inputs.val < 512 then 64 else 32) < cap.val := by rw [ite_eq_right mid]; omega
    change goal (do
      let i ← do
        let l ← core.option.Option.is_some_and
          RoutingPolicy.explicit_wide_route.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool w.estimated_bytes
          (shipped,w.command_inputs)
        if l = true then ok shipped.widths.narrow else ok shipped.widths.smt_ceiling
      core.bool.Bool.then_some (decide (core.cmp.impls.OrdUsize.min i cap < cap))
        { bootstrap_workers := core.cmp.impls.OrdUsize.min i cap, post_workers := cap, late_post := none })
    rw [hl]
    cases light <;> simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok] <;> first
      | exact stage shipped.widths.narrow _ (by omega) wide (by decide) (by decide) (by omega) le_rfl
      | exact stage shipped.widths.smt_ceiling _ (by omega) wide (by decide) (by decide) (by omega) le_rfl

/-- Each admitted worker has room for two logical CPUs in any domain containing
at least half the allowed CPUs. Multiplication in the specification is unbounded. -/
theorem placement (policy : RoutingPolicy) (workers cpus : Std.Usize) :
    RoutingPolicy.small_elf_cache_domain policy workers cpus =
      ok (decide (2 ≤ workers.val ∧ workers.val ≤ 8 ∧ 24 ≤ cpus.val ∧ 4 * workers.val ≤ cpus.val)) := by
  obtain ⟨limit,divide,value⟩ := UScalar.div_spec cpus (y := 4#usize) (by decide)
  simp [RoutingPolicy.small_elf_cache_domain, core.ops.range.RangeInclusive.new,
    core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdUsize.le, divide]
  have value' : limit.val = cpus.val / 4 := value
  split
  · have h : ¬2 ≤ workers.val := by omega
    simp [h]
  · have h : 2 ≤ workers.val := by omega
    simp [h, value', Nat.le_div_iff_mul_le (by decide : 0 < 4), Nat.mul_comm]
    split <;> simp_all
    split <;> simp_all

#print axioms automatic
#print axioms single
#print axioms refinement
#print axioms explicit
#print axioms placement
end PoolRoutes
