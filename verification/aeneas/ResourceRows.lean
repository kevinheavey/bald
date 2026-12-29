import PeResourcesRead
import ResourceStore

/-! What Bald reads from the resource tree of an object. If it succeeds, then each level of the tree has the entries that it says, in their order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resources_read
open bald_pe_resource_values.names (Name)
open ResourceStore (num)
namespace ResourceRows
set_option linter.unusedSimpArgs false

theorem got {α β} {r : Result α} {f : α → Result β} {y : β} (h : (do let x ← r; f x) = ok y) : ∃ x, r = ok x ∧ f x = ok y := by
  change Aeneas.Std.bind r f = ok y at h
  cases r with
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
  | vis => simp at h
  | div => simp at h

theorem step {α β} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | cont x' => loop body x' = ok y | done z => z = y := by
  rw [loop.eq_def] at h
  obtain ⟨c,run,h⟩ := got h
  refine ⟨c,run,?_⟩
  cases c with
  | cont x' => exact h
  | done z => simpa using h

theorem next_none (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val+1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ h)
  exact ⟨b.start,v,run⟩

theorem pushed {α} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; rw [← h]; simp
  · simp at h

theorem passed {T E : Type} {e : E} {y : core.result.Result T E}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e) = ok y) : y = .Err e := by
  simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] using h.symm

/-! ## Numbers -/

private theorem cut (s : Slice Std.U8) (i n : Std.Usize) {o : Option (Slice Std.U8)} (h : bald_binary_read.slice s i n = ok o) :
    ∀ v, o = some v → i.val+n.val ≤ s.val.length ∧ v.val = Stub.field s.val i.val n.val := by
  intro v is
  subst is
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec i n
  cases sum : Std.Usize.checked_add i n with
  | none => simp [bald_binary_read.slice,bald_binary_read.range_end,lift,sum,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some j =>
    rw [sum] at add
    have eq : j.val = i.val + n.val := add.2.1
    by_cases fit : i.val+n.val ≤ s.val.length
    · refine ⟨fit,?_⟩
      simp [bald_binary_read.slice,bald_binary_read.range_end,lift,sum,core.option.Option.filter,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,eq,fit,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
      rw [← h]
      simp [List.slice,Stub.field]
    · simp [bald_binary_read.slice,bald_binary_read.range_end,lift,sum,core.option.Option.filter,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,eq,fit,core.option.FromResidual.from_residual] at h

theorem read16 {s : Slice Std.U8} {i : Std.Usize} {v : Std.U16} (h : bald_binary_read.read_u16_le s i = ok (some v)) : i.val+2 ≤ s.val.length ∧ v.val = num s.val i.val 2 := by
  unfold bald_binary_read.read_u16_le at h
  obtain ⟨o,ho,h⟩ := got h
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some x =>
    obtain ⟨fit,val⟩ := cut s i 2#usize ho x rfl
    have len : x.length = (2#usize : Std.Usize).val := by rw [Slice.length,val]; simp [Stub.field]; simp at fit; omega
    simp only [bind_ok,core.option.Try.branch,core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift] at h
    simp at h
    refine ⟨by simpa using fit,?_⟩
    rw [← h,Stub.word16,Array.from_val]
    exact congrArg Stub.unsigned val

theorem read32 {s : Slice Std.U8} {i : Std.Usize} {v : Std.U32} (h : bald_binary_read.read_u32_le s i = ok (some v)) : i.val+4 ≤ s.val.length ∧ v.val = num s.val i.val 4 := by
  unfold bald_binary_read.read_u32_le at h
  obtain ⟨o,ho,h⟩ := got h
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some x =>
    obtain ⟨fit,val⟩ := cut s i 4#usize ho x rfl
    have len : x.length = (4#usize : Std.Usize).val := by rw [Slice.length,val]; simp [Stub.field]; simp at fit; omega
    simp only [bind_ok,core.option.Try.branch,core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift] at h
    simp at h
    refine ⟨by simpa using fit,?_⟩
    rw [← h,Stub.word32,Array.from_val]
    exact congrArg Stub.unsigned val

private theorem must {T : Type} {o : Option T} {e : Str} {r : core.result.Result T Str} (h : core.option.Option.ok_or o e = ok r) {v : T} (is : r = .Ok v) : o = some v := by
  subst is; cases o <;> simp [core.option.Option.ok_or] at h; rw [h]

theorem field_run {s : Slice Std.U8} {i : Std.Usize} {v : Std.U32} (h : tree.field s i = ok (.Ok v)) : i.val+4 ≤ s.val.length ∧ v.val = num s.val i.val 4 := by
  unfold tree.field at h
  obtain ⟨o,ho,h⟩ := got h
  rw [must h rfl] at ho
  exact read32 ho

/-- The top bit of a word, and the rest. -/
theorem top_bit (v : Std.U32) : ((v &&& 2147483648#u32) = 0#u32 ↔ v.val < 2^31) ∧ (UScalar.cast .Usize (v &&& 2147483647#u32) : Std.Usize).val = v.val%2^31 := by
  have lt : v.val < 2^32 := by scalar_tac
  have low : (v &&& 2147483647#u32).val = v.val%2^31 := by
    have : (v &&& 2147483647#u32).val = v.val &&& (2^31-1) := by simp [UScalar.val_and]
    rw [this,Nat.and_two_pow_sub_one_eq_mod]
  have high : (v &&& 2147483648#u32).val = v.val &&& 2^31 := by simp [UScalar.val_and]
  refine ⟨?_,by simp only [U32.cast_Usize_val_eq,low]⟩
  have bit : v.val &&& 2^31 = if v.val.testBit 31 then 2^31 else 0 := by
    rw [Nat.and_two_pow]; cases v.val.testBit 31 <;> simp
  constructor
  · intro z
    rw [z] at high
    by_contra ge
    have : v.val.testBit 31 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [Nat.reducePow] at *; simp; omega
    rw [bit,this] at high
    simp at high
  · intro small
    apply UScalar.eq_of_val_eq
    rw [high,bit,Nat.testBit_lt_two_pow small]; rfl

/-! ## Directories -/

/-- The string at `p`. -/
def TextAt (l : List Std.U8) (p : Nat) (cs : List Std.U16) : Prop := p+2+2*cs.length ≤ l.length ∧ num l p 2 = cs.length ∧ ∀ (i : Nat) c, cs[i]? = some c → num l (p+2+2*i) 2 = c.val

/-- The first word of the entry at `p`. -/
def NameAt (l : List Std.U8) (p : Nat) : Name → Prop
  | .Id id => id.val < 2^31 ∧ num l p 4 = id.val
  | .String cs => ∃ s < 2^31, num l p 4 = s+2^31 ∧ TextAt l s cs.val

/-- The directory at `p` has these entries. -/
structure DirAt (l : List Std.U8) (p : Nat) (es : List tree.Entry) : Prop where
  room : p+16+8*es.length ≤ l.length
  count : num l (p+12) 2+num l (p+14) 2 = es.length
  each : ∀ (i : Nat) e, es[i]? = some e → NameAt l (p+16+8*i) e.name ∧ num l (p+20+8*i) 4 = e.offset.val

private theorem string_loop {s : Slice Std.U8} {at_ hi : Std.Usize} (small : at_.val < 2^31) (few : hi.val < 65536) (n : Nat) : ∀ (i : Std.Usize) (cs : alloc.vec.Vec Std.U16) (r : alloc.vec.Vec Std.U16),
    hi.val-i.val = n → i.val ≤ hi.val → tree.string_loop ⟨i,hi⟩ s at_ cs = ok (.Ok r) →
      ∃ xs, r.val = cs.val ++ xs ∧ xs.length = n ∧ ∀ (k : Nat) c, xs[k]? = some c → at_.val+2+2*(i.val+k)+2 ≤ s.val.length ∧ num s.val (at_.val+2+2*(i.val+k)) 2 = c.val := by
  have top : (2:Nat)^32-1 ≤ Std.Usize.max := by scalar_tac
  simp only [Nat.reducePow] at small top
  induction n with
  | zero =>
    intro i cs r left le h
    unfold tree.string_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.string_loop.body,next_none i hi (by omega),bind_ok,uncurry,bind_tc_ok] at run
    simp at run
    subst run
    simp at h
    exact ⟨[],by simp [h],rfl,by simp⟩
  | succ n ih =>
    intro i cs r left le h
    unfold tree.string_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,nx⟩ := next_some i hi (by omega)
    obtain ⟨a,add,wadd,av⟩ := Straight.plusSize at_ 2#usize (by simp; omega)
    obtain ⟨b,mul,wmul,bv⟩ := Straight.timesSize i 2#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at av bv
    obtain ⟨p,add',wadd',pv⟩ := Straight.plusSize a b (by omega)
    simp only [tree.string_loop.body,nx,bind_ok,uncurry,bind_tc_ok,add,wadd,mul,wmul,add',wadd',lift] at run
    obtain ⟨o,ho,run⟩ := got run
    obtain ⟨r1,h1,run⟩ := got run
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      obtain ⟨r2,h2,run⟩ := got run
      simp at run
      subst run
      have := passed h2
      subst this
      simp at h
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      obtain ⟨cs',push,run⟩ := got run
      simp at run
      subst run
      have o_ := must h1 rfl
      subst o_
      obtain ⟨fit,val⟩ := read16 ho
      obtain ⟨xs,a1,a2,a3⟩ := ih j cs' r (by omega) (by omega) h
      refine ⟨v :: xs,by rw [a1,pushed push]; simp,by simp [a2],fun k c hk => ?_⟩
      cases k with
      | zero =>
        simp at hk; subst hk
        rw [show at_.val+2+2*(i.val+0) = p.val by omega]
        exact ⟨fit,val.symm⟩
      | succ k =>
        have := a3 k c (by simpa using hk)
        rwa [show j.val+k = i.val+(k+1) by omega] at this

theorem string_run {s : Slice Std.U8} {at_ : Std.Usize} {r : alloc.vec.Vec Std.U16} (small : at_.val < 2^31) (h : tree.string s at_ = ok (.Ok r)) : TextAt s.val at_.val r.val := by
  unfold tree.string at h
  replace h := got h; obtain ⟨o,ho,h⟩ := h
  replace h := got h; obtain ⟨r1,h1,h⟩ := h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have := passed h
    simp at this
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have o_ := must h1 rfl
    subst o_
    obtain ⟨fit,val⟩ := read16 ho
    have wide : (core.convert.num.FromUsizeU16.from v).val = v.val := U16.cast_Usize_val_eq v
    simp only [lift,bind_ok,bind_tc_ok] at h
    obtain ⟨xs,a1,a2,a3⟩ := string_loop small (by rw [wide]; scalar_tac) _ 0#usize _ r rfl (Nat.zero_le _) h
    have a1 : r.val = xs := by simpa using a1
    have a2 : xs.length = v.val := by simpa [wide] using a2
    refine ⟨?_,by rw [a1,a2,val],fun i c hc => ?_⟩
    · rw [a1]
      by_cases z : xs.length = 0
      · omega
      · have := (a3 (xs.length-1) _ (List.getElem?_eq_getElem (by omega))).1
        simp at this; omega
    · rw [a1] at hc
      have := (a3 i c hc).2
      simpa using this

set_option maxHeartbeats 1000000 in
private theorem directory_loop {s : Slice Std.U8} {at_ hi : Std.Usize} (small : at_.val < 2^31) (few : hi.val < 2*65536) (n : Nat) :
    ∀ (i : Std.Usize) (es r : alloc.vec.Vec tree.Entry), hi.val-i.val = n → i.val ≤ hi.val → tree.directory_loop ⟨i,hi⟩ s at_ es = ok (.Ok r) →
      ∃ xs, r.val = es.val ++ xs ∧ xs.length = n ∧ ∀ (k : Nat) e, xs[k]? = some e → at_.val+24+8*(i.val+k) ≤ s.val.length ∧ NameAt s.val (at_.val+16+8*(i.val+k)) e.name ∧
        num s.val (at_.val+20+8*(i.val+k)) 4 = e.offset.val := by
  have top : (2:Nat)^32-1 ≤ Std.Usize.max := by scalar_tac
  simp only [Nat.reducePow,Nat.reduceMul] at small top few
  induction n with
  | zero =>
    intro i es r left le h
    unfold tree.directory_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [tree.directory_loop.body,next_none i hi (by omega),bind_ok,uncurry,bind_tc_ok] at run
    simp at run
    subst run
    simp at h
    exact ⟨[],by simp [h],rfl,by simp⟩
  | succ n ih =>
    intro i es r left le h
    unfold tree.directory_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,nx⟩ := next_some i hi (by omega)
    obtain ⟨a,add,wadd,av⟩ := Straight.plusSize at_ 16#usize (by simp; omega)
    obtain ⟨b,mul,wmul,bv⟩ := Straight.timesSize i 8#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at av bv
    obtain ⟨p,add',wadd',pv⟩ := Straight.plusSize a b (by omega)
    obtain ⟨p4,add4,wadd4,p4v⟩ := Straight.plusSize p 4#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at p4v
    simp only [tree.directory_loop.body,nx,bind_ok,uncurry,bind_tc_ok,add,wadd,mul,wmul,add',wadd',add4,wadd4,lift] at run
    have failed : ∀ {e : Str}, (do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec tree.Entry) (core.convert.FromSame Str) (.Err e)
        ok (done r1)) = ok c → False := by
      intro e run
      replace run := got run; obtain ⟨r2,h2,run⟩ := run
      simp at run
      subst run
      have := passed h2
      subst this
      simp at h
    replace run := got run; obtain ⟨r1,h1,run⟩ := run
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      exact (failed run).elim
    | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨fit1,val1⟩ := field_run h1
    replace run := got run; obtain ⟨r2,h2,run⟩ := run
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      exact (failed run).elim
    | Ok v2 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨fit2,val2⟩ := field_run h2
    obtain ⟨bit,low⟩ := top_bit v
    -- Whatever the name is, the entry is added and the loop goes on.
    have go : ∀ (nm : Name) es', alloc.vec.Vec.push es { «name» := nm, offset := v2 } = ok es' → c = cont ({ start := j, «end» := hi },es') → NameAt s.val p.val nm →
        ∃ xs, r.val = es.val ++ xs ∧ xs.length = n+1 ∧ ∀ (k : Nat) e, xs[k]? = some e → at_.val+24+8*(i.val+k) ≤ s.val.length ∧ NameAt s.val (at_.val+16+8*(i.val+k)) e.name ∧
          num s.val (at_.val+20+8*(i.val+k)) 4 = e.offset.val := by
      intro nm es' push is named
      subst is
      obtain ⟨xs,a1,a2,a3⟩ := ih j es' r (by omega) (by omega) h
      refine ⟨{ «name» := nm, offset := v2 } :: xs,by rw [a1,pushed push]; simp,by simp [a2],fun k e hk => ?_⟩
      cases k with
      | zero =>
        simp at hk; subst hk
        rw [show at_.val+16+8*(i.val+0) = p.val by omega,show at_.val+20+8*(i.val+0) = p4.val by omega]
        exact ⟨by omega,named,val2.symm⟩
      | succ k =>
        have := a3 k e (by simpa using hk)
        rwa [show j.val+k = i.val+(k+1) by omega] at this
    by_cases zero : (v &&& 2147483648#u32) = 0#u32
    · rw [zero] at run
      simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at run
      replace run := got run; obtain ⟨es',push,run⟩ := run
      simp at run
      exact go (.Id v) es' push run.symm ⟨bit.mp zero,val1.symm⟩
    · rw [ite_eq_left (by simpa using zero)] at run
      replace run := got run; obtain ⟨r3,h3,run⟩ := run
      cases r3 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
        exact (failed run).elim
      | Ok cs =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      replace run := got run; obtain ⟨es',push,run⟩ := run
      simp at run
      have lt : v.val%2^31 < 2^31 := Nat.mod_lt _ (by decide)
      have text := string_run (by rw [low]; exact lt) h3
      rw [low] at text
      refine go (.String cs) es' push run.symm ⟨v.val%2^31,lt,?_,text⟩
      have ge : ¬ v.val < 2^31 := fun l => zero (bit.mpr l)
      have top : v.val < 2^32 := by scalar_tac
      rw [← val1]
      simp only [Nat.reducePow] at *
      omega

theorem directory_run {s : Slice Std.U8} {at_ : Std.Usize} {r : alloc.vec.Vec tree.Entry} (small : at_.val < 2^31) (h : tree.directory s at_ = ok (.Ok r)) : DirAt s.val at_.val r.val := by
  have top : (2:Nat)^32-1 ≤ Std.Usize.max := by scalar_tac
  have small' := small
  simp only [Nat.reducePow] at small' top
  unfold tree.directory at h
  obtain ⟨p12,a12,wa12,v12⟩ := Straight.plusSize at_ 12#usize (by simp; omega)
  obtain ⟨p14,a14,wa14,v14⟩ := Straight.plusSize at_ 14#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at v12 v14
  simp only [a12,wa12,a14,wa14,lift,bind_ok,bind_tc_ok] at h
  replace h := got h; obtain ⟨o,ho,h⟩ := h
  replace h := got h; obtain ⟨r1,h1,h⟩ := h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have := passed h; simp at this
  | Ok v =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
  have o_ := must h1 rfl
  subst o_
  obtain ⟨fit1,val1⟩ := read16 ho
  replace h := got h; obtain ⟨o,ho,h⟩ := h
  replace h := got h; obtain ⟨r1,h1,h⟩ := h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have := passed h; simp at this
  | Ok w =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
  have o_ := must h1 rfl
  subst o_
  obtain ⟨fit2,val2⟩ := read16 ho
  have wv : (core.convert.num.FromUsizeU16.from v).val = v.val := U16.cast_Usize_val_eq v
  have ww : (core.convert.num.FromUsizeU16.from w).val = w.val := U16.cast_Usize_val_eq w
  have bv : v.val < 65536 := by scalar_tac
  have bw : w.val < 65536 := by scalar_tac
  obtain ⟨n,add,wadd,nv⟩ := Straight.plusSize (core.convert.num.FromUsizeU16.from v) (core.convert.num.FromUsizeU16.from w) (by omega)
  simp only [add,wadd,bind_ok] at h
  obtain ⟨xs,a1,a2,a3⟩ := directory_loop small (by omega) _ 0#usize _ r rfl (Nat.zero_le _) h
  have a1 : r.val = xs := by simpa using a1
  have a2 : xs.length = n.val := by simpa using a2
  refine ⟨?_,by rw [a1,← v12,← v14,← val1,← val2]; omega,fun i e he => ?_⟩
  · rw [a1]
    by_cases z : xs.length = 0
    · omega
    · have := (a3 (xs.length-1) _ (List.getElem?_eq_getElem (by omega))).1
      simp at this; omega
  · rw [a1] at he
    have := (a3 i e he).2
    simpa using this

/-! ## The tree -/

/-- This entry leads to the directory at `d`. -/
def Leads (e : tree.Entry) (d : Nat) : Prop := d < 2^31 ∧ e.offset.val = d+2^31

/-- Bald's row for a language entry `e` is what the entry and that of its data say. -/
structure RowOf (l : List Std.U8) (typ name1 : Name) (e : tree.Entry) (r : tree.Row) : Prop where
  typ : r.typ = typ
  title : r.name = name1
  language : e.name = .Id r.language
  leaf : r.leaf.val = e.offset.val ∧ e.offset.val < 2^31
  room : r.leaf.val+12 ≤ l.length
  addend : r.addend.val = num l r.leaf.val 4
  size : r.size.val = num l (r.leaf.val+4) 4
  codepage : r.codepage.val = num l (r.leaf.val+8) 4

/-- The languages of a name, each with its row. -/
def LanguagesAt (l : List Std.U8) (typ : Name) (n : tree.Entry) (xs : List (tree.Entry × tree.Row)) : Prop :=
  ∃ d, Leads n d ∧ DirAt l d (xs.map (·.1)) ∧ ∀ x ∈ xs, RowOf l typ n.name x.1 x.2

def NamesAt (l : List Std.U8) (t : tree.Entry) (ns : List (tree.Entry × List (tree.Entry × tree.Row))) : Prop :=
  ∃ d, Leads t d ∧ DirAt l d (ns.map (·.1)) ∧ ∀ n ∈ ns, LanguagesAt l t.name n.1 n.2

private theorem clone_name (n : Name) : bald_pe_resource_values.names.Name.Insts.CoreCloneClone.clone n = ok n := by
  unfold bald_pe_resource_values.names.Name.Insts.CoreCloneClone.clone
  cases n with
  | Id id => simp [lift,core.clone.impls.CloneU32.clone]
  | String cs =>
    obtain ⟨v,run,are⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU16.clone) (s := cs.slice) (fun _ _ => rfl))
    have : v = cs.slice := are.symm
    subst this
    simp only [alloc.vec.CloneVec.clone,run,bind_ok,bind_tc_ok]

theorem child_run {seen seen' : std.collections.hash.set.HashSet Std.Usize} {e : tree.Entry} {d : Std.Usize} (h : tree.child seen e.offset = ok (.Ok d,seen')) : Leads e d.val := by
  obtain ⟨bit,low⟩ := top_bit e.offset
  unfold tree.child at h
  simp only [lift,bind_ok,bind_tc_ok] at h
  by_cases zero : (e.offset &&& 2147483648#u32) = 0#u32
  · rw [ite_eq_left zero] at h; simp at h
  · rw [ite_eq_right zero] at h
    replace h := got h; obtain ⟨⟨b,s⟩,_,h⟩ := h
    have ge : ¬ e.offset.val < 2^31 := fun l => zero (bit.mpr l)
    have top : e.offset.val < 2^32 := by scalar_tac
    cases b with
    | false => simp [uncurry] at h
    | true =>
      simp [uncurry] at h
      rw [← h.1,low]
      unfold Leads
      simp only [Nat.reducePow] at *
      omega

theorem row_run {s : Slice Std.U8} {typ name1 : Name} {e : tree.Entry} {r : tree.Row} (h : tree.row s typ name1 e = ok (.Ok r)) : RowOf s.val typ name1 e r := by
  have top : (2:Nat)^32-1 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨bit,_⟩ := top_bit e.offset
  unfold tree.row at h
  simp only [lift,bind_ok,bind_tc_ok] at h
  by_cases zero : (e.offset &&& 2147483648#u32) = 0#u32
  swap
  · rw [ite_eq_left (by simpa using zero)] at h; simp at h
  rw [zero] at h
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at h
  have small := bit.mp zero
  have lv : (UScalar.cast .Usize e.offset : Std.Usize).val = e.offset.val := by simp
  generalize (UScalar.cast .Usize e.offset : Std.Usize) = leaf at h lv
  cases en : e.name with
  | String cs => rw [en] at h; simp at h
  | Id language =>
    rw [en] at h
    simp only [Nat.reducePow] at small top
    obtain ⟨p4,a4,wa4,v4⟩ := Straight.plusSize leaf 4#usize (by simp; omega)
    obtain ⟨p8,a8,wa8,v8⟩ := Straight.plusSize leaf 8#usize (by simp; omega)
    simp only [UScalar.ofNatCore_val_eq] at v4 v8
    simp only [clone_name,a4,wa4,a8,wa8,bind_ok] at h
    replace h := got h; obtain ⟨o1,ho1,h⟩ := h
    replace h := got h; obtain ⟨r1,h1,h⟩ := h
    cases r1 with
    | Err x => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h; have := passed h; simp at this
    | Ok v1 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have := must h1 rfl
    subst this
    replace h := got h; obtain ⟨o2,ho2,h⟩ := h
    replace h := got h; obtain ⟨r2,h2,h⟩ := h
    cases r2 with
    | Err x => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h; have := passed h; simp at this
    | Ok v2 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have := must h2 rfl
    subst this
    replace h := got h; obtain ⟨o3,ho3,h⟩ := h
    replace h := got h; obtain ⟨r3,h3,h⟩ := h
    cases r3 with
    | Err x => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h; have := passed h; simp at this
    | Ok v3 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have := must h3 rfl
    subst this
    simp at h
    subst h
    obtain ⟨f1,v1v⟩ := read32 ho1
    obtain ⟨f2,v2v⟩ := read32 ho2
    obtain ⟨f3,v3v⟩ := read32 ho3
    exact ⟨rfl,rfl,en,⟨lv,small⟩,by dsimp only; omega,v1v,by rw [← v4]; exact v2v,by rw [← v8]; exact v3v⟩

private theorem started {α} {v : alloc.vec.Vec α} {it : core.slice.iter.Iter α} (h : alloc.vec.IntoIteratorSharedVec.into_iter v = ok it) : it = ⟨alloc.vec.Vec.deref v,0⟩ := by
  simpa [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter] using h.symm

private theorem languages_loop {s : Slice Std.U8} {typ name1 : Name} (es : Slice tree.Entry) (n : Nat) : ∀ (i : Nat) (rows rows' : alloc.vec.Vec tree.Row),
    es.val.length-i = n → i ≤ es.val.length → tree.languages_loop ⟨es,i⟩ s rows typ name1 = ok (.Ok (),rows') →
      ∃ xs : List (tree.Entry × tree.Row), xs.map (·.1) = es.val.drop i ∧ rows'.val = rows.val ++ xs.map (·.2) ∧ ∀ x ∈ xs, RowOf s.val typ name1 x.1 x.2 := by
  induction n with
  | zero =>
    intro i rows rows' left le h
    unfold tree.languages_loop at h
    obtain ⟨f,run,h⟩ := step h
    simp [tree.languages_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < es.val.length by omega] at run
    subst run
    simp at h
    exact ⟨[],by rw [List.drop_eq_nil_of_le (by omega)]; rfl,by simp [h],by simp⟩
  | succ n ih =>
    intro i rows rows' left le h
    have lt : i < es.val.length := by omega
    unfold tree.languages_loop at h
    obtain ⟨f,run,h⟩ := step h
    have next : core.slice.iter.IteratorSliceIter.next ⟨es,i⟩ = ok (some es.val[i],⟨es,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    simp only [tree.languages_loop.body,next,bind_ok,uncurry,bind_tc_ok] at run
    replace run := got run; obtain ⟨r,hr,run⟩ := run
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      replace run := got run; obtain ⟨r2,h2,run⟩ := run
      simp at run
      subst run
      have := passed h2
      subst this
      simp at h
    | Ok r =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      replace run := got run; obtain ⟨rows1,push,run⟩ := run
      simp at run
      subst run
      obtain ⟨xs,a,b,c⟩ := ih (i+1) rows1 rows' (by omega) (by omega) h
      refine ⟨(es.val[i],r) :: xs,by rw [List.map_cons,a,List.drop_eq_getElem_cons lt],by rw [b,pushed push]; simp,fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact row_run hr
      · exact c x m

private theorem languages_run {s : Slice Std.U8} {seen seen' : std.collections.hash.set.HashSet Std.Usize} {rows rows' : alloc.vec.Vec tree.Row} {typ : Name} {e : tree.Entry}
    (h : tree.languages s seen rows typ e = ok (.Ok (),seen',rows')) : ∃ xs, rows'.val = rows.val ++ xs.map (·.2) ∧ LanguagesAt s.val typ e xs := by
  unfold tree.languages at h
  replace h := got h; obtain ⟨⟨r,seen1⟩,hc,h⟩ := h
  simp only [uncurry,uncurry_apply_pair] at h
  cases r with
  | Err x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    replace h := got h; obtain ⟨r2,h2,h⟩ := h
    have := passed h2; subst this; simp at h
  | Ok d =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    replace h := got h; obtain ⟨r2,h2,h⟩ := h
    cases r2 with
    | Err x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      replace h := got h; obtain ⟨r2,h2,h⟩ := h
      have := passed h2; subst this; simp at h
    | Ok es =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      replace h := got h; obtain ⟨it,hit,h⟩ := h
      have := started hit
      subst this
      replace h := got h; obtain ⟨⟨r3,rows1⟩,h3,h⟩ := h
      simp at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have leads := child_run hc
      obtain ⟨xs,a,b,c⟩ := languages_loop _ _ 0 rows rows1 rfl (Nat.zero_le _) h3
      refine ⟨xs,b,d.val,leads,?_,c⟩
      rw [a]
      simpa [alloc.vec.Vec.deref] using directory_run leads.1 h2

private theorem names_loop {s : Slice Std.U8} {typ : Name} (es : Slice tree.Entry) (n : Nat) : ∀ (i : Nat) (seen seen' : std.collections.hash.set.HashSet Std.Usize) (rows rows' : alloc.vec.Vec tree.Row),
    es.val.length-i = n → i ≤ es.val.length → tree.names_loop ⟨es,i⟩ s seen rows typ = ok (.Ok (),seen',rows') →
      ∃ xs : List (tree.Entry × List (tree.Entry × tree.Row)), xs.map (·.1) = es.val.drop i ∧ rows'.val = rows.val ++ xs.flatMap (fun x => x.2.map (·.2)) ∧ ∀ x ∈ xs, LanguagesAt s.val typ x.1 x.2 := by
  induction n with
  | zero =>
    intro i seen seen' rows rows' left le h
    unfold tree.names_loop at h
    obtain ⟨f,run,h⟩ := step h
    simp [tree.names_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < es.val.length by omega] at run
    subst run
    simp at h
    exact ⟨[],by rw [List.drop_eq_nil_of_le (by omega)]; rfl,by simp [h],by simp⟩
  | succ n ih =>
    intro i seen seen' rows rows' left le h
    have lt : i < es.val.length := by omega
    unfold tree.names_loop at h
    obtain ⟨f,run,h⟩ := step h
    have next : core.slice.iter.IteratorSliceIter.next ⟨es,i⟩ = ok (some es.val[i],⟨es,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    simp only [tree.names_loop.body,next,bind_ok,uncurry,bind_tc_ok] at run
    replace run := got run; obtain ⟨⟨r,seen1,rows1⟩,hr,run⟩ := run
    simp only [uncurry_apply_pair] at run
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      replace run := got run; obtain ⟨r2,h2,run⟩ := run
      simp at run
      subst run
      have := passed h2
      subst this
      simp at h
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      simp at run
      subst run
      obtain ⟨xs,a,b,c⟩ := ih (i+1) seen1 seen' rows1 rows' (by omega) (by omega) h
      obtain ⟨ys,b1,c1⟩ := languages_run hr
      refine ⟨(es.val[i],ys) :: xs,by rw [List.map_cons,a,List.drop_eq_getElem_cons lt],by rw [b,b1]; simp,fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact c1
      · exact c x m

private theorem names_run {s : Slice Std.U8} {seen seen' : std.collections.hash.set.HashSet Std.Usize} {rows rows' : alloc.vec.Vec tree.Row} {e : tree.Entry}
    (h : tree.names s seen rows e = ok (.Ok (),seen',rows')) : ∃ xs, rows'.val = rows.val ++ xs.flatMap (fun x => x.2.map (·.2)) ∧ NamesAt s.val e xs := by
  unfold tree.names at h
  replace h := got h; obtain ⟨⟨r,seen1⟩,hc,h⟩ := h
  simp only [uncurry,uncurry_apply_pair] at h
  cases r with
  | Err x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    replace h := got h; obtain ⟨r2,h2,h⟩ := h
    have := passed h2; subst this; simp at h
  | Ok d =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    replace h := got h; obtain ⟨r2,h2,h⟩ := h
    cases r2 with
    | Err x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      replace h := got h; obtain ⟨r2,h2,h⟩ := h
      have := passed h2; subst this; simp at h
    | Ok es =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      replace h := got h; obtain ⟨it,hit,h⟩ := h
      have := started hit
      subst this
      have leads := child_run hc
      obtain ⟨xs,a,b,c⟩ := names_loop _ _ 0 _ _ rows rows' rfl (Nat.zero_le _) h
      refine ⟨xs,b,d.val,leads,?_,c⟩
      rw [a]
      simpa [alloc.vec.Vec.deref] using directory_run leads.1 h2

private theorem rows_loop {s : Slice Std.U8} (es : Slice tree.Entry) (n : Nat) : ∀ (i : Nat) (seen : std.collections.hash.set.HashSet Std.Usize) (rows rows' : alloc.vec.Vec tree.Row),
    es.val.length-i = n → i ≤ es.val.length → tree.rows_loop ⟨es,i⟩ s rows seen = ok (.Ok rows') →
      ∃ xs : List (tree.Entry × List (tree.Entry × List (tree.Entry × tree.Row))), xs.map (·.1) = es.val.drop i ∧
        rows'.val = rows.val ++ xs.flatMap (fun x => x.2.flatMap fun x => x.2.map (·.2)) ∧ ∀ x ∈ xs, NamesAt s.val x.1 x.2 := by
  induction n with
  | zero =>
    intro i seen rows rows' left le h
    unfold tree.rows_loop at h
    obtain ⟨f,run,h⟩ := step h
    simp [tree.rows_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < es.val.length by omega] at run
    subst run
    simp at h
    exact ⟨[],by rw [List.drop_eq_nil_of_le (by omega)]; rfl,by simp [h],by simp⟩
  | succ n ih =>
    intro i seen rows rows' left le h
    have lt : i < es.val.length := by omega
    unfold tree.rows_loop at h
    obtain ⟨f,run,h⟩ := step h
    have next : core.slice.iter.IteratorSliceIter.next ⟨es,i⟩ = ok (some es.val[i],⟨es,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    simp only [tree.rows_loop.body,next,bind_ok,uncurry,bind_tc_ok] at run
    replace run := got run; obtain ⟨⟨r,seen1,rows1⟩,hr,run⟩ := run
    simp only [uncurry_apply_pair] at run
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      replace run := got run; obtain ⟨r2,h2,run⟩ := run
      simp at run
      subst run
      have := passed h2
      subst this
      simp at h
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
      simp at run
      subst run
      obtain ⟨xs,a,b,c⟩ := ih (i+1) seen1 rows1 rows' (by omega) (by omega) h
      obtain ⟨ys,b1,c1⟩ := names_run hr
      refine ⟨(es.val[i],ys) :: xs,by rw [List.map_cons,a,List.drop_eq_getElem_cons lt],by rw [b,b1]; simp,fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact c1
      · exact c x m

/-- **The rows are the languages of the tree, in its order.** -/
theorem rows_run {s : Slice Std.U8} {rows : alloc.vec.Vec tree.Row} (h : tree.rows s = ok (.Ok rows)) :
    ∃ types : List (tree.Entry × List (tree.Entry × List (tree.Entry × tree.Row))), DirAt s.val 0 (types.map (·.1)) ∧ (∀ t ∈ types, NamesAt s.val t.1 t.2) ∧
      rows.val = types.flatMap fun t => t.2.flatMap fun n => n.2.map (·.2) := by
  unfold tree.rows at h
  replace h := got h; obtain ⟨seen,_,h⟩ := h
  replace h := got h; obtain ⟨⟨b,seen1⟩,_,h⟩ := h
  simp only [uncurry,uncurry_apply_pair] at h
  replace h := got h; obtain ⟨r,hr,h⟩ := h
  cases r with
  | Err x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    have := passed h; simp at this
  | Ok es =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    replace h := got h; obtain ⟨it,hit,h⟩ := h
    have := started hit
    subst this
    obtain ⟨xs,a,b,c⟩ := rows_loop _ _ 0 _ _ rows rfl (Nat.zero_le _) h
    refine ⟨xs,?_,c,by simpa using b⟩
    rw [a]
    simpa [alloc.vec.Vec.deref] using directory_run (by simp) hr

#print axioms rows_run
end ResourceRows
