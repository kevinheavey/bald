import MergeExact
import MergeDedupEnds

/-! That the merge of one section's fragments by their bytes returns, for the
result words that it writes. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core
variable {σ : Type} [Foreign σ]

/-- A table that takes n more fragments of a section, a new one at the next aligned offset. -/
def Finds {T : Type} (inst : ExactTable T) (data : Slice Std.U8) (able : T → Nat → Prop) : Prop :=
  (∀ t n, able t (n+1) → able t n) ∧ ∀ t n h start (frag : Slice Std.U8) (align top fresh : Std.U64), able t (n+1) →
    StartsAt data start.val frag → bald_arithmetic.align_up_pow2 top align = ok fresh →
    Ends (inst.place t h start frag align top) fun r => able r.2 n ∧ (r.1.2 = true → r.1.1 = fresh)

theorem word_set (out : Std.U32) (owned : Bool) : ∃ v : Std.U64, ExactResult.set (v,fun _ => v) out owned = ok () := by
  have small32 : 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 := ⟨by decide,by decide⟩
  unfold ExactResult.set
  simp only [lift,bind_ok,Straight.shl (core.convert.num.FromU64Bool.from owned) 32#i32 small32,
    Straight.shlU64 (core.convert.num.FromU64Bool.from owned) 32#i32 small32]
  exact ⟨_,by unfold core.sync.atomic.AtomicU64Align8U64.store; exact ite_eq_left rfl⟩

theorem exact_runs {T S : Type} (inst : ExactTable T) (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_)
    (own : Slice FragScan) (long : Slice LongFrag) (data : Slice Std.U8) {able : T → Nat → Prop} (finds : Finds inst data able) (align : Std.U64)
    (size : FragScan → Nat) (cuts : Cuts data long size own.val) (pow : ∃ k, align.val = 2^k)
    (later B : Nat) (big : B ≤ 2^63) :
    ∀ (n k : Nat) (t : T) (top : Std.U64) (sink : S) (last : Option (Std.U8 × Std.U32)), k + n = own.val.length → able t (n + later) →
      top.val + left_over size align.val own.val k < B → open_ sink (n + later) →
      ∃ ws : List ExactResult, ws.length = n ∧ Settled ws ∧ ∀ output : Slice ExactResult, output.val.length = own.val.length → output.val.drop k = ws →
        Ends (dedup_exact_loop inst sinks ⟨⟨own,k⟩,⟨output,k⟩⟩ data t top sink long align last) fun r =>
          able r.1 later ∧ r.2.1.val < B ∧ open_ r.2.2 later
  | 0, k, t, top, sink, last, all, tab, budget, more => by
    rw [Nat.zero_add] at tab more
    refine ⟨[],rfl,fun _ h => (List.not_mem_nil h).elim,fun output same _ => ?_⟩
    unfold dedup_exact_loop
    refine Ends.last (y := (t,top,sink)) ?_ ⟨tab,by dsimp only; omega,more⟩
    dsimp only [uncurry]
    unfold dedup_exact_loop.body
    have stop := pair_end own output k (by omega)
    simp only [stop,bind_ok,uncurry]
  | n+1, k, t, top, sink, last, all, tab, budget, more => by
    rw [Nat.add_right_comm] at tab more
    have lt : k < own.val.length := by omega
    have at_ : own.val[k]? = some own.val[k] := List.getElem?_eq_getElem lt
    generalize own.val[k] = scan at at_
    obtain ⟨l,len,long_,fits,inside⟩ := cuts scan (List.mem_of_getElem? at_)
    have left := left_step (size := size) (align := align.val) at_
    have some_ : 0 < align.val := by obtain ⟨n,eq⟩ := pow; rw [eq]; positivity
    obtain ⟨s,frag,one_,two_⟩ := cut_ends inside
    obtain ⟨covers,length⟩ := cut_out data s frag scan l long len one_ two_
    have starts : StartsAt data scan.in_off.val frag := by
      unfold StartsAt
      obtain ⟨m,len',_,eq⟩ := covers
      have : l = m := by simpa [len] using len'
      rw [length,this]
      exact eq
    obtain ⟨b,byte⟩ := read_slice (v := frag) (i := 0#usize) (by rw [length]; exact long_)
    obtain ⟨fresh,up⟩ := align_returns top align pow
    obtain ⟨above,near,_⟩ := align_up_exact top align pow (by omega) fresh up
    obtain ⟨⟨⟨at_place,owned⟩,table1⟩,placed,tab1,new_⟩ := finds.2 t (n + later) scan.h scan.in_off frag align top fresh tab starts up
    have l64 : (UScalar.cast .U64 l).val = l.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    obtain ⟨sum,add_,wraps_,added⟩ := Straight.plus64 fresh (UScalar.cast .U64 l) (by rw [l64]; scalar_tac)
    rw [l64] at added
    have pushed : ∃ top1 sink1, open_ sink1 (n + later) ∧ top1.val + left_over size align.val own.val (k+1) < B ∧
        (if owned = true then do
            let i4 ← lift (UScalar.cast .U64 l)
            let local2 ← at_place + i4
            let sink2 ← sinks.push sink scan.in_off l (UScalar.cast .U32 at_place)
            ok (local2,sink2)
          else ok (top,sink)) = ok (top1,sink1) ∧
        (if owned = true then do
            let i4 ← lift (UScalar.cast .U64 l)
            let local2 ← lift (Std.U64.wrapping_add at_place i4)
            let sink2 ← sinks.push sink scan.in_off l (UScalar.cast .U32 at_place)
            ok (local2,sink2)
          else ok (top,sink)) = ok (top1,sink1) := by
      cases owned
      · exact ⟨top,sink,takes.1 _ _ more,by omega,rfl,rfl⟩
      · obtain ⟨sink1,sent,more1⟩ := takes.2 sink (n + later) scan.in_off l (UScalar.cast .U32 at_place) more
        obtain rfl := new_ rfl
        refine ⟨sum,sink1,more1,by omega,?_,?_⟩ <;> simp only [ite_true,lift,bind_ok,add_,wraps_,sent]
    obtain ⟨top1,sink1,more1,budget1,pushed,pushed'⟩ := pushed
    simp only [lift,bind_ok] at pushed pushed'
    obtain ⟨v,set_⟩ := word_set (UScalar.cast .U32 at_place) owned
    -- One round, for the word that it writes.
    have round : ∃ (t' : T) (top' : Std.U64) (sink' : S) (last' : Option (Std.U8 × Std.U32)) (v : Std.U64), able t' (n + later) ∧ open_ sink' (n + later) ∧
        top'.val + left_over size align.val own.val (k+1) < B ∧ ∀ output : Slice ExactResult, output.val[k]? = some (v,fun _ => v) →
          dedup_exact_loop.body inst sinks data long align ⟨⟨own,k⟩,⟨output,k⟩⟩ t top sink last =
            ok (cont (⟨⟨own,k+1⟩,⟨output,k+1⟩⟩,t',top',sink',last')) := by
      unfold dedup_exact_loop.body
      by_cases single : l = 1#u32
      · subst single
        cases last with
        | none =>
          refine ⟨table1,top1,sink1,some (b,UScalar.cast .U32 at_place),v,tab1,more1,budget1,fun output at' => ?_⟩
          have here := pair_at own output k at_ at'
          simp only [here,len,one_,two_,lift,bind_ok,uncurry,ite_true,placed,byte,pushed,pushed',set_]
        | some p =>
          obtain ⟨old,out'⟩ := p
          by_cases same : b = old
          · obtain ⟨v,set_⟩ := word_set out' false
            refine ⟨t,top,sink,some (old,out'),v,finds.1 _ _ tab,takes.1 _ _ more,by omega,fun output at' => ?_⟩
            have here := pair_at own output k at_ at'
            simp only [here,len,one_,two_,lift,bind_ok,uncurry,ite_true,byte,same,set_]
          · refine ⟨table1,top1,sink1,some (b,UScalar.cast .U32 at_place),v,tab1,more1,budget1,fun output at' => ?_⟩
            have here := pair_at own output k at_ at'
            simp only [here,len,one_,two_,lift,bind_ok,uncurry,ite_true,placed,byte,ite_eq_right same,pushed,pushed',set_]
      · refine ⟨table1,top1,sink1,last,v,tab1,more1,budget1,fun output at' => ?_⟩
        have here := pair_at own output k at_ at'
        simp only [here,len,one_,two_,lift,bind_ok,uncurry,ite_eq_right single,placed,pushed,pushed',set_]
    obtain ⟨t',top',sink',last',v,tab',more',budget',round⟩ := round
    obtain ⟨ws,size_,fixed,rest⟩ := exact_runs inst sinks takes own long data finds align size cuts pow later B big n (k+1) t' top' sink' last' (by omega) tab' budget' more'
    refine ⟨(v,fun _ => v) :: ws,by rw [List.length_cons,size_],fixed.cons v,fun output same is => ?_⟩
    have lt' : k < output.val.length := by omega
    rw [List.drop_eq_getElem_cons lt'] at is
    obtain ⟨head,tail⟩ := List.cons.inj is
    have at' : output.val[k]? = some (v,fun _ => v) := by rw [List.getElem?_eq_getElem lt',head]
    have ran := rest output same tail
    unfold dedup_exact_loop at ran ⊢
    refine Ends.next (y := (⟨⟨own,k+1⟩,⟨output,k+1⟩⟩,t',top',sink',last')) ?_ ran
    dsimp only [uncurry]
    exact round output at'

/-- The merge of a section's fragments in one shard returns, for the result words that it writes. The table and the sink
can then take `later` fragments of other sections. -/
theorem dedup_exact_ends {T S : Type} (inst : ExactTable T) (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_) (check : Bool)
    (own : Slice FragScan) (long : Slice LongFrag) (data : Slice Std.U8) {able : T → Nat → Prop} (finds : Finds inst data able) (t : T)
    (align start : Std.U64) (sink : S) (size : FragScan → Nat) (cuts : Cuts data long size own.val) (pow : ∃ k, align.val = 2^k)
    (one : check = false → align.val = 1) (some_ : check = true → 1 < align.val) (later : Nat) (tab : able t (own.val.length + later))
    (budget : start.val + left_over size align.val own.val 0 < 2^63) (more : open_ sink (own.val.length + later)) :
    ∃ output : Slice ExactResult, output.val.length = own.val.length ∧ Settled output.val ∧
      Ends (dedup_exact check inst sinks (own,long) data t output align start sink) fun r =>
        able r.1 later ∧ r.2.1.val ≤ start.val + left_over size align.val own.val 0 ∧ open_ r.2.2 later := by
  obtain ⟨ws,size_,fixed,runs⟩ := exact_runs inst sinks takes own long data finds align size cuts pow later
    (start.val + left_over size align.val own.val 0 + 1) (by omega) own.val.length 0 t start sink none (Nat.zero_add _) tab (by omega) more
  obtain ⟨output,is⟩ : ∃ output : Slice ExactResult, output.val = ws := ⟨Slice.from ws (by rw [size_]; exact own.property),by simp⟩
  have same : output.val.length = own.val.length := by rw [is]; exact size_
  refine ⟨output,same,by rw [is]; exact fixed,?_⟩
  have first : core.slice.Slice.iter own = ok ⟨own,0⟩ := rfl
  unfold dedup_exact
  dsimp only [uncurry]
  simp only [align_fixed one some_,lengths_same own output same,first,pair_starts,bind_ok]
  exact (runs output same is).imp fun r ⟨tab,top,more⟩ => ⟨tab,by omega,more⟩

#print axioms dedup_exact_ends
end bald_layout_bin_merge_dedup
