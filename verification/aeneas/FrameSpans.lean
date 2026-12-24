import EhFrameRuns
import Straight
import LoopRounds

/-! Which addresses the FDEs of a header plan cover. If the plan is certain, no two FDEs start at the same address, so the
search table needs one row for each of them. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_eh_frame_runs
namespace FrameSpans

/-- Where the code of an FDE starts, from a symbol, and its length. -/
abbrev Row := Int × Nat

/-- What a run knows about the FDEs that it counted. -/
structure Counted (rows : List Row) (s : spans.Starts) : Prop where
  count : s.count.val = rows.length
  increasing : rows.Pairwise fun a b => a.1 < b.1 ∧ (s.ranges = true → a.1+(a.2:Int) ≤ b.1)
  inside : ∀ r ∈ rows, s.first.val ≤ r.1 ∧ r.1 ≤ s.last.val ∧ 0 < r.2 ∧ (s.ranges = true → r.1+(r.2:Int) ≤ s.end.val)
  after : rows ≠ [] → s.ranges = true → s.last.val < s.end.val

theorem starts (first : Std.I64) (ranges : Bool) : ∃ s, spans.Starts.new first ranges = ok s ∧ Counted [] s ∧ s.first = first ∧ s.ranges = ranges :=
  ⟨_,rfl,⟨rfl,.nil,fun _ h => (List.not_mem_nil h).elim,fun h => (h rfl).elim⟩,rfl,rfl⟩

/-- A wrapping sum after the first summand is the true sum. -/
theorem sum_after (a : Std.I64) (n : Std.U64) (h : a.val < (core.num.I64.wrapping_add a (UScalar.hcast .I64 n)).val) :
    (core.num.I64.wrapping_add a (UScalar.hcast .I64 n)).val = a.val+n.val ∧ 0 < n.val := by
  have low := a.hmin; have high := a.hmax; have small := n.hBounds
  have eq : (core.num.I64.wrapping_add a (UScalar.hcast .I64 n)).val = Int.bmod (a.val + Int.bmod n.val (2^64)) (2^64) := by
    rw [core.num.I64.wrapping_add_val_eq,UScalar.hcast_val_eq]; rfl
  rw [Int.add_bmod_bmod] at eq
  rw [eq] at h ⊢
  simp only [Int.bmod_def] at h ⊢
  scalar_tac

/-- A wrapping operation, in a translation without overflow checks. -/
private theorem lifted {α : Type} {x y : α} (h : x = y) : lift x = ok y := by rw [h]; rfl

/-- **Counting an FDE keeps the run exact.** Its code follows that of the FDEs before it. -/
theorem counts {rows : List Row} {s s1 s2 : spans.Starts} (known : Counted rows s) (start : Std.I64) (extent : Option Std.U64)
    (room : rows.length+1 ≤ Std.Usize.max) (fresh : rows = [] → start = s.first) (follow : spans.Starts.follow s start = ok (true,s1))
    (apart : spans.Starts.extent s1 extent = ok (true,s2)) :
    ∃ size, extent = some size ∧ Counted (rows ++ [(start.val,size.val)]) s2 ∧ s2.first = s.first ∧ s2.ranges = s.ranges := by
  have empty : s.count = 0#usize ↔ rows = [] := by
    rw [← List.length_eq_zero_iff,← known.count]; scalar_tac
  obtain ⟨n,run,one,later⟩ : ∃ n : Std.Usize, s1 = {s with last := start, count := n} ∧ n.val = rows.length+1 ∧
      (rows ≠ [] → s.last.val < start.val) := by
    simp only [spans.Starts.follow] at follow
    by_cases none_ : s.count = 0#usize
    · obtain ⟨n,add,wrap,one⟩ := Straight.plusSize s.count 1#usize (by rw [none_]; scalar_tac)
      have both := And.intro add (lifted wrap)
      simp only [none_,ite_true,bind_ok] at follow both
      simp only [both,bind_ok,ok.injEq,Prod.mk.injEq] at follow
      exact ⟨n,follow.2.symm,by rw [one,known.count]; rfl,fun h => (h (empty.mp none_)).elim⟩
    · simp only [none_,ite_false,bind_ok] at follow
      obtain ⟨n,add,wrap,one⟩ := Straight.plusSize s.count 1#usize (by rw [known.count]; simpa using room)
      have both := And.intro add (lifted wrap)
      simp only [both,bind_ok,ok.injEq,Prod.mk.injEq,decide_eq_true_eq] at follow
      exact ⟨n,follow.2.symm,by rw [one,known.count]; rfl,fun _ => by scalar_tac⟩
  subst run
  cases extent with
  | none => simp [spans.Starts.extent] at apart
  | some size =>
    refine ⟨size,rfl,?_⟩
    have order : ∀ r ∈ rows, s.first.val ≤ r.1 ∧ r.1 < start.val := fun r m => by
      have := known.inside r m; have := later (List.ne_nil_of_mem m); omega
    have least : s.first.val ≤ start.val := by
      cases e : rows with
      | nil => rw [fresh e]
      | cons r rs => have := order r (e ▸ List.mem_cons_self); omega
    obtain ranges | ranges : s.ranges = false ∨ s.ranges = true := by cases s.ranges <;> simp
    · simp only [spans.Starts.extent,ranges,Bool.false_eq_true,ite_false,ok.injEq,Prod.mk.injEq] at apart
      obtain ⟨some_,rfl⟩ := apart
      have some_ : 0 < size.val := by simp at some_; scalar_tac
      refine ⟨⟨by simpa using one,?_,?_,fun _ h => ?_⟩,rfl,ranges.symm⟩
      · refine List.pairwise_append.mpr ⟨known.increasing.imp fun h => ⟨h.1,fun r => Bool.noConfusion r⟩,List.pairwise_singleton _ _,?_⟩
        · intro a ma b mb
          obtain rfl := List.mem_singleton.mp mb
          exact ⟨(order a ma).2,fun r => Bool.noConfusion r⟩
      · intro r m
        rcases List.mem_append.mp m with m | m
        · exact ⟨(order r m).1,Int.le_of_lt (order r m).2,(known.inside r m).2.2.1,fun h => Bool.noConfusion h⟩
        · obtain rfl := List.mem_singleton.mp m
          exact ⟨least,Int.le_refl _,some_,fun h => Bool.noConfusion h⟩
      · exact Bool.noConfusion h
    · have here : (rows ≠ [] → s.end.val ≤ start.val) ∧ start.val < (core.num.I64.wrapping_add start (UScalar.hcast .I64 size)).val ∧
          s2 = {s with last := start, count := n, «end» := core.num.I64.wrapping_add start (UScalar.hcast .I64 size)} := by
        simp only [spans.Starts.extent,ranges,ite_true,lift] at apart
        by_cases alone : n ≤ 1#usize
        · have : rows = [] := List.length_eq_zero_iff.mp (by scalar_tac)
          simp only [alone,ite_true,bind_ok,ok.injEq,Prod.mk.injEq,decide_eq_true_eq] at apart
          exact ⟨fun h => (h this).elim,by scalar_tac,by rw [← apart.2,ranges]⟩
        · simp only [alone,ite_false,bind_ok] at apart
          split at apart <;> rename_i c
          · simp only [ok.injEq,Prod.mk.injEq,decide_eq_true_eq] at apart c
            exact ⟨fun _ => by scalar_tac,by scalar_tac,by rw [← apart.2,ranges]⟩
          · simp at apart
      obtain ⟨before,ahead,rfl⟩ := here
      obtain ⟨sum,some_⟩ := sum_after start size ahead
      have past : ∀ r ∈ rows, r.1+(r.2:Int) ≤ start.val := fun r m => by
        have := (known.inside r m).2.2.2 ranges; have := before (List.ne_nil_of_mem m); omega
      refine ⟨⟨by simpa using one,?_,?_,fun _ _ => ahead⟩,rfl,rfl⟩
      · refine List.pairwise_append.mpr ⟨known.increasing,List.pairwise_singleton _ _,?_⟩
        intro a ma b mb
        obtain rfl := List.mem_singleton.mp mb
        exact ⟨(order a ma).2,fun _ => past a ma⟩
      · intro r m
        rcases List.mem_append.mp m with m | m
        · refine ⟨(order r m).1,Int.le_of_lt (order r m).2,(known.inside r m).2.2.1,fun _ => ?_⟩
          have := past r m
          simp only; omega
        · obtain rfl := List.mem_singleton.mp m
          exact ⟨least,Int.le_refl _,some_,fun _ => by simp only; omega⟩

/-- A place lies inside its input section, or there is none. -/
theorem place_exact (base value size : Std.U64) (addend : Std.I64) :
    ∃ o, spans.place base value size addend = ok o ∧
    ∀ at_, o = some at_ → at_.val = (base.val : Int)+value.val+addend.val ∧ base.val ≤ at_.val ∧ at_.val < base.val+size.val := by
  have signed : ∀ z, U64.checked_add_signed value addend = some z → (z.val : Int) = value.val+addend.val := by
    intro z e
    have := UScalar.checked_add_signed_spec value addend
    rw [show UScalar.checked_add_signed value addend = some z from e] at this
    exact this.2.2
  unfold spans.place
  cases e : U64.checked_add_signed value addend with
  | none =>
    refine ⟨none,?_,fun _ h => by cases h⟩
    simp [lift,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some offset =>
    have signed := signed offset e
    simp only [lift,bind_ok,core.option.Try.branch]
    by_cases out : offset ≥ size
    · simp only [out,ite_true]; exact ⟨none,rfl,fun _ h => by cases h⟩
    · simp only [out,ite_false]
      refine ⟨_,rfl,fun at_ h => ?_⟩
      have sum := Std.U64.checked_add_bv_spec base offset
      rw [h] at sum
      have := sum.2.1
      scalar_tac

/-- **All FDEs of a certain run lie in its span**, which lies in the input section, together with their code if ranges count. -/
theorem covers {rows : List Row} {s : spans.Starts} (known : Counted rows s) (some_ : rows ≠ []) (base value size : Std.U64)
    (low high : Std.U64) (from_ : spans.place base value size s.first = ok (some low)) (h : Std.I64) (is : spans.Starts.high s = ok h)
    (upto : spans.place base value size h = ok (some high)) :
    low.val ≤ high.val ∧ base.val ≤ low.val ∧ high.val < base.val+size.val ∧
    ∀ r ∈ rows, ∃ pc : Nat, (pc : Int) = base.val+value.val+r.1 ∧ low.val ≤ pc ∧ pc ≤ high.val ∧ (s.ranges = true → pc+r.2 ≤ high.val+1) := by
  obtain ⟨_,run,at_⟩ := place_exact base value size s.first
  rw [from_] at run; simp only [ok.injEq] at run; subst run
  obtain ⟨atLow,_,_⟩ := at_ low rfl
  obtain ⟨_,run,at_⟩ := place_exact base value size h
  rw [upto] at run; simp only [ok.injEq] at run; subst run
  obtain ⟨atHigh,_,_⟩ := at_ high rfl
  -- The last address that counts.
  have top : s.last.val ≤ h.val ∧ (s.ranges = true → s.end.val = h.val+1) := by
    obtain ranges | ranges : s.ranges = false ∨ s.ranges = true := by cases s.ranges <;> simp
    · simp only [spans.Starts.high,ranges,Bool.false_eq_true,ite_false,ok.injEq] at is
      rw [is]; exact ⟨Int.le_refl _,fun h => by simp [ranges] at h⟩
    · simp only [spans.Starts.high,ranges,ite_true,ok.injEq] at is
      have ahead := known.after some_ ranges
      have eq : (core.num.I64.wrapping_sub s.end 1#i64).val = Int.bmod (s.end.val - 1) (2^64) := by
        rw [core.num.I64.wrapping_sub_val_eq]; rfl
      rw [is] at eq
      have a := s.last.hmin; have b := s.end.hmax
      rw [Int.bmod_def] at eq
      exact ⟨by scalar_tac,fun _ => by scalar_tac⟩
  have each : ∀ r ∈ rows, ∃ pc : Nat, (pc : Int) = base.val+value.val+r.1 ∧ low.val ≤ pc ∧ pc ≤ high.val ∧
      (s.ranges = true → pc+r.2 ≤ high.val+1) := by
    intro r m
    obtain ⟨a,b,_,d⟩ := known.inside r m
    refine ⟨((base.val:Int)+value.val+r.1).toNat,by omega,by omega,by omega,fun ranges => ?_⟩
    have := d ranges; have := top.2 ranges
    omega
  refine ⟨?_,by omega,by omega,each⟩
  obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ some_
  obtain ⟨_,_,_,_,_⟩ := each r m
  omega

/-! ## Spans -/

/-- FDEs as the span that counts them and their offset in its section. -/
abbrev Held := Nat × Nat

/-- The FDEs of one span lie in it, one after the other. -/
structure Holds (rows : List Held) (all : List spans.Span) : Prop where
  inside : ∀ r ∈ rows, ∃ s, all[r.1]? = some s ∧ s.low.val ≤ r.2 ∧ r.2 ≤ s.high.val
  increasing : rows.Pairwise fun a b => a.1 = b.1 → a.2 < b.2
  proper : ∀ s ∈ all, s.low.val ≤ s.high.val

/-- FDEs of a run, or of a span of another file. -/
structure Fresh (offsets : List Nat) (s : spans.Span) : Prop where
  inside : ∀ x ∈ offsets, s.low.val ≤ x ∧ x ≤ s.high.val
  increasing : offsets.Pairwise (· < ·)
  proper : s.low.val ≤ s.high.val

private theorem joined {rows : List Held} {all : List spans.Span} (held : Holds rows all) {offsets : List Nat} {slot : Nat}
    (increasing : offsets.Pairwise (· < ·)) (after : ∀ r ∈ rows, r.1 = slot → ∀ x ∈ offsets, r.2 < x) :
    (rows ++ offsets.map fun x => (slot,x)).Pairwise fun a b => a.1 = b.1 → a.2 < b.2 := by
  refine List.pairwise_append.mpr ⟨held.increasing,List.pairwise_map.mpr (increasing.imp (S := fun a b => (slot,a).1 = (slot,b).1 → (slot,a).2 < (slot,b).2) fun h _ => h),?_⟩
  intro a ma b mb same
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mb
  exact after a ma same x mx

/-- **A span that grows still holds its FDEs in order**, and those of the run. It keeps its section. -/
theorem grows {rows : List Held} {all : Slice spans.Span} (held : Holds rows all.val) (slot : Std.Usize) (incoming : spans.Span)
    {offsets : List Nat} (fresh : Fresh offsets incoming) {all2 : Slice spans.Span}
    (run : spans.extend all slot incoming = ok (some true,all2)) :
    Holds (rows ++ offsets.map fun x => (slot.val,x)) all2.val ∧ all2.val.map (·.section) = all.val.map (·.section) ∧
      (all2.val.map (·.section))[slot.val]? = some incoming.section := by
  unfold spans.extend at run
  by_cases out : slot ≥ Slice.len all
  · simp only [out,ite_true,ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at run
  have inside : slot.val < all.val.length := by scalar_tac
  obtain ⟨s,get,is⟩ := Straight.result (Slice.index_usize_spec all slot inside)
  simp only [out,ite_false,get,bind_ok] at run
  by_cases other : s.section = incoming.section
  swap
  · simp [other] at run
  obtain ⟨⟨s1,back⟩,mut_,place⟩ := Straight.result (Slice.index_mut_usize_spec all slot inside)
  obtain ⟨e1,e2⟩ : s1 = all.val[slot.val] ∧ back = all.set slot := place
  obtain rfl : s1 = s := by rw [e1,is]
  subst e2
  simp only [other,bne_self_eq_false,Bool.false_eq_true,ite_false,mut_,bind_ok,uncurry_apply_pair,ok.injEq,Prod.mk.injEq,
    Option.some.injEq,decide_eq_true_eq] at run
  obtain ⟨follows,rfl⟩ := run
  have here : all.val[slot.val]? = some s1 := by rw [List.getElem?_eq_getElem inside,is]
  have set_ : (all.set slot {s1 with high := incoming.high}).val = all.val.set slot.val {s1 with high := incoming.high} := by simp
  have same : (all.val.set slot.val {s1 with high := incoming.high}).map (·.section) = all.val.map (·.section) := by
    rw [List.map_set]
    apply List.ext_getElem?
    intro i
    by_cases e : slot.val = i
    · subst e; simp [inside,is]
    · simp [e]
  have proper : s1.low.val ≤ s1.high.val := held.proper s1 (List.mem_of_getElem? here)
  have follows : s1.high.val < incoming.low.val := by scalar_tac
  have ordered := fresh.proper
  rw [← other,set_]
  refine ⟨⟨?_,joined held fresh.increasing ?_,?_⟩,same,by rw [same]; simp [here,other]⟩
  · intro r m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨t,at_,lo,hi⟩ := held.inside r m
      by_cases e : slot.val = r.1
      · rw [← e,here] at at_; cases at_
        exact ⟨{s1 with high := incoming.high},by rw [← e,List.getElem?_set_self inside],lo,by simp only; omega⟩
      · exact ⟨t,by rw [List.getElem?_set_ne e]; exact at_,lo,hi⟩
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      have := fresh.inside x mx
      exact ⟨_,List.getElem?_set_self inside,by simp only; omega,this.2⟩
  · intro r m e x mx
    obtain ⟨t,at_,lo,hi⟩ := held.inside r m
    rw [e,here] at at_; cases at_
    have := fresh.inside x mx; omega
  · intro t m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact held.proper t m
    · simp only; omega

/-- A new span holds the FDEs of its run. -/
theorem pushed {rows : List Held} {all : List spans.Span} (held : Holds rows all) (incoming : spans.Span) {offsets : List Nat}
    (fresh : Fresh offsets incoming) : Holds (rows ++ offsets.map fun x => (all.length,x)) (all ++ [incoming]) := by
  have before : ∀ r ∈ rows, r.1 < all.length := fun r m => by
    obtain ⟨_,at_,_⟩ := held.inside r m; exact (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨?_,joined held fresh.increasing fun r m e => by have := before r m; omega,?_⟩
  · intro r m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨t,at_,lo⟩ := held.inside r m
      exact ⟨t,by rw [List.getElem?_append_left (before r m)]; exact at_,lo⟩
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact ⟨incoming,by simp,fresh.inside x mx⟩
  · intro t m
    rcases List.mem_append.mp m with m | m
    · exact held.proper t m
    · obtain rfl := List.mem_singleton.mp m; exact fresh.proper

/-! ## Addresses -/

theorem apart_loop (ranges : Slice (Std.U64 × Std.U64)) : ∀ (n : Nat) (i : Std.Usize), ranges.val.length - i.val = n → 0 < i.val →
    spans.apart_loop ranges i = ok true → ∀ j, i.val ≤ j → (h : j < ranges.val.length) →
    (ranges.val[j-1]'(by omega)).2.val < (ranges.val[j]).1.val
  | 0, i, left, _, _ => fun j a b => by omega
  | n+1, i, left, some_, run => by
    have inside : i.val < ranges.val.length := by omega
    obtain ⟨p,get,is⟩ := Straight.result (Slice.index_usize_spec ranges i inside)
    obtain ⟨k,sub,wrapS,less⟩ := Straight.minusSize i 1#usize (by scalar_tac)
    have less : k.val = i.val-1 := by simpa using less
    obtain ⟨q,getq,isq⟩ := Straight.result (Slice.index_usize_spec ranges k (by scalar_tac))
    obtain ⟨m,add,wrapA,more⟩ := Straight.plusSize i 1#usize (by scalar_tac)
    have more : m.val = i.val+1 := by simpa using more
    have both := And.intro sub (lifted wrapS); have both2 := And.intro add (lifted wrapA)
    have lt : i < Slice.len ranges := by scalar_tac
    unfold spans.apart_loop at run
    by_cases bad : p.1 ≤ q.2
    · rw [LoopRounds.last (y := false) (by
        obtain ⟨p1,p2⟩ := p; obtain ⟨q1,q2⟩ := q
        simp only [spans.apart_loop.body,lt,ite_true,get,both,getq,bind_ok,uncurry_apply_pair,bad])] at run
      simp at run
    · rw [LoopRounds.more (y := m) (by
        obtain ⟨p1,p2⟩ := p; obtain ⟨q1,q2⟩ := q
        simp only [spans.apart_loop.body,lt,ite_true,get,both,both2,getq,bind_ok,uncurry_apply_pair,bad,ite_false])] at run
      have rest := apart_loop ranges n m (by omega) (by omega) run
      intro j a b
      rcases Nat.lt_or_ge i.val j with lt | ge
      · exact rest j (by omega) b
      · obtain rfl : j = i.val := by omega
        simp only [less] at isq
        rw [← is,← isq]; scalar_tac

/-- The check finds every overlap of neighbours, so the ranges are disjoint. -/
theorem apart_exact (ranges : Slice (Std.U64 × Std.U64)) (proper : ∀ r ∈ ranges.val, r.1.val ≤ r.2.val)
    (run : spans.apart ranges = ok true) : ranges.val.Pairwise fun a b => a.2.val < b.1.val := by
  have next := apart_loop ranges _ 1#usize rfl (by simp) run
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  obtain ⟨d,rfl⟩ : ∃ d, j = i+1+d := ⟨j-i-1,by omega⟩
  induction d with
  | zero => simpa using next (i+1) (by simp) hj
  | succ d ih =>
    have a := ih (by omega) (by omega)
    have b := next (i+1+(d+1)) (by simp; omega) hj
    have c := proper _ (List.getElem_mem (show i+1+d < ranges.val.length by omega))
    simp only [show i+1+(d+1)-1 = i+1+d by omega] at b
    omega

/-- **A certain plan counts distinct addresses.** `base` gives the address of the section of each span. The checked ranges
are those of the spans and of anything else, sorted. -/
theorem distinct {rows : List Held} {all : List spans.Span} (held : Holds rows all) (base : Std.Usize → Nat)
    (ranges : Slice (Std.U64 × Std.U64)) (others : List (Std.U64 × Std.U64)) (placed : List (Std.U64 × Std.U64))
    (at_ : List.Forall₂ (fun s r => r.1.val = base s.section+s.low.val ∧ r.2.val = base s.section+s.high.val) all placed)
    (sorted : ranges.val.Perm (placed ++ others)) (proper : ∀ r ∈ others, r.1.val ≤ r.2.val)
    (run : spans.apart ranges = ok true) (addresses : List Nat)
    (are : List.Forall₂ (fun r a => ∃ s, all[r.1]? = some s ∧ a = base s.section+r.2) rows addresses) :
    addresses.Nodup := by
  have proper_ : ∀ r ∈ placed, r.1.val ≤ r.2.val := by
    intro r m
    obtain ⟨i,lt,e⟩ := List.getElem_of_mem m
    have h := (List.forall₂_iff_get.mp at_).2 i (by rw [at_.length_eq]; exact lt) lt
    have := held.proper _ (List.get_mem all ⟨i,by rw [at_.length_eq]; exact lt⟩)
    simp only [List.get_eq_getElem,e] at h this
    omega
  have disjoint := apart_exact ranges (fun r m => by
    rcases List.mem_append.mp (sorted.mem_iff.mp m) with m | m
    · exact proper_ r m
    · exact proper r m) run
  have disjoint : (placed ++ others).Pairwise fun a b => a.2.val < b.1.val ∨ b.2.val < a.1.val :=
    (sorted.pairwise_iff fun h => h.symm).mp (disjoint.imp Or.inl)
  have disjoint := (List.pairwise_append.mp disjoint).1
  rw [List.pairwise_iff_getElem] at disjoint
  rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  intro i j hi hj lt same
  have hi' : i < rows.length := by rw [are.length_eq]; exact hi
  have hj' : j < rows.length := by rw [are.length_eq]; exact hj
  obtain ⟨s,sat,sa⟩ := (List.forall₂_iff_get.mp are).2 i hi' hi
  obtain ⟨t,tat,ta⟩ := (List.forall₂_iff_get.mp are).2 j hj' hj
  simp only [List.get_eq_getElem] at sat sa tat ta
  obtain ⟨s',at1,lo1,hi1⟩ := held.inside _ (List.getElem_mem hi')
  obtain ⟨t',at2,lo2,hi2⟩ := held.inside _ (List.getElem_mem hj')
  rw [sat] at at1; cases at1
  rw [tat] at at2; cases at2
  have order := List.pairwise_iff_getElem.mp held.increasing i j hi' hj' lt
  by_cases one : rows[i].1 = rows[j].1
  · have := order one
    rw [one,tat] at sat; cases sat
    omega
  · obtain ⟨a,ea⟩ := List.getElem?_eq_some_iff.mp sat
    obtain ⟨b,eb⟩ := List.getElem?_eq_some_iff.mp tat
    have pa := (List.forall₂_iff_get.mp at_).2 _ a (by rw [← at_.length_eq]; exact a)
    have pb := (List.forall₂_iff_get.mp at_).2 _ b (by rw [← at_.length_eq]; exact b)
    simp only [List.get_eq_getElem,ea,eb] at pa pb
    rcases Nat.lt_or_gt_of_ne one with l | g
    · have := disjoint _ _ (by rw [← at_.length_eq]; exact a) (by rw [← at_.length_eq]; exact b) l
      omega
    · have := disjoint _ _ (by rw [← at_.length_eq]; exact b) (by rw [← at_.length_eq]; exact a) g
      omega

#print axioms starts
#print axioms counts
#print axioms place_exact
#print axioms covers
#print axioms grows
#print axioms pushed
#print axioms apart_exact
#print axioms distinct
end FrameSpans
