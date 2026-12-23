import MachoChainLinks
import MachoOctets

/-! A patch links the pointers of a page again, as the reference does. -/
open Aeneas Aeneas.Std Result
open bald_macho_chain_encoding hiding pack
open MachoOctets (step)
open MachoLink.Tables (Write le)
open MachoLink.Tables.Chain (Slot encode Format link chain firstStart noStart)
namespace MachoChainWords
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem away {x y : Std.U64} (h : y.val ≤ x.val) : (∃ z, x - y = ok z ∧ z.val = x.val - y.val) ∧
    (Std.U64.wrapping_sub x y).val = x.val - y.val := by
  constructor
  · obtain ⟨z,h,e⟩ := Straight.result (Std.U64.sub_spec (x := x) (y := y) h)
    exact ⟨z,h,by omega⟩
  · rw [Std.U64.wrapping_sub_val_eq]
    have := x.hBounds
    have := y.hBounds
    simp only [UScalar.size_def,UScalarTy.numBits] at *
    omega

private theorem more {x y : Std.U64} (h : x.val + y.val < 2 ^ 64) : (∃ z, x + y = ok z ∧ z.val = x.val + y.val) ∧
    (Std.U64.wrapping_add x y).val = x.val + y.val := by
  constructor
  · obtain ⟨z,h,e⟩ := Straight.result (Std.U64.add_spec (x := x) (y := y) (by scalar_tac))
    exact ⟨z,h,e⟩
  · rw [Std.U64.wrapping_add_val_eq]
    simp only [UScalar.size_def,UScalarTy.numBits]
    exact Nat.mod_eq_of_lt h

private theorem over {x y : Std.U64} (h : y.val ≠ 0) : ∃ z, x / y = ok z ∧ z.val = x.val / y.val := by
  obtain ⟨z,h,e⟩ := Straight.result (Std.U64.div_spec (x := x) (y := y) h)
  exact ⟨z,h,e⟩

private theorem multiple {x y : Std.U64} :
    core.num.U64.is_multiple_of x y = ok true ↔ x.val % y.val = 0 := by
  unfold core.num.U64.is_multiple_of UScalar.is_multiple_of
  simp

/-- `d` is the distance to the pointer that follows the one at `o`, or 0. -/
def Gap (o d : Nat) : Option Std.U64 → Prop
  | none => d = 0
  | some q => o + 8 ≤ q.val ∧ d = q.val - o

theorem distance_ok {offset page d : Std.U64} {following : Option Std.U64}
    (run : relink.distance offset following page = ok (.Ok d)) :
    offset.val + 8 ≤ page.val ∧ Gap offset.val d.val following := by
  have eight : (8#u64 : Std.U64).val = 8 := rfl
  have top := offset.hBounds
  have high := page.hBounds
  simp only [UScalar.size_def,UScalarTy.numBits] at top high
  unfold relink.distance at run
  split_ifs at run with small
  · simp at run
  have small : 8 ≤ page.val := by scalar_tac
  obtain ⟨⟨a,a1,a2⟩,a3⟩ := away (x := page) (y := 8#u64) (by omega)
  simp only [a1,bind_ok,lift] at run
  split_ifs at run with far
  · simp at run
  have fits : offset.val + 8 ≤ page.val := by
    have : offset.val ≤ page.val - 8 := by first | (rw [← a3]; scalar_tac) | (rw [← eight,← a2]; scalar_tac)
    omega
  refine ⟨fits,?_⟩
  cases following with
  | none => simp only [ok.injEq,core.result.Result.Ok.injEq] at run; subst run; rfl
  | some q =>
    obtain ⟨⟨b,b1,b2⟩,b3⟩ := more (x := offset) (y := 8#u64) (by omega)
    simp only [b1,bind_ok] at run
    split_ifs at run with near
    · simp at run
    have apart : offset.val + 8 ≤ q.val := by
      first | (rw [← eight,← b3]; scalar_tac) | (rw [← eight,← b2]; scalar_tac)
    obtain ⟨⟨c,c1,c2⟩,c3⟩ := away (x := q) (y := offset) (by omega)
    simp only [c1,bind_ok,ok.injEq,core.result.Result.Ok.injEq] at run
    subst run
    exact ⟨apart,by first | exact c2 | exact c3⟩

theorem link_ok {arm : Bool} {s : Slot} {w offset d r : Std.U64} (made : encode arm s 0 = .ok w.val)
    (run : relink.link w offset d arm = ok (.Ok r)) :
    d.val % (if arm then 8 else 4) = 0 ∧ encode arm s (d.val / (if arm then 8 else 4)) = .ok r.val := by
  unfold relink.link at run
  have choose (next : Std.U64) : Stride.checked arm next = ok none ∨
      Stride.checked arm next = ok (some next) ∧ next.val < 2 ^ (if arm then 11 else 12) := by
    rw [stride]
    by_cases small : next.val < 2 ^ (if arm then 11 else 12)
    · exact .inr ⟨by rw [ite_eq_left small],small⟩
    · exact .inl (by rw [ite_eq_right small])
  cases arm
  · simp only [Bool.false_eq_true,ite_false,bind_ok] at run ⊢
    obtain ⟨b,_,run⟩ := step run
    cases b
    · simp at run
    obtain ⟨b,h,run⟩ := step run
    cases b
    · simp at run
    obtain ⟨n,h1,h2'⟩ := over (x := d) (y := 4#u64) (by decide)
    simp only [ite_true,h1,bind_ok] at run
    refine ⟨multiple.mp h,?_⟩
    rcases choose n with no | ⟨yes,small⟩
    · rw [no] at run; simp at run
    · obtain ⟨r',join,is⟩ := linked _ s w n made small
      rw [yes,bind_ok] at run
      simp only [join,bind_ok,ok.injEq,core.result.Result.Ok.injEq] at run
      rw [← run]; exact (congrArg (encode _ s) h2').symm.trans is
  · simp only [ite_true,bind_ok] at run ⊢
    obtain ⟨b,_,run⟩ := step run
    cases b
    · simp at run
    obtain ⟨b,h,run⟩ := step run
    cases b
    · simp at run
    obtain ⟨n,h1,h2'⟩ := over (x := d) (y := 8#u64) (by decide)
    simp only [ite_true,h1,bind_ok] at run
    refine ⟨multiple.mp h,?_⟩
    rcases choose n with no | ⟨yes,small⟩
    · rw [no] at run; simp at run
    · obtain ⟨r',join,is⟩ := linked _ s w n made small
      rw [yes,bind_ok] at run
      simp only [join,bind_ok,ok.injEq,core.result.Result.Ok.injEq] at run
      rw [← run]; exact (congrArg (encode _ s) h2').symm.trans is

/-- The slots at the given offsets, whose words `ws` hold so far without links. -/
def Loose (arm : Bool) (ws : List (Std.U64 × Std.U64)) (slots : List Slot) : Prop :=
  List.Forall₂ (fun w s => encode arm s 0 = .ok w.2.val) ws slots

/-- What the words write. -/
def writes (ws : List (Std.U64 × Std.U64)) : List Write := ws.map fun w => ⟨w.1.val,le 8 w.2.val⟩

private theorem stop {lo hi : Std.Usize} (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem go {lo hi : Std.Usize} (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem got {words : Slice (Std.U64 × Std.U64)} {n : Std.Usize} (less : n.val < words.val.length) :
    Slice.index_usize words n = ok words.val[n.val] := by
  obtain ⟨x,h,e⟩ := Straight.result (Slice.index_usize_spec words n (by simpa using less))
  rw [h,e]

private theorem succ {words : Slice (Std.U64 × Std.U64)} {n : Std.Usize} (less : n.val < words.val.length) :
    ∃ m : Std.Usize, m.val = n.val+1 ∧ (n + 1#usize = ok m) ∧ Std.Usize.wrapping_add n 1#usize = m := by
  have top := words.property
  obtain ⟨m,h,e⟩ := Straight.result (Std.Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
  refine ⟨m,by simpa using e,h,?_⟩
  apply UScalar.eq_of_val_eq
  rw [Std.Usize.wrapping_add_val_eq,e]
  apply Nat.mod_eq_of_lt
  have := m.hBounds
  rw [e] at this; rwa [UScalar.size_def]

/-- One turn that goes on. -/
private theorem turn {arm : Bool} {page : Std.U64} {n : Std.Usize} {words : Slice (Std.U64 × Std.U64)}
    (less : n.val < words.val.length) {c} (run : relink.link_page_loop.body arm page ⟨n,Slice.len words⟩ words = ok c) :
    (∃ e, c = .done (.Err e,words)) ∨ ∃ (d r : Std.U64) (j : Std.Usize) (next : Slice (Std.U64 × Std.U64)),
      relink.distance words.val[n.val].1 (words.val[n.val+1]?.map (·.1)) page = ok (.Ok d) ∧
      relink.link words.val[n.val].2 words.val[n.val].1 d arm = ok (.Ok r) ∧ j.val = n.val+1 ∧
      next.val = words.val.set n.val (words.val[n.val].1,r) ∧ c = .cont (⟨j,Slice.len words⟩,next) := by
  obtain ⟨j,j1,j2⟩ := go (lo := n) (hi := Slice.len words) (by simpa using less)
  simp only [relink.link_page_loop.body,j2,bind_ok,uncurry_apply_pair] at run
  obtain ⟨m,m1,m2,m3⟩ := succ less
  have follow : (if m < Slice.len words then do
        let (o,_) ← Slice.index_usize words m
        ok (some o)
      else ok none) = ok (words.val[n.val+1]?.map (·.1)) := by
    by_cases h : n.val+1 < words.val.length
    · have h' : m.val < words.val.length := by omega
      have : m < Slice.len words := by simpa using h'
      rw [ite_eq_left this,got h',List.getElem?_eq_getElem h]
      simp [m1]; rfl
    · have : ¬ m < Slice.len words := by simpa [m1] using h
      rw [ite_eq_right this,List.getElem?_eq_none (by omega)]; rfl
  simp only [got less,m2,m3,lift,bind_ok,uncurry_apply_pair] at run
  obtain ⟨o,h,run⟩ := step run
  obtain rfl : words.val[n.val+1]?.map (·.1) = o := by
    have := h.symm.trans follow
    simpa using this.symm
  obtain ⟨d,h1,run⟩ := step run
  cases d with
  | Err e => exact .inl ⟨e,by simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] using run.symm⟩
  | Ok d =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨r,h2,run⟩ := step run
    cases r with
    | Err e => exact .inl ⟨e,by simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] using run.symm⟩
    | Ok r =>
      obtain ⟨⟨x,back⟩,h3,e1,e2⟩ := Straight.result (Slice.index_mut_usize_spec words n (by simpa using less))
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,h3,uncurry_apply_pair,ok.injEq] at run
      have e1 : x = words.val[n.val] := by simpa using e1
      subst e1
      subst e2
      refine .inr ⟨d,r,j,Slice.set words n (words.val[n.val].1,r),h1,h2,j1,by simp,?_⟩
      · generalize words.val[n.val] = y at run ⊢
        obtain ⟨y1,y2⟩ := y
        simpa using run.symm

private theorem loop_ok {arm : Bool} {page : Std.U64} {f : Format} (kind : f.arm64e = arm) (by_ : f.stride = if arm then 8 else 4)
    {start : Std.U16} :
    ∀ (rest : List (Std.U64 × Std.U64)) (slots : List Slot) (n : Std.Usize) (words out : Slice (Std.U64 × Std.U64)),
      words.val.drop n.val = rest → Loose arm rest slots →
      relink.link_page_loop ⟨n,Slice.len words⟩ words arm page = ok (.Ok start,out) →
      ∃ made, chain f page.val ((rest.map fun w => w.1.val).zip slots) = .ok (writes made) ∧
        out.val = words.val.take n.val ++ made ∧ made.map (·.1) = rest.map (·.1) ∧
        start.val = match out.val with | [] => 65535 | w :: _ => w.1.val % 2 ^ 16
  | [], _, n, words, out, h, .nil, run => by
    have last := List.drop_eq_nil_iff.mp h
    rw [relink.link_page_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change relink.link_page_loop.body arm page ⟨n,Slice.len words⟩ words = _ at turn
    simp only [relink.link_page_loop.body,stop (lo := n) (hi := Slice.len words) (by simpa using last),bind_ok,
      uncurry_apply_pair,lift] at turn
    have all : start.val = (match out.val with | [] => 65535 | w :: _ => w.1.val % 2 ^ 16) ∧ out = words := by
      by_cases none_ : words.val = []
      · have e : core.slice.Slice.is_empty words = ok true := by simp [core.slice.Slice.is_empty,none_]
        simp only [e,bind_ok,ite_true,ok.injEq] at turn
        subst turn
        simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        exact ⟨by rw [none_]; simp [DYLD_CHAINED_PTR_START_NONE],rfl⟩
      · have e : core.slice.Slice.is_empty words = ok false := by simp [core.slice.Slice.is_empty,none_]
        have some_ : (0#usize : Std.Usize).val < words.val.length := List.length_pos_iff.mpr none_
        rw [e,bind_ok,got some_] at turn
        simp only [Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair] at turn
        generalize hv : words.val[(0#usize : Std.Usize).val] = v at turn
        obtain ⟨v1,v2⟩ := v
        obtain rfl : _ = c := by simpa using turn
        simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        refine ⟨?_,rfl⟩
        obtain ⟨w,l,e⟩ := List.exists_cons_of_ne_nil none_
        simp only [e]
        rw [UScalar.cast_val_eq]
        have : words.val[(0#usize : Std.Usize).val] = w := by simp [e]
        rw [← this,hv]; rfl
    obtain ⟨a,rfl⟩ := all
    exact ⟨[],rfl,by rw [List.append_nil,List.take_of_length_le last],rfl,a⟩
  | x :: rest, s :: slots, n, words, out, h, .cons first all, run => by
    have less : n.val < words.val.length := by
      have := congrArg List.length h
      simp at this; omega
    have h' := h
    rw [List.drop_eq_getElem_cons less,List.cons.injEq] at h
    rw [relink.link_page_loop,loop.eq_def] at run
    obtain ⟨c,went,run⟩ := step run
    change relink.link_page_loop.body arm page ⟨n,Slice.len words⟩ words = _ at went
    rcases turn less went with ⟨e,rfl⟩ | ⟨d,r,j,next,h1,h2,j1,j2,rfl⟩
    · simp at run
    have long : Slice.len next = Slice.len words := by
      apply UScalar.eq_of_val_eq; simp [j2]
    simp only at run
    change relink.link_page_loop ⟨j,Slice.len words⟩ next arm page = _ at run
    rw [← long] at run
    obtain ⟨made,m1,m2,m3,m4⟩ := loop_ok kind by_ rest slots j next out (by
      rw [j1,j2,List.drop_set_of_lt (by omega)]; exact h.2) all run
    rw [h.1] at h1 h2 j2
    obtain ⟨fits,far⟩ := distance_ok h1
    obtain ⟨whole,is⟩ := link_ok first h2
    refine ⟨(x.1,r) :: made,?_,?_,by simp [m3],m4⟩
    · have after : words.val[n.val+1]? = rest[0]? := by rw [← h.2]; simp
      rw [after] at far
      have stride_ : link f x.1.val ((rest.map fun w => w.1.val).zip slots) = .ok (d.val / (if arm then 8 else 4)) := by
        cases all with
        | nil =>
          have : d.val = 0 := far
          simp [link,this]
        | @cons y _ _ _ _ _ =>
          obtain ⟨apart,is_⟩ : x.1.val + 8 ≤ y.1.val ∧ d.val = y.1.val - x.1.val := far
          rw [is_] at whole ⊢
          simp only [List.map_cons,List.zip_cons_cons,link,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,
            Bool.and_eq_true,decide_eq_true_eq,by_]
          exact ⟨(),⟨by omega,whole⟩,trivial⟩
      simp only [List.map_cons,List.zip_cons_cons,chain,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,
        decide_eq_true_eq,writes]
      exact ⟨(),fits,_,stride_,_,by rw [kind]; exact is,_,m1,rfl⟩
    · rw [m2,j1,j2,List.take_succ_eq_append_getElem (by simpa using less)]
      simp [List.take_set_of_le (Nat.le_refl _)]

/-- `link_page` gives the words of a page the reference's links. `words` has
the pointers' places in the page and their words, which have no links. -/
theorem link_page {arm : Bool} {page : Std.U64} {f : Format} (kind : f.arm64e = arm) (by_ : f.stride = if arm then 8 else 4)
    (small : page.val ≤ 2 ^ 15) {words out : Slice (Std.U64 × Std.U64)} {slots : List Slot} {start : Std.U16}
    (loose : Loose arm words.val slots) (run : relink.link_page words arm page = ok (.Ok start,out)) :
    chain f page.val ((words.val.map fun w => w.1.val).zip slots) = .ok (writes out.val) ∧
      firstStart 0 ((words.val.map fun w => w.1.val).zip slots) = .ok start.val := by
  obtain ⟨made,m1,m2,m3,m4⟩ := loop_ok kind by_ words.val slots 0#usize words out rfl loose (by simpa [relink.link_page] using run)
  have m2 : out.val = made := by simpa using m2
  subst m2
  refine ⟨m1,?_⟩
  generalize words.val = ws at loose m1 m3
  cases loose with
  | nil =>
    have : out.val = [] := by simpa using m3
    simp only [this] at m4
    rw [m4]; rfl
  | @cons w s ws ss _ _ =>
    obtain ⟨o,l,e⟩ : ∃ o l, out.val = o :: l := List.exists_cons_of_ne_nil (by intro e; simp [e] at m3)
    rw [e] at m3 m4
    simp only [List.map_cons,List.cons.injEq] at m3
    simp only [List.map_cons,List.zip_cons_cons,chain,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,
      decide_eq_true_eq] at m1
    obtain ⟨_,fits,_⟩ := m1
    simp only [List.map_cons,List.zip_cons_cons,firstStart,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,
      Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨(),⟨by omega,by omega⟩,?_⟩
    simp only at m4
    rw [m4,m3.1]; omega

#print axioms link_page

end MachoChainWords
