import DsoSymbols
import DsoRefs
import ParLaws
import RangeSteps

/-! All symbols of a library, read in runs by several threads or in one. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup)
open bald_dso_definitions bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- This part has the names of these symbols, in order. In GNU mode, it also has the names that they ask others for. -/
structure Collected (d : Dynsyms (σ := σ)) (l : Lookup) (is : List Nat) (part : DynsymPart) : Prop where
  sound : ∀ r ∈ part.keys.runs, r.Sound
  names : part.keys.runs.flatMap KeyListBuilder.names = is.flatMap (plainAt l)
  written : part.keys.runs.flatMap KeyListBuilder.written = is.flatMap (versionedAt l)
  asks : d.library.lld = false → Asked l (needsOf d.library).val is (named_refs part.refs)

/-- The versions that a scan has kept are those of the library. -/
def Kept (d : Dynsyms (σ := σ)) (part : DynsymPart) : Prop := part.verneed_names = none ∨ part.verneed_names = some (needsOf d.library)

/-- The symbols of a range. -/
def spanned (r : core.ops.range.Range Std.Usize) : List Nat := List.range' r.start.val (r.end.val - r.start.val)

theorem new_ok {n total bytes : Std.Usize} {versioned : Bool} {keys : KeyListBuilder} {part : DynsymPart}
    (made : KeyListBuilder.for_run n total bytes versioned = ok keys) (h : DynsymPart.new keys = ok part) :
    part.keys.Sound ∧ part.keys.names = [] ∧ part.keys.written = [] ∧ part.keys.later.val = [] ∧
      named_refs part.refs = [] ∧ part.verneed_names = none := by
  unfold DynsymPart.new at h
  cases same h
  unfold KeyListBuilder.for_run at made
  repeat (replace made := bind_ok.mp made; obtain ⟨_,_,made⟩ := made)
  cases same made
  exact ⟨⟨rfl,(fun _ h => by cases h),fun _ => .nil⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem read_ok (host : Host σ) (joins : Joins σ) (concats : Concats σ) {d : Dynsyms (σ := σ)} {l : Lookup} (tables : Matches d l) {i : Std.Usize} (here : i.val < d.syms.val.length)
    (small : i.val < 2^32) {part part' : DynsymPart} (sound : part.keys.Sound)
    (run : Dynsyms.Insts.Bald_dynamicReadSymbol.read d i part = ok (.Ok (),part')) : Adds l i.val d.syms.val[i.val] part.keys part'.keys ∧
      (d.library.lld = false → Kept d part → Refs (needsOf d.library) (asksOf l (needsOf d.library).val i.val d.syms.val[i.val]) part part' ∧
        (Wants l i.val d.syms.val[i.val] → 1 < versionOf l i.val → held (needsOf d.library).val (versionOf l i.val) ≠ none)) := by
  unfold Dynsyms.Insts.Bald_dynamicReadSymbol.read at run
  simp only [again] at run
  peel run with y got
  obtain ⟨y',at_,isY⟩ := Straight.result (Slice.index_usize_spec d.syms i here)
  rw [← isY,← same (got.symm.trans at_)]
  exact ⟨symbol_ok host tables run small sound,fun gnu kept => refs_ok host joins concats tables gnu (fun _ => needsOf_ok) run kept⟩

theorem scan_into_ok (host : Host σ) (joins : Joins σ) (concats : Concats σ) {d : Dynsyms (σ := σ)} {l : Lookup} (tables : Matches d l) (syms : l.syms = d.syms)
    (small : d.syms.val.length < 2^32) {range : core.ops.range.Range Std.Usize} (inside : range.end.val ≤ d.syms.val.length)
    {part part' : DynsymPart} (sound : part.keys.Sound)
    (run : scan_into Dynsyms.Insts.Bald_dynamicReadSymbol range d part = ok (.Ok (),part')) :
    part'.keys.Sound ∧ part'.keys.later = part.keys.later ∧
      part'.keys.names = part.keys.names ++ (spanned range).flatMap (plainAt l) ∧
      part'.keys.written = part.keys.written ++ (spanned range).flatMap (versionedAt l) ∧
      (d.library.lld = false → Kept d part → named_refs part.refs = [] → Asked l (needsOf d.library).val (spanned range) (named_refs part'.refs)) := by
  unfold scan_into at run
  simp only [again] at run
  peel run with r looped
  obtain ⟨r,p⟩ := r
  cases same run
  unfold scan_into_loop at looped
  refine loop_ok (fun x : core.ops.range.Range Std.Usize × DynsymPart => x.1.end = range.end ∧ x.2.keys.Sound ∧ x.2.keys.later = part.keys.later ∧
      x.2.keys.names ++ (spanned x.1).flatMap (plainAt l) = part.keys.names ++ (spanned range).flatMap (plainAt l) ∧
      x.2.keys.written ++ (spanned x.1).flatMap (versionedAt l) = part.keys.written ++ (spanned range).flatMap (versionedAt l) ∧
      (d.library.lld = false → Kept d part → named_refs part.refs = [] → Kept d x.2 ∧
        ∃ done_, spanned range = done_ ++ spanned x.1 ∧ Asked l (needsOf d.library).val done_ (named_refs x.2.refs)))
    (fun x => x.1.end.val - x.1.start.val)
    (fun u => u.1 = .Ok () → u.2.keys.Sound ∧ u.2.keys.later = part.keys.later ∧
      u.2.keys.names = part.keys.names ++ (spanned range).flatMap (plainAt l) ∧
      u.2.keys.written = part.keys.written ++ (spanned range).flatMap (versionedAt l) ∧
      (d.library.lld = false → Kept d part → named_refs part.refs = [] → Asked l (needsOf d.library).val (spanned range) (named_refs u.2.refs)))
    ?_ ?_ _ _ ⟨rfl,sound,rfl,rfl,rfl,fun _ kept none_ => ⟨kept,[],rfl,by dsimp only; rw [none_]; exact .none _ _⟩⟩ looped rfl
  · rintro ⟨⟨a,z⟩,p⟩ y ⟨ends,ok_,later,names,written,asks⟩ step
    unfold scan_into_loop.body at step
    simp only [again] at step
    dsimp only at ends ok_ later names written asks
    by_cases more : a.val < z.val
    · obtain ⟨n,isN,go⟩ := LoopRounds.number a z more
      peel step with o next
      cases same (go.symm.trans next)
      peel step with r read
      obtain ⟨r,p'⟩ := r
      peel step with cf branch
      obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp branch
      · cases same step
        have here : a.val < d.syms.val.length := by rw [ends] at more; omega
        obtain ⟨⟨b1,b2,b3,b4⟩,b5⟩ := read_ok host joins concats tables here (by omega) ok_ read
        have split : spanned ⟨a,z⟩ = a.val :: spanned ⟨n,z⟩ := by
          unfold spanned
          dsimp only
          rw [isN,show z.val - a.val = (z.val - (a.val+1)) + 1 by omega,List.range'_succ]
        have at1 : plainAt l a.val = plainOf l a.val d.syms.val[a.val] := by simp [plainAt,syms,List.getElem?_eq_getElem here]
        have at2 : versionedAt l a.val = versionedOf l a.val d.syms.val[a.val] := by simp [versionedAt,syms,List.getElem?_eq_getElem here]
        refine ⟨⟨ends,b1,b2.trans later,?_,?_,?_⟩,by dsimp only; omega⟩
        · dsimp only; rw [b3,← names,split,List.flatMap_cons,at1,List.append_assoc]
        · dsimp only; rw [b4,← written,split,List.flatMap_cons,at2,List.append_assoc]
        · intro gnu kept none_
          obtain ⟨kept,done_,all,have_⟩ := asks gnu kept none_
          obtain ⟨⟨c1,c2⟩,c3⟩ := b5 gnu kept
          have at3 : l.syms.val[a.val]? = some d.syms.val[a.val] := by rw [syms]; exact List.getElem?_eq_getElem here
          refine ⟨c1,done_ ++ [a.val],by rw [all,split]; simp,?_⟩
          dsimp only
          rw [c2]
          refine have_.append ⟨by simp [asksAt,at3],fun i mem y is => ?_⟩
          obtain rfl := List.mem_singleton.mp mem
          cases at3.symm.trans is
          exact c3
      · peel step with r1 back
        cases same step
    · peel step with o next
      cases same ((LoopRounds.noNumber a z more).symm.trans next)
      cases same step
  · rintro ⟨⟨a,z⟩,p⟩ y ⟨ends,ok_,later,names,written,asks⟩ step good
    unfold scan_into_loop.body at step
    simp only [again] at step
    dsimp only at ends ok_ later names written asks
    by_cases more : a.val < z.val
    · obtain ⟨n,isN,go⟩ := LoopRounds.number a z more
      peel step with o next
      cases same (go.symm.trans next)
      peel step with r read
      obtain ⟨r,p'⟩ := r
      peel step with cf branch
      obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp branch
      · cases same step
      · peel step with r1 back
        cases same step
        change r1 = _ at good
        subst good
        exact (residual back).elim
    · peel step with o next
      cases same ((LoopRounds.noNumber a z more).symm.trans next)
      cases same step
      have none_ : spanned ⟨a,z⟩ = [] := by
        unfold spanned; dsimp only; rw [Nat.sub_eq_zero_of_le (Nat.not_lt.mp more)]; rfl
      rw [none_,List.flatMap_nil,List.append_nil] at names written
      refine ⟨ok_,later,names,written,fun gnu kept none' => ?_⟩
      obtain ⟨_,done_,all,have_⟩ := asks gnu kept none'
      rw [none_,List.append_nil] at all
      rw [all]; exact have_

/-- What one run of symbols gives. -/
theorem scan_ok (host : Host σ) (joins : Joins σ) (concats : Concats σ) {d : Dynsyms (σ := σ)} {l : Lookup} (tables : Matches d l) (syms : l.syms = d.syms)
    (small : d.syms.val.length < 2^32) {range : core.ops.range.Range Std.Usize} (inside : range.end.val ≤ d.syms.val.length)
    {part : DynsymPart} (run : scan range d = ok (.Ok part)) :
    Collected d l (spanned range) part := by
  unfold scan at run
  simp only [again] at run
  peel run with versioned _versions
  peel run with total _count
  peel run with n size
  peel run with keys alloc
  peel run with empty_ made
  peel run with r into
  obtain ⟨r,p⟩ := r
  peel run with cf branch
  obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp branch
  · cases same run
    obtain ⟨a,b,c,e,f,g⟩ := new_ok alloc made
    obtain ⟨a',b',c',e',f'⟩ := scan_into_ok host joins concats tables syms small inside a into
    have runs : p.keys.runs = [p.keys.alone] := by
      unfold KeyListBuilder.runs; rw [b',e]
    refine ⟨?_,?_,?_,fun gnu => f' gnu (.inl g) f⟩
    · intro r mem
      rw [runs,List.mem_singleton] at mem
      subst mem; exact ⟨a'.paired,a'.inside,a'.prefixes⟩
    · rw [runs]; show p.keys.names ++ [] = _; rw [c',b,List.append_nil,List.nil_append]
    · rw [runs]; show p.keys.written ++ [] = _; rw [e',c,List.append_nil,List.nil_append]
  · exact (residual run).elim

/-! # Runs of symbols -/

theorem Collected.append {d : Dynsyms (σ := σ)} {l : Lookup} {is js : List Nat} {x y z : DynsymPart} (a : Collected d l is x) (b : Collected d l js y)
    (runs : z.keys.runs = x.keys.runs ++ y.keys.runs) (refs : z.refs.val = x.refs.val ++ y.refs.val) : Collected d l (is ++ js) z := by
  refine ⟨?_,?_,?_,fun gnu => ?_⟩
  · intro r mem
    rw [runs] at mem
    exact (List.mem_append.mp mem).elim (a.sound r) (b.sound r)
  · rw [runs,List.flatMap_append,List.flatMap_append,a.names,b.names]
  · rw [runs,List.flatMap_append,List.flatMap_append,a.written,b.written]
  · have := (a.asks gnu).append (b.asks gnu)
    rwa [named_refs,refs,List.map_append]

/-- The parts of the runs, joined. -/
theorem joined_ok {d : Dynsyms (σ := σ)} {l : Lookup} {parts : alloc.vec.Vec (core.result.Result DynsymPart anyhow.Error)} {ranges : List (List Nat)}
    (each : List.Forall₂ (fun p is => ∀ part, p = .Ok part → Collected d l is part) parts.val ranges)
    {whole : DynsymPart} (run : joined parts = ok (.Ok whole)) : Collected d l ranges.flatten whole := by
  unfold joined at run
  simp only [again] at run
  peel run with it start
  cases same start
  peel run with r next
  obtain ⟨o,rest⟩ := r
  rcases popped next with ⟨rfl,is⟩ | ⟨x,rfl,is⟩
  · peel run with keys alloc
    unfold KeyListBuilder.with_capacity at alloc
    peel run with p made
    cases same run
    obtain ⟨a,b,c,e,f,_⟩ := new_ok alloc made
    change parts.val = [] at is
    rw [is] at each
    cases each
    have runs : p.keys.runs = [p.keys.alone] := by unfold KeyListBuilder.runs; rw [e]
    refine ⟨fun r mem => ?_,?_,?_,fun _ => by show Asked _ _ _ (named_refs p.refs); rw [f]; exact .none _ _⟩
    · change r ∈ p.keys.runs at mem
      rw [runs] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨a.paired,a.inside,a.prefixes⟩
    · show p.keys.runs.flatMap _ = _; rw [runs]; show p.keys.names ++ [] = _; rw [b]; rfl
    · show p.keys.runs.flatMap _ = _; rw [runs]; show p.keys.written ++ [] = _; rw [c]; rfl
  · peel run with cf branch
    obtain ⟨first,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp branch
    · dsimp only at run
      change parts.val = _ at is
      rw [is] at each
      cases each with | @cons _ now _ later here others => ?_
      unfold joined_loop at run
      refine loop_ok (fun x : alloc.vec.into_iter.IntoIter (core.result.Result DynsymPart anyhow.Error) × alloc.vec.Vec (Slice Std.U8) ×
            alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32) × alloc.vec.Vec Std.U8 × alloc.vec.Vec KeyListBuilder × Bool ×
            alloc.vec.Vec DsoRef × alloc.vec.Vec (Slice Std.U8 × Option bald_dso_tables.NeededVersion) ×
            Option (alloc.vec.Vec (Option bald_dso_tables.NeededVersion)) × Bool × Bool × Bool × Bool × Bool =>
          let ⟨it,keys,symbols,versions,bytes,queued,paired,refs,strong,needs,a,c,e,f,g⟩ := x
          ∃ done_ left, (now :: later).flatten = done_ ++ left.flatten ∧
            List.Forall₂ (fun p is => ∀ part, p = .Ok part → Collected d l is part) (alloc.vec.Vec.val it) left ∧
            Collected d l done_ ⟨⟨keys,symbols,versions,bytes,queued,paired⟩,refs,strong,needs,a,c,e,f,g⟩)
        (fun x => (alloc.vec.Vec.val x.1).length)
        (fun u => ∀ whole, u = .Ok whole → Collected d l (now :: later).flatten whole) ?_ ?_ _ _
        ⟨now,later,rfl,others,by dsimp only; rw [again]; exact here _ rfl⟩ run _ rfl
      · rintro ⟨it,v,v1,v2,v3,v4,paired,v5,v6,o,b,b1,b2,b3,b4⟩ y ⟨done_,left,all,rest_,have_⟩ step
        unfold joined_loop.body at step
        simp only [again] at step
        peel step with r next
        obtain ⟨o,rest⟩ := r
        rcases popped next with ⟨rfl,is⟩ | ⟨x,rfl,is⟩
        · cases same step
        · peel step with cf branch
          obtain ⟨dp,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp branch
          · peel step with whole joined_
            cases same step
            dsimp only at rest_ have_ ⊢
            rw [is] at rest_
            cases rest_ with | @cons _ now' _ later' here' others' => ?_
            refine ⟨⟨done_ ++ now',later',by rw [all]; simp,others',?_⟩,by rw [is]; simp⟩
            rw [again]
            unfold DynsymPart.append at joined_
            peel joined_ with klb append_
            peel joined_ with w1 e1
            peel joined_ with w2 e2
            cases same joined_
            rw [again] at append_
            exact have_.append (here' _ rfl) (append_ok append_).2 (extend_ok e1)
          · peel step with r1 back
            cases same step
      · rintro ⟨it,v,v1,v2,v3,v4,paired,v5,v6,o,b,b1,b2,b3,b4⟩ y ⟨done_,left,all,rest_,have_⟩ step whole good
        unfold joined_loop.body at step
        simp only [again] at step
        peel step with r next
        obtain ⟨o,rest⟩ := r
        rcases popped next with ⟨rfl,is⟩ | ⟨x,rfl,is⟩
        · cases same step
          rw [is] at rest_
          cases rest_
          cases good
          rw [all]; simpa using have_
        · peel step with cf branch
          obtain ⟨dp,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp branch
          · peel step with whole_ joined_
            cases same step
          · peel step with r1 back
            cases same step
            subst good
            exact (residual back).elim
    · exact (residual run).elim

open RangeSteps core.iter.traits.iterator core.iter.adapters in
theorem spanned_runs {step count : Std.Usize} (piece : Std.Usize → core.ops.range.Range Std.Usize)
    (starts : ∀ x, (piece x).start = x) (ends : ∀ x, x.val < count.val → (piece x).end.val = min (x.val + step.val) count.val) {a : Nat} {xs}
    (h : Offsets step.val count.val a xs) (le : a ≤ count.val) : (xs.map piece).flatMap spanned = List.range' a (count.val - a) := by
  induction h with
  | nil done => rw [Nat.sub_eq_zero_of_le done]; rfl
  | cons x rest more tail ih =>
    rw [List.map_cons,List.flatMap_cons,ih (by omega),spanned,starts,ends x more]
    by_cases fits : x.val + step.val ≤ count.val
    · rw [Nat.min_eq_left fits,Nat.add_sub_cancel_left,List.range'_append_1]
      congr 1; omega
    · rw [Nat.min_eq_right (by omega),Nat.sub_self,List.range'_zero,List.append_nil]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open RangeSteps core.iter.traits.iterator core.iter.adapters in
/-- The runs cover all symbols but the first, in order. They are the same however many workers read them. -/
theorem in_runs_ok {T F : Type} {f : core.ops.function.Fn F (core.ops.range.Range Std.Usize) T} {par : bald_par.Par} {count : Std.Usize}
    {state : F} {v : alloc.vec.Vec T} (small : count.val + 4096 ≤ Std.Usize.max) (run : in_runs (σ := σ) f par count state = ok v) :
    ∃ rs, bald_par.each (f.call state) rs = ok v.val ∧ (∀ r ∈ rs, r.end.val ≤ count.val) ∧
      rs.flatMap spanned = List.range' 1 (count.val - 1) := by
  have alone {t : T} (one : f.call state ⟨1#usize,count⟩ = ok t) : bald_par.each (f.call state) [⟨1#usize,count⟩] = ok [t] := by
    simp [bald_par.each,one]
  have made {t : T} (h : (do let y ← lift (Std.Array.to_slice (Array.make 1#usize [ t ] : Array T 1#usize)); ok (alloc.slice.Slice.into_vec y)) = ok v) :
      v.val = [t] := by
    peel h with y one
    cases same one
    rw [← same h]
    exact Slice.from_val _ _
  have whole : [(⟨1#usize,count⟩ : core.ops.range.Range Std.Usize)].flatMap spanned = List.range' 1 (count.val - 1) := by
    simp [spanned]
  unfold in_runs at run
  peel run with least two
  rcases tested run with ⟨big,run⟩ | ⟨_,run⟩
  · peel run with several workers
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · have isRun : in_runs.RUN.val = 4096 := by unfold in_runs.RUN; rfl
      have least_ : least.val = 8192 := by
        first
          | rw [times two,isRun]; rfl
          | rw [← same two,Std.Usize.wrapping_mul_val_eq,isRun]; exact Nat.mod_eq_of_lt (by simp; scalar_tac)
      have big : 8192 ≤ count.val := by rw [← least_]; exact big
      obtain ⟨xs,starts,offsets⟩ := stepped in_runs.RUN 1#usize count (by omega) (by show 1 ≤ _; omega)
      peel run with sb step
      have step : (⟨⟨1#usize,count⟩,in_runs.RUN⟩ : step_by.StepBy _) = sb := by
        refine same (Eq.trans ?_ step)
        show _ = Iterator.step_by.default _ _
        rw [Iterator.step_by.default,ite_eq_right (by omega)]
      subst step
      peel run with m mapping
      cases same mapping
      peel run with runs gather
      let piece (x : Std.Usize) : core.ops.range.Range Std.Usize :=
        ⟨x,core.cmp.impls.OrdUsize.min (Std.Usize.wrapping_add x in_runs.RUN) count⟩
      have ends (x : Std.Usize) (more : x.val < count.val) : (piece x).end.val = min (x.val + in_runs.RUN.val) count.val := by
        obtain ⟨n,_,add2,isN⟩ := Straight.plusSize x in_runs.RUN (by omega)
        show (core.cmp.impls.OrdUsize.min _ count).val = _
        rw [add2,← isN]
        unfold core.cmp.impls.OrdUsize.min
        split <;> scalar_tac
      have pieces := starts.map (in_runs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize f) count piece fun x mem => by
        have := below offsets x mem
        obtain ⟨n,add1,add2,_⟩ := Straight.plusSize x in_runs.RUN (by omega)
        show in_runs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize.call_mut f count x = _
        unfold in_runs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeRangeUsize.call_mut
        dsimp only [piece]
        first
          | exact (Straight.pass (add1.trans (congrArg ok add2.symm)) _).trans (Straight.pass rfl _)
          | exact (Straight.pass rfl _).trans (Straight.pass rfl _)
      have gather := collected pieces gather
      peel run with ii into
      cases same into
      peel run with m1 mapping
      cases same mapping
      have ran := ParLaws.collect_map (ParLaws.gives_vec par runs) f state run
      rw [gather] at ran
      refine ⟨_,ran,?_,?_⟩
      · intro r mem
        obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
        rw [ends x (below offsets x at_)]; exact Nat.min_le_right _ _
      · exact spanned_runs piece (fun _ => rfl) ends offsets (by show 1 ≤ _; omega)
    · peel run with t one
      exact ⟨_,(alone one).trans (congrArg ok (made run).symm),by simp,whole⟩
  · peel run with t one
    exact ⟨_,(alone one).trans (congrArg ok (made run).symm),by simp,whole⟩

#print axioms scan_ok
#print axioms joined_ok
#print axioms in_runs_ok

end bald_dynamic
