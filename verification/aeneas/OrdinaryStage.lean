import DefaultStage
import DefaultOrder

/-! The order and the addresses of an ordinary link together: `bald_layout_default_order::arrange`, then
`bald_layout_default_addresses::assign`. The assumptions are about the sections before both. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
namespace OrdinaryStage
open LoadStage LayoutStage
variable {σ : Type} [bald_layout_builtin_order.Foreign σ]

/-- An ordinary link before its layout. -/
structure Ready (now : Bool) (outs : Slice Step.Section) (o : bald_layout_default_addresses.Options) (r : bald_layout_segments.Grouping) : Prop where
  sections : DefaultOrder.Inputs now outs
  some_ : outs.val ≠ []
  room : outs.val.length < Std.U32.max
  /-- At most one section has the rank of `.got.plt`. -/
  one : ∀ (i j : Nat) s t, i ≠ j → outs.val[i]? = some s → outs.val[j]? = some t → RankFits.ranking now s = 35 → RankFits.ranking now t ≠ 35
  bss : ∀ s ∈ outs.val, bytes s.name = str ".bss" → s.flags.val.testBit 10 = false
  now_ : o.now = now
  grouping : r.inserted = false ∧ r.rosegment = true
  pages : valid (UScalar.val (ty := .U64) o.pages.load) ∧ valid (UScalar.val (ty := .U64) o.pages.relro) ∧ valid o.word.val
  small : 4096 ∣ UScalar.val (ty := .U64) o.pages.load

theorem rank_of_place {s : OrderStage.Sorted} (h : RelroOrder.place s = 140) : s.rank.val = 35 := by
  unfold RelroOrder.place at h
  split at h <;> omega

/-- `arrange` returns, and what `assign` makes of the result is what stage 85 says of the sections. -/
theorem placed (total : SectionKeys.Total σ)
    (known : ∀ n, bytes n ∈ RankFits.tails → bald_layout_builtin_order.bald_layout_default_names.named_by_default_script n = ok true)
    {now : Bool} {link : OrderCalls.Given.Rules} (native : RankLink.Native now (OrderCalls.rules link))
    {T : Step.Section → bald_layout_builtin_step.plain.Traits}
    (tests : ∀ s, bald_layout_builtin_step.relro.in_relro_for s now false = ok (T s).relro ∧
      bald_layout_builtin_step.relro.has_lazy_header s = ok (T s).lazy)
    {outs : Slice Step.Section} {o : bald_layout_default_addresses.Options} {r : bald_layout_segments.Grouping} (R : Ready now outs o r)
    {F : Type} (inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.Usize)) (inputs : F)
    (ranks : NotePlaces.Total (inst.call_once inputs ())) (shared : Bool) :
    ∃ (order : alloc.vec.Vec OrderCalls.Given.Id) (outs' : Slice Step.Section),
      bald_layout_default_order.arrange (σ := Unit) inst (over OrderCalls.given outs) link 62#u16 shared inputs =
        ok (order,over OrderCalls.given outs') ∧
      ∀ (v : alloc.vec.Vec Seg.Segment) (g : alloc.vec.Vec DefaultCalls.Given.Segment) A outs₂,
        bald_layout_segments.default_segments (over grouped outs') order.slice r = ok v → g.val = v.val.map DefaultCalls.back →
        bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given outs') order.slice g o = ok (.Ok A,outs₂) →
        A.memory.val < 2^47 →
        ∃ (loaded_ final_ : Slice Step.Section) (finish : Std.U64) (bss : Option Std.Usize) (ss ss' : List Step.Section),
          outs₂ = over DefaultCalls.given final_ ∧ LoadBody.Ordered outs' order.slice ss ∧
          DefaultStage.Loads outs' loaded_ order.slice o bss ss ss' ∧
          FilePlaces.Placed (over DefaultCalls.filed loaded_) (over DefaultCalls.filed final_) order.slice finish.val A.file.val ∧
          ∀ a : BaldStage.Addresses, a.outputs = final_.val.map staged →
            a.segments = A.segments.val.map (fun g => final (DefaultCalls.mapped g)) → a.finish = finish.val →
            Paged a (UScalar.val (ty := .U64) o.pages.load) → a.headers ≤ o.headers.val →
            Sited (outs.val.map staged) a ∧ Ends (DefaultStage.ruled o bss) T ss ss' a ∧ (o.relro = true → DefaultStage.Fenced A.relro a) := by
  have on : (DefaultStage.ruled { o with relro := true } none).relro = true := rfl
  obtain ⟨order,outs',align,run,perm,len,each,good,final_,pairs,-,-⟩ :=
    DefaultOrder.arranged total known native on tests R.sections inst inputs ranks shared
  obtain ⟨ss,row,usual,count,whole⟩ := DefaultOrder.usable perm len (fun s m => (good s m).2) final_
  refine ⟨order,outs',run,fun v g A outs₂ groups is go low => ?_⟩
  have lt : outs.val.length < Std.Usize.max := by have := R.room; scalar_tac
  have ready : DefaultStage.Ready outs' order.slice ss o r :=
    { row, usual, grouping := R.grouping, pages := R.pages, small := R.small, room := by omega
      whole := fun k s f _ => whole k (by rw [← len]; exact (List.getElem?_eq_some_iff.mp f).1)
      some_ := fun e => R.some_ (List.eq_nil_of_length_eq_zero (by rw [← count,e]; rfl)) }
  obtain ⟨loaded_,last,finish,bss,ss',out,loads,filed,all_⟩ := DefaultStage.assigned ready T (fun s => by rw [R.now_]; exact tests s) groups is go low
  refine ⟨loaded_,last,finish,bss,ss,ss',out,row,loads,filed,fun a outputs segments ends paged heads => ?_⟩
  obtain ⟨sited,closed,fenced⟩ := all_ a outputs segments ends paged heads
  -- The section before the order that a section after it comes from.
  have back {k : Nat} {s' : Step.Section} (f : outs'.val[k]? = some s') : ∃ s, outs.val[k]? = some s ∧ DefaultOrder.Kept now s s' := by
    have lt : k < outs.val.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp f).1
    obtain ⟨t,g,h⟩ := each k _ (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (f.symm.trans g)
    exact ⟨_,List.getElem?_eq_getElem lt,h⟩
  refine ⟨sited.earlier (by simp [len]) fun k x y f f' => ?_,closed,fun relro => fenced ?_⟩
  · obtain ⟨s,g,rfl⟩ : ∃ s, outs.val[k]? = some s ∧ staged s = x := by simpa using f
    obtain ⟨t,g',rfl⟩ : ∃ t, outs'.val[k]? = some t ∧ staged t = y := by simpa using f'
    obtain ⟨u,h,kept⟩ := back g'
    obtain rfl := Option.some.inj (g.symm.trans h)
    refine ⟨?_,?_,?_,kept.divides⟩ <;> · rw [kept.same]; rfl
  have at_ {k : Nat} {s : Step.Section} (f : (over OrderStage.sorted outs').val[k]? = some (OrderStage.sorted s)) : s ∈ outs'.val := by
    obtain ⟨t,g,e⟩ : ∃ t, outs'.val[k]? = some t ∧ OrderStage.sorted t = OrderStage.sorted s := by simpa [over] using f
    have : t = s := by cases s; cases t; simpa [OrderStage.sorted] using e
    exact this ▸ List.mem_of_getElem? g
  have row' : order.val.map (fun i => (over OrderStage.sorted outs').val[i.val]?) = ss.map fun s => some (OrderStage.sorted s) := by
    have := congrArg (List.map (Option.map OrderStage.sorted)) row.row
    simp only [List.map_map] at this
    rw [show ss.map (fun s => some (OrderStage.sorted s)) = ss.map (Option.map OrderStage.sorted ∘ some) from rfl,← this]
    exact List.map_congr_left fun id _ => by simp [over]; rfl
  have fetch {k : Nat} {s : Step.Section} (f : ss[k]? = some s) : ∃ n, (order.val.map LoadBody.number)[k]? = some n ∧ outs'.val[n]? = some s := by
    have := congrArg (·[k]?) row.row
    simp only [List.getElem?_map,f,Option.map_some] at this
    obtain ⟨id,h,e⟩ := Option.map_eq_some_iff.mp this
    exact ⟨_,by rw [List.getElem?_map]; exact congrArg _ h,e⟩
  refine OrderNotes.ahead known (now := now) relro tests (over OrderStage.sorted outs') order.val (fun i s f => (good s (at_ f)).1) pairs row' ?_ loads.padded row
    loads.chosen fun s m name_ => ?_
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt a b
    obtain ⟨m,g,f⟩ := fetch (List.getElem?_eq_getElem hi)
    obtain ⟨n,g',f'⟩ := fetch (List.getElem?_eq_getElem hj)
    obtain ⟨s,h,k⟩ := back f
    obtain ⟨t,h',k'⟩ := back f'
    refine R.one m n s t (fun e => ?_) h h' (k.rank.symm.trans (rank_of_place a)) (k'.rank.symm.trans (rank_of_place b))
    subst e
    have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp g).1 row.once).mp (g.trans g'.symm)
    omega
  · obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨n,-,f⟩ := fetch f
    obtain ⟨t,h,kept⟩ := back f
    have := R.bss t (List.mem_of_getElem? h)
    rw [kept.same] at name_ ⊢
    exact this name_

#print axioms placed
end OrdinaryStage
