import LoadBody

/-! The default layout: every LOAD has pages of its own, and holds its
sections in memory and in the file. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Extracted SectionStep LoadStart LoadPlace LoadBody RelroRange
namespace LoadLayout
set_option linter.unusedSimpArgs false

abbrev Segment := bald_layout_placement.Segment

/-! ## The strictest alignment -/

theorem widest_exact (outsecs : Slice Section) (order : Slice Id) (ss : List Section) (o : Ordered outsecs order ss)
    (aligns : ∀ s ∈ ss, valid s.align.val) (first last : Std.Usize) (high : last.val < ss.length) :
    ∃ w, plain.widest outsecs order first last = ok w ∧ valid w.val ∧
      ∀ i s, first.val ≤ i → i ≤ last.val → ss[i]? = some s → s.align.val ≤ w.val := by
  have fits := o.fits
  simp only [plain.widest,plain.widest_loop]
  have goal := LoopRun.run
    (fun (a : Std.U64 × Std.Usize) => plain.widest_loop.body outsecs order last a.1 a.2) (last.val + 1)
    (fun n a => a.2.val = n ∧ valid a.1.val ∧ ∀ i s, first.val ≤ i → i < n → ss[i]? = some s → s.align.val ≤ a.1.val)
    (fun w => valid w.val ∧ ∀ i s, first.val ≤ i → i ≤ last.val → ss[i]? = some s → s.align.val ≤ w.val) ?_ first.val (1#u64,first)
    ⟨rfl,by show valid (1#u64 : Std.U64).val = true; decide,fun i _ a b => absurd b (by omega)⟩
  · exact goal
  rintro n ⟨w,k⟩ ⟨rfl,good,most⟩
  simp only at good most ⊢
  unfold plain.widest_loop.body
  by_cases more : k.val ≤ last.val
  swap
  · refine .inr ⟨w,by rw [ite_eq_right (by scalar_tac)],good,fun i s a b => most i s a (by omega)⟩
  rw [ite_eq_left (by scalar_tac)]
  obtain ⟨s,at_⟩ : ∃ s, ss[k.val]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨id,j,get,-,index,-,there⟩ := o.fetch k at_
  obtain ⟨k',u1,u2,u3⟩ := LoopRun.up k (by omega)
  have big : (core.cmp.impls.OrdU64.max w s.align).val = max w.val s.align.val := by
    simp only [core.cmp.impls.OrdU64.max]; split <;> scalar_tac
  left
  refine ⟨(core.cmp.impls.OrdU64.max w s.align,k'),
    by simp only [get,index,LoopRun.peek there,lift,u1,u2,bind_ok],by omega,u3,?_,?_⟩
  · simp only [big]
    rcases le_total w.val s.align.val with le|le
    · rw [max_eq_right le]; exact aligns s (List.mem_of_getElem? at_)
    · rw [max_eq_left le]; exact good
  · intro i t a b f
    simp only [big]
    by_cases e : i = k.val
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      exact le_max_right _ _
    · exact le_trans (most i t a (by omega) f) (le_max_left _ _)

/-! ## The extent of a LOAD -/

structure Closed (rules : plain.Rules) (widest : Nat) (w : plain.Within) (c c' : plain.Cursor) (g g' : Segment) : Prop where
  same : g' = { g with vaddr := w.address, paddr := w.address, offset := w.offset, filesz := g'.filesz, memsz := g'.memsz, align := g'.align }
  relro : c'.relro_start = c.relro_start ∧ c'.relro_end = c.relro_end
  file : c'.offset = c.offset ∧ w.offset.val + g'.filesz.val = c.offset.val
  memory : w.address.val + g'.memsz.val = c'.address.val ∧
    c'.address.val = if w.relro = true then Mir.up c.address.val rules.pages.relro.val else c.address.val
  align : (g'.align.val = widest ∧ w.address.val % widest = w.offset.val % widest) ∨
    g'.align = rules.pages.load ∧ w.address.val % widest ≠ w.offset.val % widest

theorem closed (g : Segment) (widest : Std.U64) (w : plain.Within) (c : plain.Cursor) (rules : plain.Rules) (fit : Fit rules)
    (hw : valid widest.val) (line : Line w c) (low : w.offset.val ≤ c.offset.val) :
    ∃ r g' c', plain.close g widest w c rules = ok (r,g',c') ∧ (r = .Ok () → Closed rules widest.val w c c' g g') := by
  obtain ⟨m,sub,wrap,skew⟩ := skewed widest hw
  obtain ⟨n,sub₁,wrap₁,nv⟩ := Straight.minus64 c.offset w.offset low
  have done_ (z : Std.U64) (le : c.address.val ≤ z.val)
      (is : z.val = if w.relro = true then Mir.up c.address.val rules.pages.relro.val else c.address.val) :
      ∃ k, z - w.address = ok k ∧ Std.U64.wrapping_sub z w.address = k ∧ ∀ a,
        ((a.val = widest.val ∧ w.address.val % widest.val = w.offset.val % widest.val) ∨ a = rules.pages.load ∧ w.address.val % widest.val ≠ w.offset.val % widest.val) →
        Closed rules widest.val w c { c with address := z } g
          { g with vaddr := w.address, paddr := w.address, offset := w.offset, filesz := n, memsz := k, align := a } := by
    have := line.1
    obtain ⟨k,sub₂,wrap₂,kv⟩ := Straight.minus64 z w.address (by omega)
    exact ⟨k,sub₂,wrap₂,fun a h => ⟨rfl,⟨rfl,rfl⟩,⟨rfl,by simp only; omega⟩,⟨by simp only; omega,is⟩,h⟩⟩
  have agree (h : core.num.U64.wrapping_sub w.address w.offset &&& m = 0#u64) :
      w.address.val % widest.val = w.offset.val % widest.val := by
    have := skew w.offset w.address
    rw [h] at this
    have min := (skew_min w.offset.val w.address.val widest.val (valid_pos hw)).2.1
    rw [← this] at min
    exact min.symm
  have differ (h : core.num.U64.wrapping_sub w.address w.offset &&& m ≠ 0#u64) : w.address.val % widest.val ≠ w.offset.val % widest.val := fun e => by
    have := skew w.offset w.address
    have least := (skew_min w.offset.val w.address.val widest.val (valid_pos hw)).2.2.2 w.offset.val (Nat.le_refl _) e.symm
    exact h (UScalar.eq_of_val_eq (by show _ = 0; omega))
  unfold plain.close
  cases run : w.relro with
  | true =>
    rcases alignUp rules.pages.relro c.address fit.relro with ⟨z,up₁,zv,_⟩|⟨up₁,_⟩
    · obtain ⟨k,sub₂,wrap₂,fin_⟩ := done_ z (by rw [zv]; exact (aligned _ _ (valid_pos fit.relro)).1) (by rw [run]; exact zv)
      simp only [run,ite_true,up₁,bind_ok,uncurry_apply_pair,okSome,branchOk,sub₁,wrap₁,sub₂,wrap₂,sub,wrap,lift,bald_arithmetic.Pow2Alignment.get]
      by_cases h : core.num.U64.wrapping_sub w.address w.offset &&& m = 0#u64
      · exact ⟨_,_,_,by rw [ite_eq_left h],fun _ => fin_ _ (.inl ⟨rfl,agree h⟩)⟩
      · exact ⟨_,_,_,by rw [ite_eq_right h],fun _ => fin_ _ (.inr ⟨rfl,differ h⟩)⟩
    · exact ⟨.Err .DoesNotFit,g,c,by simp only [run,ite_true,up₁,bind_ok,uncurry_apply_pair,okNone,branchErr,residual],by simp⟩
  | false =>
    obtain ⟨k,sub₂,wrap₂,fin_⟩ := done_ c.address le_rfl (by rw [run]; rfl)
    simp only [run,Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair,okSome,branchOk,sub₁,wrap₁,sub₂,wrap₂,sub,wrap,lift,bald_arithmetic.Pow2Alignment.get]
    by_cases h : core.num.U64.wrapping_sub w.address w.offset &&& m = 0#u64
    · exact ⟨_,_,_,by rw [ite_eq_left h],fun _ => fin_ _ (.inl ⟨rfl,agree h⟩)⟩
    · exact ⟨_,_,_,by rw [ite_eq_right h],fun _ => fin_ _ (.inr ⟨rfl,differ h⟩)⟩

/-- A LOAD holds its sections, and a loader can map it. -/
structure Mapped (rules : plain.Rules) (ss : List Section) (g g' : Segment) : Prop where
  same : g' = { g with vaddr := g'.vaddr, paddr := g'.vaddr, offset := g'.offset, filesz := g'.filesz, memsz := g'.memsz, align := g'.align }
  room : g'.filesz.val ≤ g'.memsz.val
  low : g'.vaddr.val + g'.memsz.val < bound
  page : g'.offset.val % rules.pages.load.val = g'.vaddr.val % rules.pages.load.val
  align : valid g'.align.val ∧ g'.offset.val % g'.align.val = g'.vaddr.val % g'.align.val
  memory : ∀ i s, g.first.val ≤ i → i ≤ g.last.val → ss[i]? = some s → overlay s = false →
    g'.vaddr.val ≤ s.addr.val ∧ fin s ≤ g'.vaddr.val + g'.memsz.val
  stored : ∀ i s, g.first.val ≤ i → i ≤ g.last.val → ss[i]? = some s → zero s = false →
    fin s ≤ g'.vaddr.val + g'.filesz.val ∧ pos s = g'.offset.val + (s.addr.val - g'.vaddr.val)
  /-- Its alignment covers its sections. Only the LOAD of the headers can start at a base that allows less. -/
  wide : ∀ i s, g.first.val ≤ i → i ≤ g.last.val → ss[i]? = some s → s.align.val ≤ g'.align.val ∨ g'.offset.val = 0 ∧ g'.vaddr.val ≠ 0
  /-- With separate loadable segments no LOAD starts inside a page. -/
  whole : rules.separate = .Loadable → g'.vaddr.val % rules.pages.load.val = 0
  /-- Zero-filled memory that only more of it follows lies past the file image. -/
  filled : ∀ i s, g.first.val ≤ i → i ≤ g.last.val → ss[i]? = some s → zero s = true → overlay s = false →
    (∀ j t, i < j → j ≤ g.last.val → ss[j]? = some t → zero t = true) → g'.vaddr.val + g'.filesz.val ≤ s.addr.val

theorem _root_.LoadBody.Spread.widen {grows ss ss' P a o b p a' o' b' p'} (x : Spread grows ss ss' P a o b p)
    (h : a' ≤ a ∧ b ≤ b') (k : o' ≤ o ∧ p ≤ p') : Spread grows ss ss' P a' o' b' p' :=
  ⟨x.length,x.rest,fun i s at_ f => by
    obtain ⟨s',there,m,u,v⟩ := x.each i s at_ f
    exact ⟨s',there,m,fun z => by have := u z; omega,fun z => by have := v z; omega⟩,x.ahead⟩

/-! ## One LOAD -/

/-- The positions of a LOAD's sections. -/
def Within (g : Segment) (i : Nat) : Prop := g.first.val ≤ i ∧ i < g.last.val + 1

/-- One LOAD and its sections have places between two cursors. -/
structure Loaded (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (lead : Bool) (g g' : Segment)
    (c c' : plain.Cursor) (ss ss' : List Section) : Prop where
  spread : Spread (grows rules order) ss ss' (Within g) c.address.val c.offset.val c'.address.val c'.offset.val
  shield : Shielded rules T ss ss' (Within g) c'.address.val false
  later : c.address.val ≤ c'.address.val ∧ c.offset.val ≤ c'.offset.val
  mapped : Mapped rules ss' g g'
  starts : ∃ w, Began (At rules T ss ss' (Within g)) w c c'
  quiet : Quiet rules T ss (Within g) c c'
  range : OneRun rules T order ss (Within g) → Ready rules T ss (Within g) c →
    Ranged rules T ss ss' (Within g) false c' ∧ (c.relro_start ≠ none → c'.relro_end = c.relro_end)
  ends : g'.vaddr.val + g'.memsz.val = c'.address.val ∧ g'.offset.val + g'.filesz.val = c'.offset.val
  /-- The LOAD ends with its last section, or at the end of that page if RELRO protects the section. -/
  tight : ∀ s s', ss[g.last.val]? = some s → ss'[g.last.val]? = some s' → lives s' →
    g'.vaddr.val + g'.memsz.val = if (rules.relro && (T s).relro) = true then Mir.up (fin s') rules.pages.relro.val else fin s'
  /-- Only the LOAD of the headers starts before the cursors. -/
  fresh : lead = false → Mir.up c.address.val rules.pages.load.val ≤ g'.vaddr.val ∧ c.offset.val ≤ g'.offset.val
  /-- The LOAD goes no further than the cost of its sections and a page at each end. -/
  reach : c'.address.val + spent rules T order ss g.first.val g.first.val ≤
    c.address.val + (rules.pages.load.val + rules.pages.relro.val) + spent rules T order ss g.first.val (g.last.val + 1)
  /-- What `Filled.hangs` says about its `.tbss` sections. -/
  hangs : ∀ h, Hung rules order ss (Within g) h → ∀ i s', Within g i → ss'[i]? = some s' → overlay s' = true →
    c.address.val ≤ s'.addr.val ∧ fin s' + upTo h g.first.val ≤ c'.address.val + upTo h (g.last.val + 1)
  strand : Follows ss' (Within g)

/-- Where the headers end, in memory and in the file. -/
structure Headers (rules : plain.Rules) (base : Std.U64) (c : plain.Cursor) : Prop where
  page : base.val % rules.pages.load.val = 0
  line : base.val ≤ c.address.val ∧ c.offset.val + base.val ≤ c.address.val

theorem carry (e : plain.Overflow) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
    (core.convert.FromSame plain.Overflow) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]

theorem fine {T E : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
theorem broken {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem found {T E : Type} (x : T) (e : E) : core.option.Option.ok_or (some x) e = ok (.Ok x) := rfl
theorem lost {T E : Type} (e : E) : core.option.Option.ok_or (none : Option T) e = ok (.Err e) := rfl

theorem loaded {F : Type} (inst : core.ops.function.Fn F Section plain.Traits) (f : F) (T : Section → plain.Traits)
    (tests : Tests inst f T) (outsecs : Slice Section) (order : Slice Id) (ss : List Section) (o : Ordered outsecs order ss)
    (rules : plain.Rules) (fit : Fit rules) (aligns : ∀ s ∈ ss, valid s.align.val) (g : Segment) (low : g.first.val ≤ g.last.val)
    (high : g.last.val < ss.length) (base : Std.U64) (previous : Option Std.U32) (c : plain.Cursor)
    (heads : previous = none → rules.apart = false → Headers rules base c) :
    ∃ r outsecs' g' c', plain.load inst outsecs order g (base,previous) c rules f = ok (r,outsecs',g',c') ∧
      (r = .Ok () → ∃ ss', Ordered outsecs' order ss' ∧ Others order outsecs outsecs' ∧
        Loaded rules T order (previous.isNone && !rules.apart) g g' c c' ss ss' ∧ (previous = none → rules.apart = false → g'.vaddr = base ∧ g'.offset.val = 0 ∧ c.offset.val ≤ g'.filesz.val)) := by
  have page := valid_pos fit.load
  obtain ⟨s,at_⟩ : ∃ s, ss[g.first.val]? = some s := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨id,j,get,-,index,-,there⟩ := o.fetch g.first at_
  obtain ⟨W,wide,hw,most⟩ := widest_exact outsecs order ss o aligns g.first g.last high
  obtain ⟨r,c₁,opened_,spec⟩ := opened c base previous g.flags s.align W rules (aligns s (List.mem_of_getElem? at_)) hw fit.load
    (most _ s le_rfl low at_)
  simp only [plain.load,get,index,LoopRun.peek there,wide,opened_,bind_ok,uncurry_apply_pair]
  cases r with
  | none =>
    exact ⟨.Err .Load,outsecs,g,c₁,by simp only [lost,broken,bind_ok,carry],by simp⟩
  | some vf =>
  obtain ⟨v,p⟩ := vf
  have start := spec v p rfl
  have facts : Line ⟨v,p,false,false,none⟩ c₁ ∧ p.val ≤ c₁.offset.val ∧ v.val % rules.pages.load.val = p.val % rules.pages.load.val ∧
      c.address.val ≤ c₁.address.val ∧ c.offset.val ≤ c₁.offset.val := by
    by_cases lead : previous = none ∧ rules.apart = false
    · obtain ⟨rfl,rfl,rfl⟩ := start.headers lead.1 lead.2
      have h := heads lead.1 lead.2
      have := h.line
      exact ⟨⟨this.1,by simpa using this.2⟩,by simp,by simpa using h.page,le_rfl,le_rfl⟩
    · obtain ⟨rfl,rfl,up_,off,-,line,-,-⟩ := start.fresh lead
      exact ⟨⟨le_rfl,by simp only; omega⟩,le_rfl,line,le_trans (aligned _ _ page).1 up_,off⟩
  obtain ⟨line,lowp,mod_,ca,co⟩ := facts
  obtain ⟨r,outs,w₂,c₂,run,spec₂⟩ := section_run inst f T tests outsecs order ss o rules fit aligns g.first g.last low high
    ⟨v,p,false,false,none⟩ c₁ line
  simp only [found,fine,bind_ok,run,uncurry_apply_pair]
  cases r with
  | Err e => exact ⟨.Err e,outs,g,c₂,by simp only [broken,bind_ok,carry],by simp⟩
  | Ok u =>
  obtain ⟨ss',o',others,state⟩ := spec₂ rfl
  have l₂ := state.line
  have g₂ := state.later
  simp only at l₂ g₂
  obtain ⟨r,g',c₃,shut,spec₃⟩ := closed g W w₂ c₂ rules fit hw l₂.2.2 (by rw [l₂.2.1]; omega)
  simp only [fine,shut,bind_ok,uncurry_apply_pair]
  cases r with
  | Err e => exact ⟨.Err .Load,outs,g',c₃,by simp only [core.result.Result.map_err,
      plain.load.closure.Insts.CoreOpsFunctionFnOnceTupleFailureOverflow.call_once,bind_ok,bind_tc_ok],by simp⟩
  | Ok u =>
  refine ⟨.Ok (),outs,g',c₃,by simp only [core.result.Result.map_err,bind_ok],fun _ => ⟨ss',o',others,?_,fun a b => ?_⟩⟩
  rotate_left
  · have h := start.headers a b
    have o : g'.offset.val = 0 := by rw [(spec₃ rfl).same]; show w₂.offset.val = 0; rw [l₂.2.1]; exact congrArg UScalar.val h.2.1
    have e := (spec₃ rfl).file.2
    have z : w₂.offset.val = 0 := by rw [l₂.2.1]; exact congrArg UScalar.val h.2.1
    refine ⟨by rw [(spec₃ rfl).same]; exact l₂.1.trans h.1,o,?_⟩
    omega
  have x := spec₃ rfl
  have va : g'.vaddr = v := by rw [x.same,← l₂.1]
  have fa : g'.offset = p := by rw [x.same,← l₂.2.1]
  have grown : c₂.address.val ≤ c₃.address.val := by
    rw [x.memory.2]
    split
    · exact (aligned _ _ (valid_pos fit.relro)).1
    · exact le_rfl
  have mem := x.memory.1
  have file := x.file
  have own := l₂.2.2
  unfold Line at own
  rw [l₂.1] at mem own
  rw [l₂.2.1] at file own
  have foff := file.1
  have small : c₃.address.val < bound := by have := c₃.address.hBounds; simpa [bound] using this
  have co₃ : c₃.offset.val = c₂.offset.val := congrArg _ file.1
  have onPage : p.val % rules.pages.load.val = v.val % rules.pages.load.val := mod_.symm
  have back {i t} (h : Within g i) (k : ss'[i]? = some t) := state.spread.back h k
  refine ⟨state.spread.widen ⟨ca,grown⟩ ⟨co,by omega⟩,⟨?_,state.shield.pages⟩,⟨by omega,by omega⟩,?_,⟨w₂,?_⟩,fun h k => state.quiet (by simp) (start.relro.1.trans h) (x.relro.1.symm.trans k),?_,?_,?_,?_,?_,fun h all_ i t p f own => ?_,(state.strand rfl).follows⟩
  · intro _ i a b h q r z
    cases on : w₂.relro with
    | false => exact le_trans (state.shield.shut on i a b h q r z) grown
    | true =>
      obtain ⟨a',q',m,u,-⟩ := back h r
      obtain rfl := Option.some.inj (q.symm.trans q')
      rw [x.memory.2,on]
      exact up_mono (valid_pos fit.relro) (u (by rw [m.kinds.1]; exact z.1)).2
  · refine ⟨?_,by omega,by rw [va]; omega,by rw [va,fa]; exact onPage,?_,?_,?_,fun i t a b h => ?_,?_,?_⟩
    · rw [x.same]
    · rw [va,fa]
      rcases x.align with ⟨a,b⟩|⟨a,-⟩
      · rw [l₂.1,l₂.2.1] at b
        rw [a]; exact ⟨hw,b.symm⟩
      · rw [a]; exact ⟨fit.load,onPage⟩
    · intro i t a b h z
      obtain ⟨-,-,-,u,-⟩ := back ⟨a,by omega⟩ h
      have := u z
      have := line.1
      simp only at this
      rw [va]; omega
    · intro i t a b h z
      obtain ⟨-,-,-,u,v'⟩ := back ⟨a,by omega⟩ h
      have := u (by simp [overlay,z])
      have := v' z
      have on := state.imaged.stored i t ⟨a,by omega⟩ h z
      have := line.1
      simp only at this on
      rw [va,fa]
      unfold fin at *
      omega
    · obtain ⟨t₀,q,m,-⟩ := back ⟨a,by omega⟩ h
      have least := most i t₀ a b q
      rw [m.kinds.2.2]
      rcases x.align with ⟨e,-⟩|⟨-,no⟩
      · rw [e]; exact .inl least
      rw [l₂.1,l₂.2.1] at no
      right
      rw [va,fa]
      by_cases lead : previous = none ∧ rules.apart = false
      · obtain ⟨-,z,-⟩ := start.headers lead.1 lead.2
        have z : p.val = 0 := by rw [z]; rfl
        exact ⟨z,fun e => no (by rw [z,e])⟩
      · exfalso
        by_cases far : rules.pages.load.val < W.val
        · exact no ((start.fresh lead).2.2.2.2.2.2.1 far)
        · have on := nests hw fit.load (by omega)
          have := congrArg (· % W.val) onPage
          simp only [Nat.mod_mod_of_dvd _ on] at this
          exact no this.symm
    · intro sep
      rw [va]
      by_cases lead : previous = none ∧ rules.apart = false
      · rw [(start.headers lead.1 lead.2).1]; exact (heads lead.1 lead.2).page
      · exact (start.fresh lead).2.2.2.2.2.2.2 sep
    · intro i t a b h z y all_
      have := state.imaged.filled i t ⟨a,by omega⟩ h z y fun j t q k => all_ j t k (by have := q.2; omega)
      simp only at this
      rw [va]; omega
  · have b := state.starts (by simp)
    have from_ := start.relro.1
    exact ⟨fun a h => by rw [x.relro.1]; exact b.kept a (from_.trans h),
      fun h a k => b.fresh (from_.trans h) a (x.relro.1.symm.trans k),fun h => by rw [x.relro.1]; exact b.runs h⟩
  · intro one ready
    have same₁ := start.relro
    have ready₁ : Ready rules T ss (Within g) c₁ := by
      refine ⟨fun h => ?_,fun h => ready.over (by rw [← same₁.1]; exact h),fun a h => by rw [same₁.2]; exact ready.low a (same₁.1.symm.trans h)⟩
      have := ready.ending (by rw [← same₁.1]; exact h)
      simp only [Bool.false_eq_true,ite_false] at this ⊢
      rw [same₁.2]; exact le_trans this ca
    have going := state.range rfl one ready₁
    refine ⟨going.close x.relro.1 x.relro.2 x.memory.2,fun h => ?_⟩
    rw [x.relro.2,(going.over (by rw [same₁.1]; exact h)).2.1,same₁.2]
  · rw [va,fa]; omega
  · intro s s' f f' live
    obtain ⟨a,b⟩ := state.ends g.last.val s s' low rfl f f' live.1
    rw [va,mem,x.memory.2,a,b live.2]
  · intro no
    have far := start.fresh (by rintro ⟨rfl,b⟩; simp [b] at no)
    rw [va,fa]
    exact ⟨far.2.2.1,far.2.2.2.1⟩
  · have shut_ : c₃.address.val ≤ c₂.address.val + rules.pages.relro.val := by
      rw [x.memory.2]
      split
      · exact (skew_min _ 0 _ (valid_pos fit.relro)).2.2.1.le
      · omega
    obtain ⟨z,le,near⟩ : ∃ z ≤ c.address.val + rules.pages.load.val, c₁.address.val ≤ Mir.up z s.align.val := by
      by_cases lead : previous = none ∧ rules.apart = false
      · obtain ⟨-,-,rfl⟩ := start.headers lead.1 lead.2
        exact ⟨_,Nat.le_add_right ..,(aligned _ _ (valid_pos (aligns s (List.mem_of_getElem? at_)))).1⟩
      · obtain ⟨z,le,is⟩ := start.near lead
        exact ⟨z,le,by rw [← (start.fresh lead).1,is]⟩
    have := state.reach rfl (by omega) z s at_ near
    omega
  · have := (state.hangs rfl h all_).2 i t p.1 p.2 f own
    omega

/-! ## All LOADs -/

/-- A position whose section belongs to one of the first `n` LOADs. -/
def Covered (gs : List Segment) (n i : Nat) : Prop := ∃ k g, k < n ∧ gs[k]? = some g ∧ Within g i

/-- What RELRO protects lies in one LOAD, or at least nothing that it protects as a whole comes in a later one. -/
def OneLoad (rules : plain.Rules) (T : Section → plain.Traits) (gs : List Segment) (ss : List Section) : Prop :=
  ∀ (m n : Nat) g h i j s t, m < n → gs[m]? = some g → gs[n]? = some h → Within g i → Within h j → ss[i]? = some s → ss[j]? = some t →
    Guarded rules (T s) → ¬shielded rules T t

/-- The RELRO range `(x,e)` lies in one of the first `n` LOADs, and starts with a section there. -/
def Homed (rules : plain.Rules) (T : Section → plain.Traits) (n : Nat) (gs gs' : List Segment) (ss ss' : List Section) (x e : Nat) : Prop :=
  ∃ (k : Nat) (g g' : Segment) (i : Nat) (s s' : Section), k < n ∧ gs[k]? = some g ∧ gs'[k]? = some g' ∧ Within g i ∧ ss[i]? = some s ∧ ss'[i]? = some s' ∧
    lives s' ∧ s'.addr.val = x ∧ Guarded rules (T s) ∧ Mir.up e rules.pages.relro.val ≤ g'.vaddr.val + g'.memsz.val

/-- The first `n` LOADs have places. -/
structure Laid (rules : plain.Rules) (T : Section → plain.Traits) (order : Slice Id) (n : Nat) (gs gs' : List Segment)
    (c c' : plain.Cursor) (ss ss' : List Section) : Prop where
  spread : Spread (grows rules order) ss ss' (Covered gs n) c.address.val c.offset.val c'.address.val c'.offset.val
  shield : Shielded rules T ss ss' (Covered gs n) c'.address.val false
  later : c.address.val ≤ c'.address.val ∧ c.offset.val ≤ c'.offset.val
  starts : ∃ w, Began (At rules T ss ss' (Covered gs n)) w c c'
  quiet : Quiet rules T ss (Covered gs n) c c'
  range : c.relro_start = none → OneRun rules T order ss (Covered gs n) → OneLoad rules T gs ss → Ranged rules T ss ss' (Covered gs n) false c'
  length : gs'.length = gs.length
  /-- RELRO protects memory of one LOAD. -/
  home : c.relro_start = none → OneRun rules T order ss (Covered gs n) → OneLoad rules T gs ss → ∀ x, c'.relro_start = some x →
    Homed rules T n gs gs' ss ss' x.val c'.relro_end.val
  rest : ∀ k, n ≤ k → gs'[k]? = gs[k]?
  mapped : ∀ k g g', k < n → gs[k]? = some g → gs'[k]? = some g' → Mapped rules ss' g g' ∧
    g'.vaddr.val + g'.memsz.val ≤ c'.address.val ∧ g'.offset.val + g'.filesz.val ≤ c'.offset.val
  /-- What `Loaded.reach` says about all of them. -/
  reach : ∀ m, (∀ k g, k < n → gs[k]? = some g → g.last.val < m) →
    c'.address.val ≤ c.address.val + n * (rules.pages.load.val + rules.pages.relro.val) + spent rules T order ss 0 m
  /-- What `Loaded.hangs` says about all of them. -/
  hangs : ∀ h, Hung rules order ss (Covered gs n) h → ∀ m, (∀ k g, k < n → gs[k]? = some g → g.last.val < m) →
    ∀ i s', Covered gs n i → ss'[i]? = some s' → overlay s' = true → c.address.val ≤ s'.addr.val ∧ fin s' ≤ c'.address.val + upTo h m
  /-- LOADs share neither pages nor bytes of the file. -/
  order : ∀ j k g h, j < k → k < n → gs'[j]? = some g → gs'[k]? = some h →
    Mir.up (g.vaddr.val + g.memsz.val) rules.pages.load.val ≤ h.vaddr.val ∧ g.offset.val + g.filesz.val ≤ h.offset.val
  /-- Headers with a LOAD of their own keep their pages. -/
  heads : rules.apart = true → ∀ k g, k < n → gs'[k]? = some g →
    Mir.up c.address.val rules.pages.load.val ≤ g.vaddr.val ∧ c.offset.val ≤ g.offset.val
  /-- What `Loaded.tight` says about each LOAD. -/
  tight : ∀ k g g' s s', k < n → gs[k]? = some g → gs'[k]? = some g' → g.first.val ≤ g.last.val → ss[g.last.val]? = some s →
    ss'[g.last.val]? = some s' → lives s' →
    g'.vaddr.val + g'.memsz.val = if (rules.relro && (T s).relro) = true then Mir.up (fin s') rules.pages.relro.val else fin s'
  /-- The `.tbss` sections of a LOAD come behind each other, and behind what comes before the first one. -/
  strand : ∀ k g, k < n → gs[k]? = some g → Follows ss' (Within g)

theorem Mapped.keep {rules ss ss' g g'} (m : Mapped rules ss g g') (h : ∀ i, Within g i → ss'[i]? = ss[i]?) :
    Mapped rules ss' g g' :=
  ⟨m.same,m.room,m.low,m.page,m.align,fun i s a b f => m.memory i s a b (by rw [← h i ⟨a,by omega⟩]; exact f),
    fun i s a b f => m.stored i s a b (by rw [← h i ⟨a,by omega⟩]; exact f),
    fun i s a b f => m.wide i s a b (by rw [← h i ⟨a,by omega⟩]; exact f),m.whole,
    fun i s a b f z o all_ => m.filled i s a b (by rw [← h i ⟨a,by omega⟩]; exact f) z o fun j t p q k =>
      all_ j t p q (by rw [h j ⟨by omega,by omega⟩]; exact k)⟩

theorem Laid.next {rules T order gs gs' c c₁ c₂ ss ss₁ ss₂} {n : Nat} {g g' : Segment} (fit : Fit rules)
    (x : Laid rules T order n gs gs' c c₁ ss ss₁) (at_ : gs[n]? = some g)
    (before : ∀ k h i j, k < n → gs[k]? = some h → Within h i → Within g j → i < j)
    (below : ∀ k h, k < n → gs[k]? = some h → h.last.val < g.first.val) (some_ : g.first.val ≤ g.last.val)
    (y : Loaded rules T order (n == 0 && !rules.apart) g g' c₁ c₂ ss₁ ss₂) :
    Laid rules T order (n + 1) gs (gs'.set n g') c c₂ ss ss₂ := by
  have early i j (h : Covered gs n i) (k : Within g j) : i < j := by
    obtain ⟨a,b,lt,at₂,in_⟩ := h
    exact before a b i j lt at₂ in_ k
  have split i : Covered gs (n + 1) i ↔ (Covered gs n i ∨ Within g i) := by
    constructor
    · rintro ⟨k,h,lt,f,z⟩
      by_cases e : k = n
      · subst e; obtain rfl := Option.some.inj (at_.symm.trans f); exact .inr z
      · exact .inl ⟨k,h,by omega,f,z⟩
    · rintro (⟨k,h,lt,f,z⟩|z)
      · exact ⟨k,h,by omega,f,z⟩
      · exact ⟨n,g,by omega,at_,z⟩
  have there : n < gs'.length := by rw [x.length]; exact (List.getElem?_eq_some_iff.mp at_).1
  have new : (gs'.set n g')[n]? = some g' := List.getElem?_set_self there
  have old k (h : k ≠ n) : (gs'.set n g')[k]? = gs'[k]? := List.getElem?_set_ne (Ne.symm h)
  have kept i (h : Covered gs n i) : ss₂[i]? = ss₁[i]? := y.spread.rest i fun w => absurd (early i i h w) (lt_irrefl _)
  have fresh i (h : Within g i) : ss₁[i]? = ss[i]? := x.spread.rest i fun w => absurd (early i i w h) (lt_irrefl _)
  have a₁ := x.later
  have a₂ := y.later
  have over_ (none_ : c.relro_start = none) (one : OneRun rules T order ss (Covered gs (n + 1))) (load : OneLoad rules T gs ss) :
      Ranged rules T ss ss₂ (Covered gs (n + 1)) false c₂ ∧ Ranged rules T ss₁ ss₂ (Within g) false c₂ ∧
        (c₁.relro_start ≠ none → c₂.relro_end = c₁.relro_end) := by
    have r₁ := x.range none_ (one.mono fun i h => (split i).mpr (.inl h)) load
    obtain ⟨w,b⟩ := y.starts
    have one₂ := one.mono fun i h => (split i).mpr (.inr h)
    obtain ⟨r₂,over⟩ := y.range ⟨fun i k j s u t p q r le lt f h f' => one₂.run i k j s u t p q r le lt ((fresh i p).symm.trans f) ((fresh k q).symm.trans h)
        ((fresh j r).symm.trans f'),fun i s p f => one₂.kinds i s p ((fresh i p).symm.trans f)⟩ ⟨r₁.ending,fun h j t q f mark => by
      obtain ⟨_,a⟩ := x.starts
      obtain ⟨z,is⟩ := Option.ne_none_iff_exists'.mp h
      obtain ⟨-,⟨i,s,⟨m,g₀,lt,f₀,p⟩,fi,-,guard,-⟩,-,-⟩ := a.fresh none_ z is
      exact load m n g₀ g i j s t lt f₀ at_ p q fi ((fresh j q).symm.trans f) guard mark,r₁.low⟩
    exact ⟨r₁.join r₂ split kept fresh x.spread (Nat.le_refl _) y.spread over b,r₂,over⟩
  refine ⟨(x.spread.join y.spread early ⟨a₁.1,le_rfl,a₂.1⟩ ⟨a₁.2,le_rfl,a₂.2⟩).cast split,⟨?_,?_⟩,
    ⟨by omega,by omega⟩,?_,?_,?_,by simp [x.length],fun none_ one load z is => ?_,fun k h => by rw [old k (by omega)]; exact x.rest k (by omega),?_,?_,?_,?_,?_,?_,fun k h lt f => ?_⟩
  · intro _ i s s' h f f' z
    rcases (split i).mp h with h|h
    · rw [kept i h] at f'
      exact le_trans (x.shield.shut rfl i s s' h f f' z) a₂.1
    · exact y.shield.shut rfl i s s' h ((fresh i h).trans f) f' z
  · intro i j s s' t t' h k lt f f' q q' z z'
    rcases (split i).mp h with h|h <;> rcases (split j).mp k with k|k
    · rw [kept i h] at f'
      rw [kept j k] at q'
      exact x.shield.pages i j s s' t t' h k lt f f' q q' z z'
    · rw [kept i h] at f'
      have := x.shield.shut rfl i s s' h f f' z
      obtain ⟨t₀,q₀,m,u,-⟩ := y.spread.back k q'
      rw [fresh j k] at q₀
      obtain rfl := Option.some.inj (q.symm.trans q₀)
      have := (u (by rw [m.kinds.1]; exact z'.1)).1
      exact ⟨0,Nat.zero_le _,.inl rfl,by omega⟩
    · exact absurd (early j i k h) (by omega)
    · exact y.shield.pages i j s s' t t' h k lt ((fresh i h).trans f) f' ((fresh j k).trans q) q' z z'
  · obtain ⟨_,a⟩ := x.starts
    obtain ⟨w,b⟩ := y.starts
    refine ⟨w,a.join b (fun s h _ => h.left split early kept) fun h m s z => At.right ?_ split (x.quiet h m)⟩
    obtain ⟨i,s₀,p,f,f',g,all_⟩ := z
    exact ⟨i,s₀,p,(fresh i p).symm.trans f,f',g,fun j t q lt k => all_ j t q lt ((fresh j q).trans k)⟩
  · obtain ⟨_,b⟩ := y.starts
    exact x.quiet.join (fun h m j t q f => y.quiet h m j t q ((fresh j q).trans f)) b fun i => (split i).mp
  · intro none_ one load
    exact (over_ none_ one load).1
  · obtain ⟨-,r₂,over⟩ := over_ none_ one load
    obtain ⟨_,b⟩ := y.starts
    cases h : c₁.relro_start with
    | none =>
      obtain ⟨s',⟨i,s,p,f,f',guard,-⟩,live,e⟩ := b.fresh h z is
      refine ⟨n,g,g',i,s,s',by omega,at_,new,p,(fresh i p).symm.trans f,f',live,(congrArg UScalar.val e).symm,guard,?_⟩
      have far := r₂.ending (by rw [is]; simp)
      simp only [Bool.false_eq_true,ite_false] at far
      rw [y.ends.1]; exact far
    | some w =>
      have same : c₂.relro_start = some w := b.kept w h
      obtain rfl := Option.some.inj (is.symm.trans same)
      obtain ⟨k,g₀,g₀',i,s,s',lt,f₀,f₀',p,f,f',rest⟩ := x.home none_ (one.mono fun i h => (split i).mpr (.inl h)) load z h
      rw [over (by rw [h]; simp)]
      exact ⟨k,g₀,g₀',i,s,s',by omega,f₀,by rw [old k (by omega)]; exact f₀',p,f,by rw [kept i ⟨k,g₀,lt,f₀,p⟩]; exact f',rest⟩
  · intro k h h' lt f f'
    by_cases e : k = n
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      obtain rfl := Option.some.inj (new.symm.trans f')
      exact ⟨y.mapped,y.ends.1.le,y.ends.2.le⟩
    · rw [old k e] at f'
      obtain ⟨m,p,q⟩ := x.mapped k h h' (by omega) f f'
      exact ⟨m.keep fun i w => kept i ⟨k,h,by omega,f,w⟩,by omega,by omega⟩
  · intro m high
    have a := x.reach g.first.val below
    have b := y.reach
    have d := spent_between (rules := rules) (T := T) (order := order) (ss := ss) (ss₁ := ss₁) (low := 0) (low₁ := g.first.val)
      (show g.first.val ≤ g.last.val + 1 by omega) fun i p q =>
        cost_le (Nat.zero_le _) (fun j u v => fresh j ⟨u,by omega⟩) p
    have e := spent_mono rules T order ss 0 (show g.last.val + 1 ≤ m from high n g (by omega) at_)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  · intro h all_ m high i t p f own
    rcases (split i).mp p with p|p
    · rw [kept i p] at f
      have := x.hangs h (fun j s q => all_ j s ((split j).mpr (.inl q))) m (fun k g lt => high k g (by omega)) i t p f own
      omega
    · have := y.hangs h (fun j s q e => all_ j s ((split j).mpr (.inr q)) ((fresh j q).symm.trans e)) i t p f own
      have := upTo_mono h (show g.last.val + 1 ≤ m from high n g (by omega) at_)
      omega
  · intro j k h h' lt most f f'
    rw [old j (by omega)] at f
    by_cases e : k = n
    · subst e
      obtain rfl := Option.some.inj (new.symm.trans f')
      obtain ⟨h₀,f₀⟩ : ∃ h₀, gs[j]? = some h₀ := ⟨_,List.getElem?_eq_getElem (by
        rw [← x.length]; exact (List.getElem?_eq_some_iff.mp f).1)⟩
      obtain ⟨-,p,q⟩ := x.mapped j h₀ h (by omega) f₀ f
      have far := y.fresh (by have : k ≠ 0 := by omega
                              simp [this])
      exact ⟨le_trans (up_mono (valid_pos fit.load) p) far.1,le_trans q far.2⟩
    · rw [old k e] at f'
      exact x.order j k h h' lt (by omega) f f'
  · intro own k h lt f
    by_cases e : k = n
    · subst e
      obtain rfl := Option.some.inj (new.symm.trans f)
      have far := y.fresh (by simp [own])
      exact ⟨le_trans (up_mono (valid_pos fit.load) a₁.1) far.1,le_trans a₁.2 far.2⟩
    · rw [old k e] at f
      exact x.heads own k h (by omega) f
  · intro k h h' s s' lt f f' le q q' live
    by_cases e : k = n
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      obtain rfl := Option.some.inj (new.symm.trans f')
      exact y.tight s s' ((fresh _ ⟨le,by omega⟩).trans q) q' live
    · rw [old k e] at f'
      rw [kept _ ⟨k,h,by omega,f,le,by omega⟩] at q'
      exact x.tight k h h' s s' (by omega) f f' le q q' live
  · by_cases e : k = n
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      exact y.strand
    · have same i (p : Within h i) : ss₂[i]? = ss₁[i]? := kept i ⟨k,h,by omega,f,p⟩
      intro i j s t p q lt f₁ f₂ own a
      exact x.strand k h (by omega) f i j s t p q lt ((same i p).symm.trans f₁) ((same j q).symm.trans f₂) own
        (a.imp id fun a m u r lt g => a m u r lt ((same m r).trans g))

/-- Every LOAD and its sections get places, or the caller learns what does
not fit. LOADs come in the order of their sections. -/
theorem laid {F : Type} (inst : core.ops.function.Fn F Section plain.Traits) (f : F) (T : Section → plain.Traits)
    (tests : Tests inst f T) (outsecs : Slice Section) (order : Slice Id) (ss : List Section) (o : Ordered outsecs order ss)
    (rules : plain.Rules) (fit : Fit rules) (aligns : ∀ s ∈ ss, valid s.align.val) (segments : Slice Segment)
    (each : ∀ g ∈ segments.val, g.first.val ≤ g.last.val ∧ g.last.val < ss.length)
    (sorted : segments.val.Pairwise fun a b => a.last.val < b.first.val) (base : Std.U64) (c : plain.Cursor)
    (heads : rules.apart = false → Headers rules base c) :
    ∃ r outsecs' segments' c', plain.layout inst outsecs order segments base c rules f = ok (r,outsecs',segments',c') ∧
      (r = .Ok () → ∃ ss', Ordered outsecs' order ss' ∧ Others order outsecs outsecs' ∧
        Laid rules T order segments.val.length segments.val segments'.val c c' ss ss' ∧
        (rules.apart = false → ∀ g, segments'.val[0]? = some g → 0 < segments.val.length → g.vaddr = base ∧ g.offset.val = 0 ∧ c.offset.val ≤ g.filesz.val)) := by
  have fits := segments.property
  simp only [plain.layout,plain.layout_loop]
  have goal := LoopRun.run
    (fun (a : Slice Section × Slice Segment × plain.Cursor × Option Std.U32 × Std.Usize) =>
      plain.layout_loop.body inst order base rules f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) segments.val.length
    (fun n a => a.2.2.2.2.val = n ∧ n ≤ segments.val.length ∧ a.2.2.2.1.isNone = (n == 0) ∧ (n = 0 → a.2.2.1 = c) ∧
      ∃ ss', Ordered a.1 order ss' ∧ Others order outsecs a.1 ∧
        Laid rules T order n segments.val a.2.1.val c a.2.2.1 ss ss' ∧
        (rules.apart = false → ∀ g, a.2.1.val[0]? = some g → 0 < n → g.vaddr = base ∧ g.offset.val = 0 ∧ c.offset.val ≤ g.filesz.val))
    (fun b => b.1 = .Ok () → ∃ ss', Ordered b.2.1 order ss' ∧ Others order outsecs b.2.1 ∧
      Laid rules T order segments.val.length segments.val b.2.2.1.val c b.2.2.2 ss ss' ∧
        (rules.apart = false → ∀ g, b.2.2.1.val[0]? = some g → 0 < segments.val.length → g.vaddr = base ∧ g.offset.val = 0 ∧ c.offset.val ≤ g.filesz.val)) ?_ 0 (outsecs,segments,c,none,0#usize)
    ⟨rfl,Nat.zero_le _,rfl,fun _ => rfl,ss,o,⟨rfl,fun _ _ => rfl⟩,⟨
      Spread.none _ _ _ (fun i h => by obtain ⟨_,_,lt,_⟩ := h; omega) _ _ _ _,
      ⟨fun _ i _ _ h => by obtain ⟨_,_,lt,_⟩ := h; omega,fun i _ _ _ _ _ h => by obtain ⟨_,_,lt,_⟩ := h; omega⟩,
      ⟨le_rfl,le_rfl⟩,⟨⟨0#u64,0#u64,false,false,none⟩,fun _ h => h,fun h a k => absurd (h.symm.trans k) (by simp),by simp⟩,
      fun _ _ _ _ h => by obtain ⟨_,_,lt,_⟩ := h; omega,fun e _ _ => .empty (fun i h => by obtain ⟨_,_,lt,_⟩ := h; omega) (fun h => absurd e h) (fun a h => absurd (e.symm.trans h) (by simp)),rfl,fun e _ _ _ k => absurd (e.symm.trans k) (by simp),fun _ _ => rfl,fun k _ _ lt => absurd lt (by omega),fun _ _ => by simp only [Nat.zero_mul,Nat.add_zero]; exact Nat.le_add_right ..,fun _ _ _ _ _ _ h => by obtain ⟨_,_,lt,_⟩ := h; omega,fun _ k _ _ _ lt => absurd lt (by omega),
        fun _ k _ lt => absurd lt (by omega),fun k _ _ _ _ lt => absurd lt (by omega),fun k _ lt => absurd lt (by omega)⟩,fun _ _ _ lt => absurd lt (by omega)⟩
  · obtain ⟨⟨r,x,y,z⟩,run,q⟩ := goal
    exact ⟨r,x,y,z,run,q⟩
  rintro n ⟨outs,segs,c₁,previous,k⟩ ⟨rfl,le,first_,same,ss',o',others,state,first_at⟩
  simp only at le first_ same o' others state first_at ⊢
  have len : (Slice.len segs).val = segments.val.length := by simpa using state.length
  unfold plain.layout_loop.body
  by_cases more : k.val < segments.val.length
  swap
  · refine .inr ⟨(.Ok (),outs,segs,c₁),?_,fun _ => ⟨ss',o',others,?_,fun a g f lt => first_at a g f (by omega)⟩⟩
    · simp only []
      rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)]
    · have : k.val = segments.val.length := by omega
      rw [← this]; exact state
  obtain ⟨g,at_⟩ : ∃ g, segments.val[k.val]? = some g := ⟨_,List.getElem?_eq_getElem more⟩
  have here := (state.rest k.val le_rfl).trans at_
  obtain ⟨low,high⟩ := each g (List.mem_of_getElem? at_)
  have aligned_ : ∀ s ∈ ss', valid s.align.val := by
    intro s mem
    obtain ⟨i,f⟩ := List.mem_iff_getElem?.mp mem
    by_cases h : Covered segments.val k.val i
    · obtain ⟨s₀,f₀,m,-⟩ := state.spread.back h f
      rw [m.kinds.2.2]; exact aligns _ (List.mem_of_getElem? f₀)
    · rw [state.spread.rest i h] at f
      exact aligns _ (List.mem_of_getElem? f)
  obtain ⟨r,outs',g',c₂,run,spec⟩ := loaded inst f T tests outs order ss' o' rules fit aligned_ g low
    (by rw [state.spread.length]; exact high) base previous c₁ (fun e a => by
      rw [same (by rw [e] at first_; simpa using first_.symm)]; exact heads a)
  have lt : k < Slice.len segs := by rw [UScalar.lt_equiv,len]; exact more
  simp only [lt,ite_true,LoopRun.slot here,run,bind_ok,uncurry_apply_pair]
  cases r with
  | Err e => exact .inr ⟨(.Err e,outs',segs.set k g',c₂),by simp only [broken,bind_ok,carry],by simp⟩
  | Ok u =>
    left
    obtain ⟨ss₂,o₂,others₂,y,based⟩ := spec rfl
    rw [first_] at y
    obtain ⟨k',u1,u2,u3⟩ := LoopRun.up k (by omega)
    refine ⟨(outs',segs.set k g',c₂,some g'.flags,k'),by simp only [fine,bind_ok,u1,u2,lift],more,u3,by omega,by simp,
      by omega,ss₂,o₂,others.trans others₂,?_,fun a h f _ => ?_⟩
    rotate_left
    · have f : (segs.val.set k.val g')[0]? = some h := by simpa using f
      by_cases z : k.val = 0
      · rw [z,List.getElem?_set_self (by have := state.length; omega)] at f
        rw [← Option.some.inj f]
        have b := based (by simpa [z] using first_) a
        rwa [same z] at b
      · rw [List.getElem?_set_ne z] at f
        exact first_at a h f (by omega)
    have := state.next fit at_ (fun j h a b lt f p q => by
      have := List.pairwise_iff_getElem.mp sorted j k.val (List.getElem?_eq_some_iff.mp f).1 more lt
      rw [(List.getElem?_eq_some_iff.mp f).2,(List.getElem?_eq_some_iff.mp at_).2] at this
      have := p.2; have := q.1; omega) (fun j h lt f => by
      have := List.pairwise_iff_getElem.mp sorted j k.val (List.getElem?_eq_some_iff.mp f).1 more lt
      rw [(List.getElem?_eq_some_iff.mp f).2,(List.getElem?_eq_some_iff.mp at_).2] at this
      exact this) low y
    simpa using this

#print axioms laid

end LoadLayout
