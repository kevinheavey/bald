import LayoutRelro
import ThreadOrder
import DefaultStage
import DefaultOrder
import RankFits
import LoadCosts
import OrdinaryOptions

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
  /-- The merge joins sections of one name. -/
  one : ∀ (i j : Nat) s t, i ≠ j → outs.val[i]? = some s → outs.val[j]? = some t → bytes s.name = str ".got.plt" → bytes t.name ≠ str ".got.plt"
  /-- On x86-64 these are code. -/
  stubs : ∀ s ∈ outs.val, bytes s.name ∈ RelroNames.plts → s.flags.val.testBit 0 = false
  bss : ∀ s ∈ outs.val, bytes s.name = str ".bss" → s.flags.val.testBit 10 = false
  now_ : o.now = now
  grouping : r.inserted = false ∧ r.rosegment = true
  pages : valid (UScalar.val (ty := .U64) o.pages.load) ∧ valid (UScalar.val (ty := .U64) o.pages.relro) ∧ valid o.word.val
  small : 4096 ∣ UScalar.val (ty := .U64) o.pages.load

/-- Behind protected zeros that aren't in the file, RELRO protects only more of these, and it protects no header of a lazy GOT. A link has a lazy GOT only if RELRO leaves its slots out. -/
structure Plain (o : bald_layout_default_addresses.Options) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (ss : List Step.Section) : Prop where
  stored : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → loaded t → (T s).relro = true → LoadPlace.zero s = true → LoadPlace.overlay s = false →
    (T t).relro = true → ∀ (k : Nat) u, i < k → k ≤ j → ss[k]? = some u → LoadPlace.zero u = true ∧ LoadPlace.overlay u = false
  lazy_ : ∀ s ∈ ss, (T s).relro = true → (T s).lazy = true → o.lazy.val = 0

/-- The thread-local sections are writable data with contents, and memory ends far enough below the top. -/
structure Threaded (outs : Slice Step.Section) (ss : List Step.Section) (top : Nat) : Prop where
  kind : ∀ s ∈ outs.val, s.flags.val.testBit 10 → s.flags.val.testBit 1 ∧ s.flags.val.testBit 0 ∧ 0 < s.size.val
  /-- Their bytes come from inputs. Without one, Bald writes no PT_TLS, like GNU ld. -/
  filled : ∀ s ∈ outs.val, s.flags.val.testBit 10 → (TlsStage.view (staged s)).inputs = true ∨ s.sh_type.val = 8
  room : ∀ s ∈ ss, ThreadStage.local_ s → top + s.align.val ≤ 2^47

/-- A loaded section with code that a program can't write. -/
def Coded (s : Step.Section) : Prop := loaded s ∧ s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 ≠ 0#u64

/-- The order of the sections of an ordinary link. -/
structure Row (now : Bool) (ss : List Step.Section) : Prop where
  usual : Usual ss
  ordinary : ∀ s ∈ ss, RankFits.Ordinary now s
  /-- The code is one run. -/
  code : ∀ (i k j : Nat) s u t, i < k → k < j → ss[i]? = some s → ss[k]? = some u → ss[j]? = some t → Coded s → Coded t → Coded u
  /-- After a writable section all are writable, in the order of their ranks. -/
  after : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → s.flags &&& 1#u64 ≠ 0#u64 → loaded t → t.flags &&& 1#u64 ≠ 0#u64
  places : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64 →
    RelroOrder.place (OrderStage.sorted s) ≤ RelroOrder.place (OrderStage.sorted t)

/-- At most one section has the rank of `.got.plt`. -/
theorem Ready.alone {now : Bool} {outs : Slice Step.Section} {o : bald_layout_default_addresses.Options} {r : bald_layout_segments.Grouping}
    (R : Ready now outs o r) (i j : Nat) (s t : Step.Section) (ne : i ≠ j) (f : outs.val[i]? = some s) (g : outs.val[j]? = some t)
    (h : RankFits.ranking now s = 35) : RankFits.ranking now t ≠ 35 := fun h' => by
  have named {x : Step.Section} (m : x ∈ outs.val) (h : RankFits.ranking now x = 35) : bytes x.name = str ".got.plt" := by
    obtain ⟨w,e|e⟩ := RankFits.slot_names h
    · exact e
    · rw [R.stubs x m e] at w; cases w
  exact R.one i j s t ne f g (named (List.mem_of_getElem? f) h) (named (List.mem_of_getElem? g) h')

theorem rank_of_place {s : OrderStage.Sorted} (h : RelroOrder.place s = 140) : s.rank.val = 35 := by
  unfold RelroOrder.place at h
  split at h <;> omega

/-- `arrange` returns, and what `assign` makes of the result is what stage 85 says of the sections. -/
theorem placed (total : SectionKeys.Total σ)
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
          outs₂ = over DefaultCalls.given final_ ∧ LoadBody.Ordered outs' order.slice ss ∧ (∀ s ∈ ss, ∃ x ∈ outs.val, DefaultOrder.Kept now x s) ∧ Row now ss ∧
          DefaultStage.Loads outs' loaded_ order.slice o bss T v.val.length A.memory.val ss ss' ∧
          (o.relro = false → A.relro.size.val = 0) ∧ (Plain o T ss → DefaultStage.Shields (DefaultStage.ruled o bss) T ss ss' A.relro) ∧
          FilePlaces.Placed (over DefaultCalls.filed loaded_) (over DefaultCalls.filed final_) order.slice finish.val A.file.val ∧
          ∀ a : BaldStage.Addresses, a.outputs = final_.val.map staged →
            a.segments = A.segments.val.map (fun g => final (DefaultCalls.mapped g)) → a.finish = finish.val →
            Paged a (UScalar.val (ty := .U64) o.pages.load) → a.headers ≤ o.headers.val →
            Sited (outs.val.map staged) a ∧ Alone a ∧
            (0 < a.headers → ∀ g ∈ a.segments, UScalar.val (ty := .U64) g.offset = 0 → g.vaddr.val ≤ UScalar.val (ty := .U64) o.base) ∧
            (∃ start, Laid (ss.map staged) (ss'.map staged) a start) ∧ DefaultStage.Covers order.slice ss' a ∧
            (∀ (k : Nat) s o', outs.val[k]? = some s → a.outputs[k]? = some o' → s.flags.val.testBit 1 → bytes s.name ≠ str ".bss" → o'.size = s.size) ∧
            (Threaded outs ss (A.memory.val + ((ss.map LoadCosts.hang).sum + o.word.val)) →
              LayoutPlaces.Threads (a.outputs.map TlsStage.view) a.loads ∧ LayoutPlaces.Leading (a.outputs.map TlsStage.view) ∧
                LayoutPlaces.Discrete a.outputs) ∧
            -- RELRO covers what only startup changes, and nothing that changes later.
            (o.relro = true → 4096 ∣ UScalar.val (ty := .U64) o.pages.relro → Plain o T ss → ∀ uses : Nat → LayoutPlaces.Use,
              (∀ (k : Nat) s s', outs.val[k]? = some s → DefaultOrder.Kept now s s' → loaded s' → LoadPlace.overlay s' = false →
                LayoutRelro.Fits uses (DefaultStage.ruled o bss) T k s') →
              LayoutPlaces.Covered uses (outs.val.map staged) a.outputs (LayoutRelro.range A.relro)) ∧
            -- It lies in one writable LOAD.
            (o.relro = true → Plain o T ss → A.relro.size.val ≠ 0 → ∃ g ∈ a.segments, g.flags.val &&& 2 ≠ 0 ∧ g.vaddr.val ≤ A.relro.address.val ∧
              A.relro.address.val < g.vaddr.val + g.memsz.val ∧ A.relro.address.val + A.relro.size.val ≤ g.vaddr.val + g.memsz.val) ∧
            Ends (DefaultStage.ruled o bss) T ss ss' a ∧
            (o.separate = .Loadable → ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish) ∧ (o.relro = true → DefaultStage.Fenced A.relro a) ∧
            (∃ low ≤ UScalar.val (ty := .U64) o.base, UScalar.val (ty := .U64) o.base < low + UScalar.val (ty := .U64) o.pages.load ∧ Held low A.memory.val ((ss.map LoadCosts.hang).sum + o.word.val) a) ∧
            -- The end of all memory, from the sizes and alignments.
            A.memory.val ≤ UScalar.val (ty := .U64) o.base + UScalar.val (ty := .U64) o.headers +
              20 * (UScalar.val (ty := .U64) o.pages.load + UScalar.val (ty := .U64) o.pages.relro) +
              ((ss.map (LoadCosts.needs (DefaultStage.ruled o bss) T)).sum + o.word.val + UScalar.val (ty := .U64) o.pages.relro) := by
  have on : (DefaultStage.ruled { o with relro := true } none).relro = true := rfl
  obtain ⟨order,outs',align,run,perm,len,each,good,final_,pairs,behind,phased,⟨-,tops⟩,raised,convex⟩ :=
    DefaultOrder.arranged total native on tests R.sections inst inputs ranks shared
  obtain ⟨ss,row,usual,count,whole⟩ := DefaultOrder.usable perm len (fun s m => (good s m).2) final_
  refine ⟨order,outs',run,fun v g A outs₂ groups is go low => ?_⟩
  have lt : outs.val.length < Std.Usize.max := by have := R.room; scalar_tac
  have ready : DefaultStage.Ready outs' order.slice ss o r :=
    { row, usual, grouping := R.grouping, pages := R.pages, small := R.small, room := by omega
      whole := fun k s f _ => whole k (by rw [← len]; exact (List.getElem?_eq_some_iff.mp f).1)
      some_ := fun e => R.some_ (List.eq_nil_of_length_eq_zero (by rw [← count,e]; rfl)) }
  obtain ⟨loaded_,last,finish,bss,ss',out,loads,off,protected_,filed,all_⟩ := DefaultStage.assigned ready T (fun s => by rw [R.now_]; exact tests s) groups is go low
  -- The section before the order that a section after it comes from.
  have back {k : Nat} {s' : Step.Section} (f : outs'.val[k]? = some s') : ∃ s, outs.val[k]? = some s ∧ DefaultOrder.Kept now s s' := by
    have lt : k < outs.val.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp f).1
    obtain ⟨t,g,h⟩ := each k _ (List.getElem?_eq_getElem lt)
    obtain rfl := Option.some.inj (f.symm.trans g)
    exact ⟨_,List.getElem?_eq_getElem lt,h⟩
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
  have ahead (relro : o.relro = true) : RelroPlace.Ahead (DefaultStage.ruled o bss) T ss ss' := by
    refine OrderNotes.ahead (now := now) relro tests (over OrderStage.sorted outs') order.val (fun i s f => (good s (at_ f)).1) pairs row' ?_ loads.padded row
      loads.chosen fun s m name_ => ?_
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj lt a b
      obtain ⟨m,g,f⟩ := fetch (List.getElem?_eq_getElem hi)
      obtain ⟨n,g',f'⟩ := fetch (List.getElem?_eq_getElem hj)
      obtain ⟨s,h,k⟩ := back f
      obtain ⟨t,h',k'⟩ := back f'
      refine R.alone m n s t (fun e => ?_) h h' (k.rank.symm.trans (rank_of_place a)) (k'.rank.symm.trans (rank_of_place b))
      subst e
      have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp g).1 row.once).mp (g.trans g'.symm)
      omega
    · obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨n,-,f⟩ := fetch f
      obtain ⟨t,h,kept⟩ := back f
      have := R.bss t (List.mem_of_getElem? h)
      rw [kept.same] at name_ ⊢
      exact this name_
  have pair {R : OrderStage.Sorted → OrderStage.Sorted → Prop} (p : order.val.Pairwise fun a b => ∀ s t,
      (over OrderStage.sorted outs').val[a.val]? = some s → (over OrderStage.sorted outs').val[b.val]? = some t → R s t) :
      ss.Pairwise fun s t => R (OrderStage.sorted s) (OrderStage.sorted t) := by
    have e : (order.val.map fun i => (over OrderStage.sorted outs').val[i.val]?).Pairwise fun a b => ∀ s t, a = some s → b = some t → R s t :=
      List.pairwise_map.mpr p
    rw [row'] at e
    exact (List.pairwise_map.mp e).imp fun h => h _ _ rfl rfl
  have in_ {s : Step.Section} (m : s ∈ ss) : s ∈ outs'.val := by
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨n,-,g⟩ := fetch f
    exact List.mem_of_getElem? g
  have wrote (s : Step.Section) : s.flags &&& 1#u64 ≠ 0#u64 ↔ s.flags.val.testBit 0 = true := by
    rw [ne_eq,UScalar.eq_equiv,UScalar.val_and]
    show ¬ s.flags.val &&& 1 = 0 ↔ _
    rw [(RankFits.bits s.flags.val).1]; cases s.flags.val.testBit 0 <;> decide
  have ids : (order.val.map LoadBody.number).length = ss.length := by
    have e := congrArg List.length row.row
    rw [List.length_map,List.length_map] at e
    rw [List.length_map]; exact e
  have wide {s t : Step.Section} {i j : Nat} (lt : i < j) (f : ss[i]? = some s) (g : ss[j]? = some t) (w : s.flags &&& 1#u64 ≠ 0#u64)
      (l : loaded t) : t.flags &&& 1#u64 ≠ 0#u64 := by
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp f
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp g
    have l' := usual.front i j _ _ lt f g l
    exact List.pairwise_iff_getElem.mp (pair behind) i j hi hj lt ((OrderStage.memory _).mpr l') ((OrderStage.memory _).mpr l) w
  have guarded (s : Step.Section) (m : s ∈ ss) (g : ((DefaultStage.ruled o bss).relro && (T s).relro) = true) : loaded s ∧ s.flags &&& 1#u64 ≠ 0#u64 := by
    have g : (T s).relro = true := ((Bool.and_eq_true _ _).mp g).2
    have small := (good s (in_ m)).1.small (.inl (by rw [(tests s).1,g]))
    exact ⟨(allocated_bit s).mpr small.1,(wrote s).mpr small.2.1⟩
  have ordered_ : Row now ss := by
    have spot {k : Nat} {s : Step.Section} (f : ss[k]? = some s) : ∃ id, order.val[k]? = some id ∧
        (over OrderStage.sorted outs').val[UScalar.val (ty := .U32) id]? = some (OrderStage.sorted s) := by
      have e := congrArg (·[k]?) row'
      simp only [List.getElem?_map,f,Option.map_some] at e
      obtain ⟨id,h,e⟩ := Option.map_eq_some_iff.mp e
      exact ⟨id,h,e⟩
    refine ⟨usual,fun s m => (good s (in_ m)).1,fun i k j s u t lo hi f g f' p q => ?_,fun i j s t lt f g w l => wide lt f g w l,fun i j s t lt f g w w' => ?_⟩
    · obtain ⟨a,ha,ea⟩ := spot f
      obtain ⟨b,hb,eb⟩ := spot g
      obtain ⟨c,hc,ec⟩ := spot f'
      have := convex i k j a b c lo hi ha hb hc ⟨_,ea,(OrderStage.memory s).mpr p.1,p.2.1,p.2.2⟩ ⟨_,ec,(OrderStage.memory t).mpr q.1,q.2.1,q.2.2⟩
      obtain ⟨x,ex,mem,ro,cod⟩ := this
      rw [eb] at ex
      obtain rfl := Option.some.inj ex
      exact ⟨(OrderStage.memory u).mp mem,ro,cod⟩
    · obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp f
      obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp g
      exact List.pairwise_iff_getElem.mp (pair pairs) i j hi hj lt w w'
  have both (plain : Plain o T ss) : DefaultStage.Shields (DefaultStage.ruled o bss) T ss ss' A.relro ∧ (A.relro.size.val ≠ 0 →
      Lodged (DefaultStage.ruled o bss) T ss ss' (A.segments.val.map fun g => final (DefaultCalls.mapped g)) A.relro.address.val (A.relro.address.val + A.relro.size.val)) := by
    refine protected_ ⟨fun i m j s u t p q _ le lt f h f' mark open_ shut => ?_,fun i s _ f is => ⟨?_,fun lazy_ => ?_⟩⟩ fun i j s t lt f f' l mark shut m a b => ?_
    · -- After the first section that stays writable, RELRO protects nothing more.
      have relro : o.relro = true := ((Bool.and_eq_true _ _).mp shut.2.2).1
      obtain ⟨u',h',l⟩ := q
      obtain rfl := Option.some.inj (h.symm.trans h')
      have w : u.flags.val.testBit 0 := by
        rcases Nat.eq_or_lt_of_le le with e|lt'
        · subst e
          obtain rfl := Option.some.inj (f.symm.trans h)
          exact (ahead relro).writes s (List.mem_of_getElem? f) l mark
        · obtain ⟨s',f₁,l₁⟩ := p
          obtain rfl := Option.some.inj (f.symm.trans f₁)
          exact (wrote u).mp (wide lt' f h ((wrote s).mpr ((ahead relro).writes s (List.mem_of_getElem? f) l₁ mark)) l)
      have := (ahead relro).before m j u t lt h f' l open_.1 w (.inl shut.2.2)
      rw [open_.2] at this; cases this
    · -- GNU ld pads only `.bss`.
      intro g
      have name_ := PaddedBss.named row loads.chosen g f
      have own : s.flags.val.testBit 10 = false := by
        obtain ⟨n,-,f₁⟩ := fetch f
        obtain ⟨t,h,kept⟩ := back f₁
        have := R.bss t (List.mem_of_getElem? h)
        rw [kept.same] at name_ ⊢
        exact this name_
      have a := (tests s).1.symm.trans (RelroNames.bss_free s now name_ own)
      have : (T s).relro = false := by simpa using a
      rw [this,Bool.and_false] at is; cases is
    · exact plain.lazy_ s (List.mem_of_getElem? f) ((Bool.and_eq_true _ _).mp is).2 lazy_
    · have relro : o.relro = true := ((Bool.and_eq_true _ _).mp shut.2.2).1
      obtain ⟨x,h⟩ : ∃ x, ss[m]? = some x := ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp f').1; omega)⟩
      have lx : loaded x := by
        rcases Nat.eq_or_lt_of_le b with e|lt'
        · subst e; obtain rfl := Option.some.inj (h.symm.trans f'); exact l
        · exact usual.front m j x t lt' h f' l
      have ls : loaded s := usual.front i j s t lt f f' l
      have ws := (ahead relro).writes s (List.mem_of_getElem? f) ls mark
      have wx : x.flags.val.testBit 0 := by
        rcases Nat.eq_or_lt_of_le a with e|lt'
        · subst e; obtain rfl := Option.some.inj (h.symm.trans f); exact ws
        · exact (wrote x).mp (wide lt' f h ((wrote s).mpr ws) lx)
      have code {y : Step.Section} (my : y ∈ ss) (ly : loaded y) (wy : y.flags.val.testBit 0) : y.flags.val.testBit 2 = false := by
        have := usual.split y my ly (by
          unfold SectionLoads.writable; exact bne_iff_ne.mpr ((wrote y).mpr wy))
        rw [UScalar.eq_equiv,UScalar.val_and] at this
        have this : y.flags.val &&& 4 = 0 := this
        rw [(RankFits.bits y.flags.val).2.2.1] at this
        cases z : y.flags.val.testBit 2 <;> simp [z] at this ⊢
      refine ⟨x,h,?_,fun z y before h₁ => ?_⟩
      · unfold BaldStage.access
        have e {y : Step.Section} (wy : y.flags.val.testBit 0) (cy : y.flags.val.testBit 2 = false) : y.flags.val &&& 1 = 1 ∧ y.flags.val &&& 4 = 0 := by
          rw [(RankFits.bits y.flags.val).1,(RankFits.bits y.flags.val).2.2.1,wy,cy]; simp
        obtain ⟨p,q⟩ := e wx (code (List.mem_of_getElem? h) lx wx)
        obtain ⟨p',q'⟩ := e ws (code (List.mem_of_getElem? f) ls ws)
        rw [p,q,p',q']
      · -- Protected zeros are the last part that RELRO protects.
        have lone (u : Step.Section) : SectionLoads.zeroTail (grouped u) = true ↔ LoadPlace.zero u = true ∧ LoadPlace.overlay u = false := by
          have off : SectionLoads.threadLocal (grouped u) = u.flags.val.testBit 10 := SectionStep.flag u.flags 1024#u64 10 rfl
          show (LoadPlace.zero u && !SectionLoads.threadLocal (grouped u)) = true ↔ _
          rw [off]
          unfold LoadPlace.overlay
          cases LoadPlace.zero u <;> cases u.flags.val.testBit 10 <;> simp
        obtain ⟨zero,own⟩ := (lone x).mp z
        have mark' : (T t).relro = true := ((Bool.and_eq_true _ _).mp shut.2.2).2
        have kept : (T x).relro = true := ((Bool.and_eq_true _ _).mp ((ahead relro).before m j x t before h f' lx own wx (.inl shut.2.2))).2
        exact (lone y).mpr (plain.stored m j x t before h f' l kept zero own mark' (m+1) y (Nat.lt_succ_self m) before h₁)
  refine ⟨loaded_,last,finish,bss,ss,ss',out,row,fun s m => (by
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨n,-,g⟩ := fetch f
    obtain ⟨x,h,kept⟩ := back g
    exact ⟨x,List.mem_of_getElem? h,kept⟩),ordered_,loads,off,fun p => (both p).1,filed,fun a outputs segments ends paged heads => ?_⟩
  obtain ⟨sited,laid_,covers,alone,low_,runs,closed,extent,fenced,held⟩ := all_ a outputs segments ends paged heads
  -- There are at most 20 LOADs.
  have few : v.val.length ≤ 20 := by
    obtain ⟨v',run',loads_⟩ := LoadGroups.grouped r (over grouped outs') order.slice (ss.map grouped) (ordered row) R.grouping.1
    obtain rfl : v = v' := by simpa using groups.symm.trans run'
    obtain ⟨phase,low_,up_⟩ := phased
    have spot {k : Nat} {x : Seg.Section} (f : (ss.map grouped)[k]? = some x) : ∃ (s : Step.Section) (id : OrderCalls.Given.Id), ss[k]? = some s ∧ grouped s = x ∧
        order.val[k]? = some id ∧ (over OrderStage.sorted outs').val[id.val]? = some (OrderStage.sorted s) := by
      obtain ⟨s,g,rfl⟩ : ∃ s, ss[k]? = some s ∧ grouped s = x := by simpa using f
      have e := congrArg (·[k]?) row'
      simp only [List.getElem?_map,g,Option.map_some] at e
      obtain ⟨id,h,e⟩ := Option.map_eq_some_iff.mp e
      exact ⟨s,id,g,rfl,h,e⟩
    have both {s t : Step.Section} {i j : Nat} {a b : OrderCalls.Given.Id} (lt : i < j) (h : order.val[i]? = some a) (k : order.val[j]? = some b)
        (f : (over OrderStage.sorted outs').val[a.val]? = some (OrderStage.sorted s))
        (g : (over OrderStage.sorted outs').val[b.val]? = some (OrderStage.sorted t)) (l : loaded s) (l' : loaded t) :=
      up_ i j a b lt h k ⟨_,f,(OrderStage.memory s).mpr l⟩ ⟨_,g,(OrderStage.memory t).mpr l'⟩
    refine loads_.few phase 20 (fun i j x y lt f g l => ?_) (fun i x f l => ?_) (fun i j x y lt f g l l' => ?_) fun i j x y lt f g l l' e => ?_
    · obtain ⟨s,-,f',rfl,-⟩ := spot f
      obtain ⟨t,-,g',rfl,-⟩ := spot g
      exact usual.front i j s t lt f' g' l
    · obtain ⟨s,id,f,rfl,h,k⟩ := spot f
      exact low_ i id h ⟨_,k,(OrderStage.memory s).mpr l⟩
    · obtain ⟨s,a,-,rfl,h,k⟩ := spot f
      obtain ⟨t,b,-,rfl,h',k'⟩ := spot g
      exact (both lt h h' k k' l l').1
    · obtain ⟨s,a,-,rfl,h,k⟩ := spot f
      obtain ⟨t,b,-,rfl,h',k'⟩ := spot g
      obtain ⟨w,x,z⟩ := (both lt h h' k k' l l').2 e _ _ k k'
      have w : (s.flags &&& 1#u64 != 0#u64) = (t.flags &&& 1#u64 != 0#u64) := by
        rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne]; exact w
      have x : (s.flags &&& 4#u64 != 0#u64) = (t.flags &&& 4#u64 != 0#u64) := by
        rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne]; exact x
      have tail_ (u : Step.Section) : SectionLoads.zeroTail (grouped u) = true ↔ SortLevels.Tail (OrderStage.sorted u) := by
        unfold SectionLoads.zeroTail SectionLoads.zeroFill SectionLoads.threadLocal SortLevels.Tail
        show (decide (u.sh_type = 8#u32) && !(u.flags &&& 1024#u64 != 0#u64)) = true ↔ u.sh_type = 8#u32 ∧ u.flags &&& 1024#u64 = 0#u64
        simp
      refine ⟨?_,fun h => (tail_ t).mpr (z ((tail_ s).mp h))⟩
      unfold SectionLoads.perm
      rw [show SectionLoads.writable (grouped s) = SectionLoads.writable (grouped t) from w,
        show ((grouped s).flags &&& 4#u64 != 0#u64) = ((grouped t).flags &&& 4#u64 != 0#u64) from x]
  refine ⟨sited.earlier (by simp [len]) fun k x y f f' => ?_,alone,low_,laid_,covers,?sizes,?threads,?relro,?lodged,closed,extent,fun relro => fenced (ahead relro),held,?_⟩
  case sizes =>
    intro k s o' f f' on name_
    have on' : o'.flags.val.testBit 1 := by
      obtain ⟨y,g⟩ : ∃ y, (outs'.val.map staged)[k]? = some y := ⟨_,List.getElem?_eq_getElem (by rw [← sited.same.1]; exact (List.getElem?_eq_some_iff.mp f').1)⟩
      obtain ⟨z,h,rfl⟩ : ∃ z, outs'.val[k]? = some z ∧ staged z = y := by simpa using g
      obtain ⟨w,h',kept⟩ := back h
      obtain rfl := Option.some.inj (f.symm.trans h')
      rw [(sited.same.2 k _ o' g f').1]
      show z.flags.val.testBit 1
      rw [kept.same]; exact on
    obtain ⟨i,id,t,h,rfl,g,-,e⟩ := covers.at_ k o' f' on'
    obtain ⟨x,g'⟩ : ∃ x, ss[i]? = some x := ⟨_,List.getElem?_eq_getElem (by rw [← loads.keeps.1]; exact (List.getElem?_eq_some_iff.mp g).1)⟩
    obtain ⟨n,q,q'⟩ := fetch g'
    obtain rfl : LoadBody.number id = n := by
      rw [List.getElem?_map,show order.val[i]? = some id from h] at q
      exact Option.some.inj q
    obtain ⟨w,h',kept⟩ := back q'
    obtain rfl := Option.some.inj (f.symm.trans h')
    have still := loads.padded i x t g' g fun grows => name_ (by
      have := PaddedBss.named row loads.chosen grows g'
      rw [kept.same] at this; exact this)
    rw [show o'.size = t.size by rw [e]; rfl,still,kept.same]
  case lodged =>
    intro relro plain some_
    obtain ⟨g,mg,i,s,s',f,f',guard,live,-,flags,lo,hi,stop⟩ := (both plain).2 some_
    refine ⟨g,by rw [segments]; exact mg,?_,lo,hi,stop⟩
    obtain ⟨fl,-,-⟩ := loads.keeps.2 i s s' f f'
    have w := (ahead relro).writes s (List.mem_of_getElem? f) (by rw [allocated_bit,← fl]; exact live.1) guard
    rw [← fl] at w
    rw [flags,LayoutPlaces.access_bits,w]
    cases s'.flags.val.testBit 2 <;> decide
  case relro =>
    intro relro own plain uses fits
    refine LayoutRelro.covered (order := order.slice) (both plain).1 covers (fenced (ahead relro)) relro paged.small own loads.keeps
      (fun i s s' f g t => (ahead relro).still i s s' f g ((Bool.and_eq_true _ _).mpr ⟨relro,t⟩)) (fun i id s h f l own => ?_) _
    obtain ⟨n,h',g⟩ := fetch f
    obtain ⟨x,q,kept⟩ := back g
    obtain rfl : LoadBody.number id = n := by
      rw [List.getElem?_map,show order.val[i]? = some id from h] at h'
      exact Option.some.inj h'
    exact fits _ x s q kept l own
  case threads =>
    intro given
    have code {y : Step.Section} (my : y ∈ ss) (ly : loaded y) (wy : y.flags.val.testBit 0) : y.flags.val.testBit 2 = false := by
      have := usual.split y my ly (by unfold SectionLoads.writable; exact bne_iff_ne.mpr ((wrote y).mpr wy))
      rw [UScalar.eq_equiv,UScalar.val_and] at this
      have this : y.flags.val &&& 4 = 0 := this
      rw [(RankFits.bits y.flags.val).2.2.1] at this
      cases z : y.flags.val.testBit 2 <;> simp [z] at this ⊢
    -- What the input says of a section in the order.
    have kind {y : Step.Section} (my : y ∈ ss) (t : y.flags.val.testBit 10) : y.flags.val.testBit 1 ∧ y.flags.val.testBit 0 ∧ 0 < y.size.val := by
      obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp my
      obtain ⟨n,-,g⟩ := fetch f
      obtain ⟨x,h,kept⟩ := back g
      have fl : y.flags = x.flags := by rw [kept.same]
      have sz : y.size = x.size := by rw [kept.same]
      rw [fl] at t ⊢; rw [sz]
      exact given.kind x (List.mem_of_getElem? h) t
    have B : ThreadStage.Block ss := ThreadOrder.block (fun s m => (good s (in_ m)).1)
      ((pair pairs).imp fun h a b => h ((wrote _).mpr a) ((wrote _).mpr b)) (fun s m l => (kind m l.2).2.1) usual.front
      (fun i j s t lt f g w l => (wrote t).mp (wide lt f g ((wrote s).mpr w) l)) fun s m l w => code m l w
    have B' := B.moved loads.keeps.1 loads.keeps.2
    -- From a placed section to the one before.
    have old {k : Nat} {s' : Step.Section} (f : ss'[k]? = some s') : ∃ s, ss[k]? = some s ∧ s'.flags = s.flags ∧ s'.align = s.align ∧ s.size.val ≤ s'.size.val := by
      obtain ⟨s,g⟩ : ∃ s, ss[k]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← loads.keeps.1]; exact (List.getElem?_eq_some_iff.mp f).1)⟩
      obtain ⟨a,-,b⟩ := loads.keeps.2 k s s' g f
      exact ⟨s,g,a,loads.aligns k s s' g f,b⟩
    have front' (i j : Nat) (s t : Step.Section) (lt : i < j) (f : ss'[i]? = some s) (g : ss'[j]? = some t) (l : loaded t) : loaded s := by
      obtain ⟨s₀,f₀,a,-⟩ := old f
      obtain ⟨t₀,g₀,b,-⟩ := old g
      rw [allocated_bit,a,← allocated_bit]
      exact usual.front i j s₀ t₀ lt f₀ g₀ (by rw [allocated_bit,← b,← allocated_bit]; exact l)
    have same {s' : Step.Section} (m : s' ∈ ss') (l : ThreadStage.local_ s') : ∃ s ∈ ss, ThreadStage.local_ s ∧ s'.align = s.align ∧ s.size.val ≤ s'.size.val := by
      obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨s,g,a,b,c⟩ := old f
      exact ⟨s,List.mem_of_getElem? g,⟨by rw [allocated_bit,← a,← allocated_bit]; exact l.1,by rw [← a]; exact l.2⟩,b,c⟩
    have alloc : ∀ x ∈ a.outputs, x.flags.val.testBit 10 → 0 < x.size.val → x.flags.val.testBit 1 := fun x m t _ => by
      obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨y,g⟩ : ∃ y, (outs'.val.map staged)[k]? = some y := ⟨_,List.getElem?_eq_getElem (by rw [← sited.same.1]; exact (List.getElem?_eq_some_iff.mp f).1)⟩
      have fl := (sited.same.2 k y x g f).1
      obtain ⟨z,h,rfl⟩ : ∃ z, outs'.val[k]? = some z ∧ staged z = y := by simpa using g
      obtain ⟨w,h',kept⟩ := back h
      have e : x.flags = w.flags := by rw [fl]; show z.flags = _; rw [kept.same]
      rw [e] at t ⊢
      exact (given.kind w (List.mem_of_getElem? h') t).1
    have power {s : Step.Section} (m : s ∈ ss) : s.align.val = 2^s.align.val.log2 := by
      have := usual.aligns s m
      simp only [Relr.Dynamic.Place.valid,Bool.and_eq_true,beq_iff_eq] at this
      exact this.1
    -- `.tbss` can pass the end of memory by its own size and the padding.
    have ends {s : Step.Section} (m : s ∈ ss') (l : loaded s) : LoadBody.fin s ≤ A.memory.val + ((ss.map LoadCosts.hang).sum + o.word.val) := by
      obtain ⟨h,all_,le⟩ := LoadCosts.hung (rules := DefaultStage.ruled o bss) (order := order.slice) (ss := ss) row.once
      have le : LoadBody.upTo h ss.length ≤ (ss.map LoadCosts.hang).sum + o.word.val := le
      cases v : LoadPlace.overlay s with
      | true => have := (loads.near.hangs h all_ s m l v).2; omega
      | false => have := (loads.near.below s m l v).2; omega
    refine ⟨ThreadStage.threads loads.near runs B' front' covers alloc (fun s m l => ?_) fun s m l t mt lt => ?_,
      ThreadStage.leading loads.near B' front' covers alloc (fun s m l => ?_) (fun s m l => ?_) (most := align.val) (fun s m l => ?_) fun i s f l first_ => ?_,
      ThreadStage.discrete loads.near B' front' covers⟩
    · obtain ⟨s₀,m₀,-,e,-⟩ := same m l; rw [e]; exact power m₀
    · obtain ⟨t₀,m₀,l₀,e,-⟩ := same mt lt
      have a := given.room t₀ m₀ l₀
      have b := ends m l.1
      unfold LoadBody.fin at b
      rw [e]; omega
    · obtain ⟨s₀,m₀,l₀,-,le⟩ := same m l; have := (kind m₀ l₀.2).2.2; omega
    · obtain ⟨s₀,m₀,-,e,-⟩ := same m l; rw [e]; exact power m₀
    · obtain ⟨s₀,m₀,l₀,e,-⟩ := same m l
      rw [e]; exact tops s₀ (in_ m₀) (by
        have t := l₀.2
        rw [← bne_iff_ne,SectionStep.flag s₀.flags 1024#u64 10 rfl]; exact t)
    · obtain ⟨s₀,g,fl,al,-⟩ := old f
      have at_ {k : Nat} {id} (h : order.val[k]? = some id) : outs'.val[DefaultOrder.number id]? = ss[k]? := by
        have := congrArg (·[k]?) row.row
        simp only [List.getElem?_map] at this
        rw [show order.slice.val[k]? = some id from h] at this
        cases w : ss[k]? with
        | none => rw [w] at this; cases this
        | some x => rw [w] at this; exact Option.some.inj this
      obtain ⟨id,h⟩ : ∃ id, order.val[i]? = some id := by
        have := congrArg List.length row.row
        simp only [List.length_map] at this
        exact ⟨_,List.getElem?_eq_getElem (by rw [show order.val.length = ss.length from this]; exact (List.getElem?_eq_some_iff.mp g).1)⟩
      have bit (x : Step.Section) : x.flags &&& 1024#u64 ≠ 0#u64 ↔ x.flags.val.testBit 10 := by
        rw [← bne_iff_ne,SectionStep.flag x.flags 1024#u64 10 rfl]
      rw [al]
      refine raised i id s₀ h ((at_ h).trans g) ((bit s₀).mpr (by rw [← fl]; exact l.2)) fun j id' t lt h' q => ?_
      rw [at_ h'] at q
      obtain ⟨t',q'⟩ : ∃ t', ss'[j]? = some t' := ⟨_,List.getElem?_eq_getElem (by rw [loads.keeps.1]; exact (List.getElem?_eq_some_iff.mp q).1)⟩
      have := first_ j t' lt q'
      rw [(loads.keeps.2 j t t' q q').1,← bit] at this
      exact not_not.mp this
  · obtain ⟨s,g,rfl⟩ : ∃ s, outs.val[k]? = some s ∧ staged s = x := by simpa using f
    obtain ⟨t,g',rfl⟩ : ∃ t, outs'.val[k]? = some t ∧ staged t = y := by simpa using f'
    obtain ⟨u,h,kept⟩ := back g'
    obtain rfl := Option.some.inj (g.symm.trans h)
    refine ⟨?_,?_,?_,kept.divides⟩ <;> · rw [kept.same]; rfl
  · have near := loads.near.reach
    have once : (order.slice.val.map LoadBody.number).Nodup := row.once
    have total_ := LoadCosts.total (rules := DefaultStage.ruled o bss) (T := T) (order := order.slice) (ss := ss) once fun i j ⟨s,f,a⟩ ⟨t,g,b⟩ => by
      have relro : o.relro = true := by
        obtain ⟨-,-,x,-,-,-,c,-⟩ := a
        exact ((Bool.and_eq_true _ _).mp c.2).1
      exact LoadCosts.edge_once (ahead relro) (fun s m g => ⟨(guarded s m g).1,(wrote s).mp (guarded s m g).2⟩)
        (fun i j s t lt f g w l => (wrote t).mp (wide lt f g ((wrote s).mpr w) l)) usual.front f g a b
    have mul := Nat.mul_le_mul_right (UScalar.val (ty := .U64) o.pages.load + UScalar.val (ty := .U64) o.pages.relro) few
    have near : A.memory.val ≤ UScalar.val (ty := .U64) o.base + UScalar.val (ty := .U64) o.headers +
      v.val.length * (UScalar.val (ty := .U64) o.pages.load + UScalar.val (ty := .U64) o.pages.relro) +
      LoadBody.spent (DefaultStage.ruled o bss) T order.slice ss 0 ss.length := near
    have total_ : LoadBody.spent (DefaultStage.ruled o bss) T order.slice ss 0 ss.length ≤
      (ss.map (LoadCosts.needs (DefaultStage.ruled o bss) T)).sum + o.word.val + UScalar.val (ty := .U64) o.pages.relro := total_
    omega

/-- What `bald_layout_default_addresses::options` gives for a link settles what `Ready` asks of the options. -/
theorem ready {link : bald_layout_default_addresses.Link} {outs' : Slice OrdinaryOptions.Section} {outs : Slice Step.Section}
    {o : bald_layout_default_addresses.Options} {r : bald_layout_segments.Grouping}
    (made : bald_layout_default_addresses.options link outs' = ok (some o)) (page : 4096 ∣ link.page.val) (word : valid link.word.val)
    (sections : DefaultOrder.Inputs link.now outs) (some_ : outs.val ≠ []) (room : outs.val.length < Std.U32.max)
    (one : ∀ (i j : Nat) s t, i ≠ j → outs.val[i]? = some s → outs.val[j]? = some t →
      bytes s.name = str ".got.plt" → bytes t.name ≠ str ".got.plt")
    (stubs : ∀ s ∈ outs.val, bytes s.name ∈ RelroNames.plts → s.flags.val.testBit 0 = false)
    (bss : ∀ s ∈ outs.val, bytes s.name = str ".bss" → s.flags.val.testBit 10 = false)
    (grouping : r.inserted = false ∧ r.rosegment = true) : Ready link.now outs o r := by
  obtain ⟨r,run,all_,-⟩ := OrdinaryOptions.options_exact link outs'
  obtain rfl : some o = r := by simpa using made.symm.trans run
  obtain ⟨g,-⟩ := all_ o rfl
  refine { sections, some_, room, one, stubs, bss, now_ := g.now, grouping, pages := ⟨?_,?_,?_⟩, small := ?_ }
  · rw [g.load]; exact (SectionStep.powerOfTwo _ (by exact UScalar.hBounds _)).mp g.powers.1
  · rw [g.relroPage]; exact (SectionStep.powerOfTwo _ (by exact UScalar.hBounds _)).mp g.powers.2
  · rw [g.word]; exact word
  · rw [g.load]; exact page

#print axioms placed
#print axioms ready
end OrdinaryStage
