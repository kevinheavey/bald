import DefaultCalls
import LoadCosts
import PaddedBss
import RelroPlace

/-! The address stage of an ordinary link: what `bald_layout_default_addresses::assign` gives in the terms of stage 85. It
joins the proofs of the functions that `assign` calls. -/
open Aeneas Aeneas.Std Result bald_layout_default_addresses
open Relr.Dynamic Relr.Dynamic.Place
namespace DefaultStage
open LoadStage LayoutStage DefaultCalls
-- The two builds of the crate subtract in different ways, so each needs other steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- An ordinary link before its layout. -/
structure Ready (outs : Slice Step.Section) (order : Slice LoadBody.Id) (ss : List Step.Section) (o : Options)
    (r : bald_layout_segments.Grouping) : Prop where
  row : LoadBody.Ordered outs order ss
  usual : Usual ss
  /-- The order leaves out only sections without memory. -/
  whole : ∀ (k : Nat) s, outs.val[k]? = some s → s.flags.val.testBit 1 → k ∈ order.val.map LoadBody.number
  some_ : ss ≠ []
  room : ss.length < Std.Usize.max
  grouping : r.inserted = false ∧ r.rosegment = true
  pages : valid (UScalar.val (ty := .U64) o.pages.load) ∧ valid (UScalar.val (ty := .U64) o.pages.relro) ∧ valid o.word.val
  small : 4096 ∣ UScalar.val (ty := .U64) o.pages.load

/-- The rules that `assign` gives the layout. -/
def ruled (o : Options) (bss : Option Std.Usize) : DefaultCalls.Rules :=
  rules { pages := o.pages, separate := o.separate, relro := o.relro, lazy := o.lazy, bss, word := o.word, apart := o.apart }

/-- If RELRO protects anything, `Fence` holds for its start. -/
def Fenced (r : Relro) (a : BaldStage.Addresses) : Prop := r.size.val ≠ 0 → Fence a r.address.val r.offset.val

theorem bound {α β : Type} {x : Result α} {f : α → Result β} {y : β} (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

/-- These LOADs in a file of `finish` bytes. -/
def alone (segments : List Out.Segment) (page finish : Nat) : BaldStage.Addresses where
  outputs := []
  segments := segments
  page := page
  tls := none
  index := none
  headers := 0
  finish := finish
  values _ _ := 0
  entry := 0

theorem inj {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem over_comp {α β γ : Type} (f : α → β) (g : β → γ) (s : Slice α) : over g (over f s) = over (fun x => g (f x)) s := by
  apply Slice.ext; simp [over]

theorem vec_val {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : (vec f v).val = v.val.map f := by
  change (over f v.slice).val = v.slice.val.map f; simp [over]

theorem vec_ext {α : Type} {v w : alloc.vec.Vec α} (h : v.val = w.val) : v = w := by
  cases v; cases w; congr 1; exact Slice.ext _ _ h

theorem taken_given (outs : Slice Step.Section) : over taken (over given outs) = outs := over_over (fun _ => rfl) outs

/-- Only offsets of sections without memory change after the layout. -/
theorem moved {outs' : Slice Step.Section} {outs₃ : Slice FilePlaces.Section} {order : Slice LoadBody.Id} {z off : Nat}
    (p : FilePlaces.Placed (over filed outs') outs₃ order z off) :
    Refiled (outs'.val.map staged) ((over unfiled outs₃).val.map staged) := by
  have val (s : Slice Step.Section) : (over filed s).val = s.val.map filed := by simp [over]
  have val' : (over unfiled outs₃).val = outs₃.val.map unfiled := by simp [over]
  refine ⟨by rw [val',List.length_map,List.length_map,p.others.1,val]; simp,fun k x y f f' => ?_⟩
  obtain ⟨s,g,rfl⟩ : ∃ s, outs'.val[k]? = some s ∧ staged s = x := by simpa using f
  obtain ⟨t,g',rfl⟩ : ∃ t, outs₃.val[k]? = some t ∧ staged (unfiled t) = y := by simpa [val'] using f'
  have here : (over filed outs').val[k]? = some (filed s) := by rw [val]; simp [g]
  by_cases mem : k ∈ order.val.map FilePlaces.number
  swap
  · have := (p.others.2 k mem).symm.trans g'
    obtain rfl := Option.some.inj (here.symm.trans this)
    exact ⟨rfl,fun _ => rfl⟩
  obtain ⟨id,there,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp there
  obtain ⟨t',⟨id',at',f₂⟩,load,unload⟩ := p.each i (filed s) ⟨id,at_,here⟩
  obtain rfl := Option.some.inj (at_.symm.trans at')
  obtain rfl := Option.some.inj (g'.symm.trans f₂)
  by_cases l : FilePlaces.Loaded (filed s)
  swap
  · have e := (unload l).same
    exact ⟨by rw [e]; rfl,fun live => absurd live.1 l⟩
  by_cases past : FilePlaces.Past z (filed s)
  · have e := ((load l).2 past).1
    refine ⟨by rw [e]; rfl,fun live => ?_⟩
    rcases past.2.2 with n|n
    · have : 0 < s.size.val := live.2.2
      have n : s.size.val = 0 := n
      omega
    · exact absurd ⟨n.2,n.1⟩ live.2.1
  · rw [(load l).1 past]; exact ⟨rfl,fun _ => rfl⟩

/-- The loaded part of the link: `ss` and `ss'` are its sections in their order in the file, before and after they have places. -/
structure Loads (outs outs' : Slice Step.Section) (order : Slice LoadBody.Id) (o : Options) (bss : Option Std.Usize)
    (T : Step.Section → bald_layout_builtin_step.plain.Traits) (n top : Nat) (ss ss' : List Step.Section) : Prop where
  row : LoadBody.Ordered outs' order ss'
  others : LoadBody.Others order outs outs'
  chosen : bald_layout_builtin_step.plain.padded_bss outs o.word = ok bss
  padded : Padded (ruled o bss) order ss ss'
  keeps : ss'.length = ss.length ∧ ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' →
    s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s.size.val ≤ s'.size.val
  aligns : ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' → s'.align = s.align
  /-- The addresses go from the end of the headers to `top`, which the sizes and the number of LOADs `n` limit. -/
  near : Near (ruled o bss) T order ss ss' n (UScalar.val (ty := .U64) o.base + UScalar.val (ty := .U64) o.headers) top

/-- The output sections are those of the order, apart from sections that are not loaded. Only offsets of sections without memory differ. -/
structure Covers (order : Slice LoadBody.Id) (ss' : List Step.Section) (a : BaldStage.Addresses) : Prop where
  at_ : ∀ (k : Nat) o, a.outputs[k]? = some o → o.flags.val.testBit 1 → ∃ (i : Nat) (id : LoadBody.Id) (t : Step.Section), order.val[i]? = some id ∧ LoadBody.number id = k ∧
    ss'[i]? = some t ∧ loaded t ∧ o = { staged t with offset := o.offset }
  listed : ∀ o ∈ a.outputs, o.flags.val.testBit 1 → ∃ t ∈ ss', loaded t ∧ o = { staged t with offset := o.offset } ∧ (Lives o → o = staged t)
  /-- The output section of a place in the order. -/
  spot : ∀ (i : Nat) (id : LoadBody.Id) t, order.val[i]? = some id → ss'[i]? = some t → ∃ o, a.outputs[LoadBody.number id]? = some o ∧ (Lives (staged t) → o = staged t)
  shown : ∀ t ∈ ss', loaded t → ∃ o ∈ a.outputs, o = { staged t with offset := o.offset }

/-- What the RELRO range says of sections with places. It ends on a page, covers all that RELRO protects, and nothing that stays writable
from its start on, except for the header of a lazy GOT. -/
structure Shields (rules : DefaultCalls.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (ss ss' : List Step.Section) (r : Relro) : Prop where
  page : r.size.val ≠ 0 → (r.address.val + r.size.val) % rules.pages.relro.val = 0
  covers : ∀ (i : Nat) (s s' : Step.Section), ss[i]? = some s → ss'[i]? = some s' → loaded s' → LoadBody.shielded rules T s →
    r.address.val ≤ s'.addr.val ∧ LoadBody.fin s' ≤ r.address.val + r.size.val
  leaves : ∀ (i : Nat) (s s' : Step.Section), ss[i]? = some s → ss'[i]? = some s' → loaded s' → LoadBody.exposed rules T s → 0 < s'.size.val → r.size.val ≠ 0 →
    r.address.val ≤ s'.addr.val → ∃ n ≤ s'.size.val, (n = 0 ∨ (T s).lazy = true ∧ n = rules.lazy.val) ∧ r.address.val + r.size.val ≤ s'.addr.val + n

/-- The range has `Shields` if RELRO protects one run of sections in one LOAD, and lies in that. -/
def Protected (rules : DefaultCalls.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (order : Slice LoadBody.Id) (ss ss' : List Step.Section)
    (segs : List Out.Segment) (r : Relro) : Prop :=
  RelroRange.OneRun rules T order ss (fun k => ∃ s, ss[k]? = some s ∧ loaded s) → Sealed rules T ss →
    Shields rules T ss ss' r ∧ (r.size.val ≠ 0 → Lodged rules T ss ss' segs r.address.val (r.address.val + r.size.val))

/-- `assign` gives the output sections, the LOADs and the RELRO range of stage 85. The end of the loaded part of the file
is `finish`. The sections that the link does not load follow it. -/
theorem assigned {outs : Slice Step.Section} {order : Slice LoadBody.Id} {ss : List Step.Section} {o : Options}
    {r : bald_layout_segments.Grouping} (R : Ready outs order ss o r) (T : Step.Section → bald_layout_builtin_step.plain.Traits)
    (is_T : ∀ s, bald_layout_builtin_step.relro.in_relro_for s o.now false = ok (T s).relro ∧
      bald_layout_builtin_step.relro.has_lazy_header s = ok (T s).lazy)
    {v : alloc.vec.Vec Seg.Segment} (grouped_ : bald_layout_segments.default_segments (over grouped outs) order r = ok v)
    {g : alloc.vec.Vec Given.Segment} (is : g.val = v.val.map back) {A : Addresses} {outs₂ : Slice Given.Section}
    (run : assign (σ := Unit) (over given outs) order g o = ok (.Ok A,outs₂)) (low : A.memory.val < 2^47) :
    ∃ (outs' final_ : Slice Step.Section) (finish : Std.U64) (bss : Option Std.Usize) (ss' : List Step.Section), outs₂ = over given final_ ∧
      Loads outs outs' order o bss T v.val.length A.memory.val ss ss' ∧ (o.relro = false → A.relro.size.val = 0) ∧
      Protected (ruled o bss) T order ss ss' (A.segments.val.map fun g => final (mapped g)) A.relro ∧
      FilePlaces.Placed (over filed outs') (over filed final_) order finish.val A.file.val ∧
      ∀ a : BaldStage.Addresses, a.outputs = final_.val.map staged → a.segments = A.segments.val.map (fun g => final (mapped g)) →
        a.finish = finish.val → Paged a (UScalar.val (ty := .U64) o.pages.load) → a.headers ≤ o.headers.val →
        Sited (outs.val.map staged) a ∧ (∃ start, Laid (ss.map staged) (ss'.map staged) a start) ∧ Covers order ss' a ∧ Alone a ∧
          (0 < a.headers → ∀ g ∈ a.segments, UScalar.val (ty := .U64) g.offset = 0 → g.vaddr.val ≤ UScalar.val (ty := .U64) o.base) ∧ Runs (ss'.map staged) a ∧ Ends (ruled o bss) T ss ss' a ∧
          (o.separate = .Loadable → ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish) ∧
          (RelroPlace.Ahead (ruled o bss) T ss ss' → Fenced A.relro a) ∧ ∃ low ≤ o.base.val, o.base.val < low + UScalar.val (ty := .U64) o.pages.load ∧ Held low A.memory.val ((ss.map LoadCosts.hang).sum + o.word.val) a := by
  unfold assign at run
  simp only [lift,bind_ok] at run
  have add := U64.checked_add_bv_spec o.base o.headers
  cases sum : U64.checked_add o.base o.headers with
  | none => rw [sum] at run; simp at run
  | some address =>
  rw [sum] at run add
  obtain ⟨-,isA,-⟩ := add
  simp only at run
  obtain ⟨bss,runB,run⟩ := bound run
  have runB : bald_layout_builtin_step.plain.padded_bss outs o.word = ok bss := by
    rw [← taken_given outs]; exact runB
  -- The layout of the loaded sections.
  have fit : LoadPlace.Fit (ruled o bss) := ⟨R.pages.1,R.pages.2.1,R.pages.2.2⟩
  obtain ⟨v',runV,all_⟩ := HeadStage.headed o.now outs order ss R.row R.usual r R.grouping.1 R.grouping.2 (ruled o bss) fit R.small o.base
    o.headers ⟨address,o.headers,none,0#u64⟩ (by simp only; omega) R.some_ R.room T is_T
  obtain rfl : v = v' := by simpa using grouped_.symm.trans runV
  obtain ⟨res,outs',segs',base',c',size,lay,down,sizes,spec⟩ := all_ (vec (fun g => opened (mapped g)) g) (by
    rw [vec_val,is,List.map_map]; rfl)
  obtain ⟨p,runL,run⟩ := bound run
  have runL : ok (result res,over given outs',vec (fun g => back (closed g)) segs',base',uncursor c') = ok p := by
    rw [← runL]
    change _ = (do
      let (res,outs',g',base',c') ← bald_layout_builtin_step.plain.layout_with_headers (over taken (over given outs)) order
        (vec (fun g => opened (mapped g)) g) o.base ⟨address,o.headers,none,0#u64⟩ (ruled o bss) o.now
      ok (result res,over given outs',vec (fun g => back (closed g)) g',base',uncursor c'))
    rw [taken_given]
    exact (Straight.pass lay (fun p => ok (result p.1,over given p.2.1,vec (fun g => back (closed g)) p.2.2.1,p.2.2.2.1,uncursor p.2.2.2.2))).symm
  obtain rfl := inj runL
  cases res with
  | Err e => simp [result] at run
  | Ok u =>
  simp only [uncurry_apply_pair,result] at run
  -- Empty LOADs.
  obtain ⟨⟨segs₂,file⟩,runG,run⟩ := bound run
  obtain ⟨⟨w,file'⟩,runO,same⟩ := bound (show (bald_layout_segments.omit_empty_loads (vec mapped (vec (fun g => back (closed g)) segs'))
    (over (fun s => grouped (taken s)) (over given outs')) order c'.offset o.headers >>= fun p => ok (vec back p.1,p.2)) = _ from runG)
  simp only [Result.ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  simp only [uncurry_apply_pair] at run
  -- The RELRO range.
  obtain ⟨range,runP,run⟩ := bound run
  cases range with
  | none => simp at run
  | some range =>
  obtain ⟨start,length⟩ := range
  simp only [uncurry_apply_pair] at run
  obtain ⟨spot,runS,run⟩ := bound run
  have runS : bald_layout_builtin_step.relro.file_offset outs' start base' = ok spot := by
    rw [← taken_given outs']; exact runS
  simp only [bald_address_domains.FileOffset.get,bind_ok] at run
  -- The sections that the link does not load.
  obtain ⟨⟨r₁,outs₃,file₁⟩,runW,run⟩ := bound run
  obtain ⟨⟨r₂,outs₄,file₂⟩,runU,same⟩ := bound (show (bald_layout_unloaded.place (over (fun s => filed (taken s)) (over given outs')) order file' >>=
    fun p => ok (p.1,over (fun s => given (unfiled s)) p.2.1,p.2.2)) = _ from runW)
  simp only [Result.ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  cases r₂ with
  | Err e => simp at run
  | Ok u₂ =>
  simp only [uncurry_apply_pair,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  obtain ⟨v₂,finish,ss',runO',fronted,row',others,starts,protects,padded,near,laid⟩ := spec rfl low (vec closed segs') (vec_val _ _)
  have joined : (w,file') = (v₂,finish) := by
    refine inj (runO.symm.trans (Eq.trans ?_ runO'))
    have a : vec mapped (vec (fun g => back (closed g)) segs') = vec closed segs' := vec_ext (by simp only [vec_val,List.map_map]; rfl)
    have b : over (fun s => grouped (taken s)) (over given outs') = over grouped outs' := by rw [over_comp]; rfl
    rw [a,b]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj joined
  have filedAt : over (fun s => filed (taken s)) (over given outs') = over filed outs' := by rw [over_comp]; rfl
  rw [filedAt] at runU
  have N : Numbered outs outs' order ss ss' := ⟨R.row,row',others,R.whole⟩
  have valOut : (over filed outs').val = outs'.val.map filed := by simp [over]
  have ord : FilePlaces.Order (over filed outs') order := by
    refine ⟨R.row.once,fun id mem => ?_⟩
    have m : (outs'.val[LoadBody.number id]?) ∈ order.val.map fun id => outs'.val[LoadBody.number id]? := List.mem_map_of_mem mem
    rw [row'.row] at m
    obtain ⟨x,-,e⟩ := List.mem_map.mp m
    rw [valOut,List.length_map]
    exact (List.getElem?_eq_some_iff.mp e.symm).1
  -- Every loaded section keeps an alignment that is a power of two.
  have power : ∀ k s, FilePlaces.At (over filed outs') order k s → FilePlaces.Past file'.val s → ∃ e, s.align.val = 2^e := by
    rintro k s ⟨id,at_,f⟩ -
    rw [valOut,List.getElem?_map,Option.map_eq_some_iff] at f
    obtain ⟨t,(f : outs'.val[LoadBody.number id]? = some t),rfl⟩ := f
    have mem : LoadBody.number id ∈ order.val.map LoadBody.number := List.mem_map_of_mem (List.mem_of_getElem? at_)
    obtain ⟨i,-,p,q⟩ := N.at mem
    obtain ⟨x,h⟩ : ∃ x, ss[i]? = some x := by
      have h : ss'[i]? = some t := q.trans f
      have lt := (List.getElem?_eq_some_iff.mp h).1
      rw [← row'.length,R.row.length] at lt
      exact ⟨_,List.getElem?_eq_getElem lt⟩
    -- The layout keeps the alignments. This asks it about any addresses that fit.
    have kept := (laid (alone (w.val.map final) (UScalar.val (ty := .U64) o.pages.load) file'.val) rfl rfl
      ⟨R.small,Nat.dvd_refl _,R.pages.1⟩).1.same.2 i (staged x) (staged t) (by simp [h]) (by simp [q.trans f])
    have e : t.align = x.align := kept.2.2.2
    obtain ⟨n,isN⟩ := two (R.usual.aligns x (List.mem_of_getElem? h))
    exact ⟨n,by rw [show (filed t).align = t.align from rfl,e]; exact isN⟩
  have keeps : ss'.length = ss.length ∧ ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' →
      s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s.size.val ≤ s'.size.val := by
    refine ⟨row'.length.symm.trans R.row.length,fun k s s' f f' => ?_⟩
    have kept := (laid (alone (w.val.map final) (UScalar.val (ty := .U64) o.pages.load) file'.val) rfl rfl
      ⟨R.small,Nat.dvd_refl _,R.pages.1⟩).1.same.2 k (staged s) (staged s') (by simp [f]) (by simp [f'])
    exact ⟨kept.1,kept.2.1,kept.2.2.1⟩
  have aligns_ : ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' → s'.align = s.align := fun k s s' f f' =>
    ((laid (alone (w.val.map final) (UScalar.val (ty := .U64) o.pages.load) file'.val) rfl rfl
      ⟨R.small,Nat.dvd_refl _,R.pages.1⟩).1.same.2 k (staged s) (staged s') (by simp [f]) (by simp [f'])).2.2.2
  obtain ⟨r₃,outs₅,file₃,runU',placed⟩ := FilePlaces.placed ord file' power
  obtain ⟨rfl,rfl,rfl⟩ : r₃ = .Ok u₂ ∧ outs₅ = outs₄ ∧ file₃ = file₂ := by
    have := runU'.symm.trans runU
    simpa using this
  have placed := placed rfl
  have there : over filed (over unfiled outs₅) = outs₅ := over_over (fun _ => rfl) outs₅
  -- What `protected` answers.
  have range_ : (start.val = 0 ∧ length.val = 0 ∧ (c'.relro_start = none ∨ o.relro = false)) ∨ (c'.relro_start = some start ∧ o.relro = true ∧
      ((∀ a, c'.relro_start = some a → a.val ≤ c'.relro_end.val) → start.val + length.val = Mir.up c'.relro_end.val (UScalar.val (ty := .U64) o.pages.relro))) := by
    unfold «protected» at runP
    cases h : c'.relro_start with
    | none =>
      simp only [uncursor,h] at runP
      obtain ⟨rfl,rfl⟩ : 0#u64 = start ∧ 0#u64 = length := by simpa using runP
      exact .inl ⟨rfl,rfl,.inl rfl⟩
    | some x =>
      simp only [uncursor,h] at runP
      by_cases asked : o.relro = true
      swap
      · rw [ite_eq_right asked] at runP
        obtain ⟨rfl,rfl⟩ : 0#u64 = start ∧ 0#u64 = length := by simpa using runP
        exact .inl ⟨rfl,rfl,.inr (by simpa using asked)⟩
      rw [ite_eq_left asked] at runP
      obtain ⟨up,runU,runP⟩ := bound runP
      cases up with
      | none => simp [core.option.FromResidual.from_residual] at runP
      | some up =>
        have isU : up.val = Mir.up c'.relro_end.val (UScalar.val (ty := .U64) o.pages.relro) := by
          rcases SectionStep.alignUp o.pages.relro c'.relro_end R.pages.2.1 with ⟨z,e,is,-⟩|⟨e,-⟩
          · have e : ok (some up) = ok (some z) := runU.symm.trans e
            obtain rfl : up = z := by simpa using e
            exact is
          · have e : ok (some up) = ok none := runU.symm.trans e
            simp at e
        simp only [core.option.Try.branch,bind_ok] at runP
        have most := (aligned c'.relro_end.val _ (valid_pos R.pages.2.1)).1
        refine .inr ?_
        first
        | obtain ⟨d,sub_,runP⟩ := bound runP
          obtain ⟨rfl,rfl⟩ : x = start ∧ d = length := by simpa using runP
          refine ⟨rfl,asked,fun le => ?_⟩
          have le := le x rfl
          obtain ⟨z,a,b,e⟩ := Straight.minus64 up x (by omega)
          rw [a] at sub_
          obtain rfl := inj sub_
          omega
        | simp only [lift,bind_ok] at runP
          obtain ⟨rfl,rfl⟩ : x = start ∧ _ = length := by simpa using runP
          refine ⟨rfl,asked,fun le => ?_⟩
          have le := le x rfl
          obtain ⟨z,a,b,e⟩ := Straight.minus64 up x (by omega)
          rw [b]; omega
  have shields : Protected (ruled o bss) T order ss ss' (w.val.map final) ⟨start,spot,length⟩ := fun one sealed => by
    obtain ⟨r,lodged⟩ := protects rfl one sealed
    have page : 0 < UScalar.val (ty := .U64) o.pages.relro := valid_pos R.pages.2.1
    have L := (laid (alone (w.val.map final) (UScalar.val (ty := .U64) o.pages.load) file'.val) rfl rfl
      ⟨R.small,Nat.dvd_refl _,R.pages.1⟩).1
    have there {k : Nat} {s s' : Step.Section} (f : ss[k]? = some s) (f' : ss'[k]? = some s') (l : loaded s') (h : LoadBody.shielded (ruled o bss) T s) :
        Lives (staged s') := by
      obtain ⟨fl,ty,big⟩ := keeps.2 k s s' f f'
      refine ⟨(allocated_bit s').mp l,(overlay_bits s').mp ?_,by have := h.2.1; show 0 < s'.size.val; omega⟩
      rw [← h.1]; unfold LoadPlace.overlay LoadPlace.zero; rw [fl,ty]
    rcases range_ with ⟨z,z',off⟩|⟨is,-,stop⟩
    · refine ⟨⟨fun h => absurd z' h,fun i s s' f f' l h => ?_,fun _ _ _ _ _ _ _ _ h => absurd z' h⟩,fun h => absurd z' h⟩
      exfalso
      rcases off with off|off
      · exact (r.covers i s s' ⟨s',f',l⟩ f f' h).1 off
      · have := ((Bool.and_eq_true _ _).mp h.2.2).1
        rw [show (ruled o bss).relro = o.relro from rfl,off] at this; cases this
    have stop := stop r.low
    have reach : c'.relro_end.val ≤ start.val + length.val := by rw [stop]; exact (aligned _ _ page).1
    refine ⟨⟨fun _ => by show (start.val + length.val) % _ = 0; rw [stop]; exact (aligned _ _ page).2.1,fun i s s' f f' l h => ⟨?_,?_⟩,
      fun i s s' f f' l h live _ le => ?_⟩,fun _ => by
        show Lodged _ _ _ _ _ start.val (start.val + length.val)
        rw [stop]; exact lodged start is⟩
    · -- The range starts at the first section that it protects.
      obtain ⟨k,s₀,s₀',f₀,f₀',l₀,e,-,first_⟩ := starts rfl _ is
      show start.val ≤ _
      rw [e]
      rcases Nat.lt_trichotomy k i with lt|rfl|lt
      · have a := List.pairwise_iff_getElem.mp L.apart k i (by simpa using (List.getElem?_eq_some_iff.mp f₀').1) (by simpa using (List.getElem?_eq_some_iff.mp f').1) lt
        have e₁ : (ss'.map staged)[k]'(by simpa using (List.getElem?_eq_some_iff.mp f₀').1) = staged s₀' := by simp [(List.getElem?_eq_some_iff.mp f₀').2]
        have e₂ : (ss'.map staged)[i]'(by simpa using (List.getElem?_eq_some_iff.mp f').1) = staged s' := by simp [(List.getElem?_eq_some_iff.mp f').2]
        rw [e₁,e₂] at a
        have t := there f f' l h
        exact le_trans (Nat.le_add_right ..) (a t.1 l₀.2.1 t.2.1)
      · obtain rfl := Option.some.inj (f₀'.symm.trans f')
        exact le_rfl
      · obtain ⟨fl,-,-⟩ := keeps.2 i s s' f f'
        exact absurd h (first_ i s lt f (by rw [allocated_bit,← fl]; exact (allocated_bit s').mp l))
    · exact le_trans (r.covers i s s' ⟨s',f',l⟩ f f' h).2 reach
    · obtain ⟨-,n,small,lazy_,far⟩ := r.leaves i s s' start ⟨s',f',l⟩ f f' h live is le
      exact ⟨n,small,lazy_,by show start.val + length.val ≤ _; rw [stop]; exact far⟩
  refine ⟨outs',over unfiled outs₅,file',bss,ss',by rw [over_comp],⟨row',others,runB,padded,keeps,aligns_,isA ▸ near⟩,?off,?shields,by rw [there]; exact placed,fun a outputs segments ends paged heads => ?_⟩
  case off =>
    intro no
    rcases range_ with ⟨-,z,-⟩|⟨-,yes,-⟩
    · exact z
    · rw [no] at yes; cases yes
  case shields =>
    refine (congrArg (fun l => Protected (ruled o bss) T order ss ss' l ⟨start,spot,length⟩) ?_).mpr shields
    rw [vec_val,List.map_map]; rfl
  have segments : a.segments = w.val.map final := by
    rw [segments,vec_val,List.map_map]; rfl
  let a₀ : BaldStage.Addresses := { a with outputs := outs'.val.map staged }
  have same : Refiled (outs'.val.map staged) a.outputs := by rw [outputs]; exact moved placed
  have L := (laid a segments ends paged).1
  have L₀ := (laid a₀ segments ends ⟨paged.small,paged.divides,paged.valid⟩).1
  obtain ⟨down,-,close⟩ := down
  have sizes : size.val + base'.val = o.headers.val + o.base.val := sizes
  have covers : Covers order ss' a := by
    refine ⟨fun k x f on => ?_,fun x mem on => ?_,fun i id t h g => ?_,fun t mem l => ?_⟩
    · obtain ⟨t,g⟩ : ∃ t, outs'.val[k]? = some t := by
        have lt := (List.getElem?_eq_some_iff.mp f).1
        rw [same.1,List.length_map] at lt
        exact ⟨_,List.getElem?_eq_getElem lt⟩
      obtain ⟨e,-⟩ := same.2 k (staged t) x (by simp [g]) f
      have on : t.flags.val.testBit 1 := by rw [e] at on; exact on
      by_cases here : k ∈ order.val.map LoadBody.number
      · obtain ⟨i,h,-,q⟩ := N.at here
        obtain ⟨id,h,n⟩ : ∃ id, order.val[i]? = some id ∧ LoadBody.number id = k := by simpa using h
        exact ⟨i,id,t,h,n,q.trans g,(allocated_bit t).mpr on,e⟩
      · exact absurd (N.whole k t (by rw [← N.others.2 k here]; exact g) on) here
    · obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨t,g⟩ : ∃ t, outs'.val[k]? = some t := by
        have lt := (List.getElem?_eq_some_iff.mp f).1
        rw [same.1,List.length_map] at lt
        exact ⟨_,List.getElem?_eq_getElem lt⟩
      obtain ⟨e,still⟩ := same.2 k (staged t) x (by simp [g]) f
      have on : t.flags.val.testBit 1 := by rw [e] at on; exact on
      refine ⟨t,?_,(allocated_bit t).mpr on,e,fun l => still (by rw [e] at l; exact l)⟩
      by_cases here : k ∈ order.val.map LoadBody.number
      · obtain ⟨i,-,-,q⟩ := N.at here
        exact List.mem_of_getElem? (q.trans g)
      · exact absurd (N.whole k t (by rw [← N.others.2 k here]; exact g) on) here
    · have e := congrArg (·[i]?) N.after.row
      simp only [List.getElem?_map,h,g,Option.map_some] at e
      have e : outs'.val[LoadBody.number id]? = some t := Option.some.inj e
      obtain ⟨o,f⟩ : ∃ o, a.outputs[LoadBody.number id]? = some o := by
        have lt := (List.getElem?_eq_some_iff.mp e).1
        exact ⟨_,List.getElem?_eq_getElem (by rw [same.1,List.length_map]; exact lt)⟩
      exact ⟨o,f,(same.2 _ (staged t) o (by simp [e]) f).2⟩
    · have m : some t ∈ order.val.map fun id => outs'.val[LoadBody.number id]? := by rw [N.after.row]; exact List.mem_map_of_mem mem
      obtain ⟨id,-,e⟩ := List.mem_map.mp m
      obtain ⟨o,f⟩ : ∃ o, a.outputs[LoadBody.number id]? = some o := by
        have lt := (List.getElem?_eq_some_iff.mp e).1
        exact ⟨_,List.getElem?_eq_getElem (by rw [same.1,List.length_map]; exact lt)⟩
      exact ⟨o,List.mem_of_getElem? f,(same.2 _ (staged t) o (by simp [e]) f).1⟩
  refine ⟨refiled (sited N L₀ rfl (show a.headers ≤ size.val by omega)) same,⟨_,L⟩,covers,⟨L.pages,L.extent,fun some_ => ?front,fun o mem on _ => by
      obtain ⟨t,m,l,e,-⟩ := covers.listed o mem on
      have := near.level t m l
      rw [show o.addr = t.addr by rw [e]; rfl,show o.align = t.align by rw [e]; rfl]
      obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨s,f₀⟩ : ∃ s, ss[k]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← keeps.1]; exact (List.getElem?_eq_some_iff.mp f).1)⟩
      have pos : 0 < t.align.val := by rw [aligns_ k s t f₀ f]; exact valid_pos (R.usual.aligns s (List.mem_of_getElem? f₀))
      rw [Nat.max_eq_right pos]; exact this,fun o mem live => by
      obtain ⟨t,m,-,-,e⟩ := covers.listed o mem live.1
      have is := e live
      rw [is] at live ⊢
      exact L.wide (staged t) (List.mem_map_of_mem m) live.1 live.2.1 live.2.2⟩,?low,L.runs,(laid a segments ends paged).2.1,
    fun e => (laid a segments ends paged).2.2.1 (by show DefaultCalls.separate o.separate = _; rw [e]; rfl),fun ahead some_ => ?_,base'.val,down,close,?_⟩
  case low =>
    intro some_ g mg z
    rw [segments] at mg
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mg
    have := (fronted (by omega) (List.ne_nil_of_mem mx)).2 (by omega) x mx z
    have : (final x).vaddr.val ≤ base'.val := this
    omega
  case front =>
    have low : a.headers ≤ size.val := by omega
    obtain ⟨⟨g,m,z,big⟩,-⟩ := fronted (by omega) (fun e => some_ (by rw [segments,e]; rfl))
    exact ⟨final g,by rw [segments]; exact List.mem_map_of_mem m,z,Nat.le_trans low big⟩
  rotate_left
  · have both : ∀ x ∈ a.outputs, x.flags.val.testBit 1 → ∃ t ∈ ss', loaded t ∧ x = { staged t with offset := x.offset } := fun x mem on => by
      obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨t,g⟩ : ∃ t, outs'.val[k]? = some t := by
        have lt := (List.getElem?_eq_some_iff.mp f).1
        rw [same.1,List.length_map] at lt
        exact ⟨_,List.getElem?_eq_getElem lt⟩
      have e := (same.2 k (staged t) x (by simp [g]) f).1
      have on : t.flags.val.testBit 1 := by rw [e] at on; exact on
      refine ⟨t,?_,(allocated_bit t).mpr on,e⟩
      by_cases here : k ∈ order.val.map LoadBody.number
      · obtain ⟨i,-,-,q⟩ := N.at here
        exact List.mem_of_getElem? (q.trans g)
      · exact absurd (N.whole k t (by rw [← N.others.2 k here]; exact g) on) here
    have own (t : Step.Section) (m : t ∈ ss') (l : loaded t) (o_ : LoadPlace.overlay t = false) :
        base'.val ≤ t.addr.val ∧ t.addr.val + t.size.val ≤ c'.address.val := by
      obtain ⟨lo,hi⟩ := near.below t m l o_
      have lo : address.val ≤ t.addr.val := lo
      exact ⟨by omega,hi⟩
    refine ⟨fun h mem => (laid a segments ends paged).2.2.2 h mem,fun x mem takes => ?_,fun x mem on => ?_⟩
    · obtain ⟨t,m,l,e⟩ := both x mem takes.1
      rw [e] at takes ⊢
      exact own t m l ((overlay_bits t).mpr takes.2)
    · obtain ⟨t,m,l,e⟩ := both x mem on
      rw [e]
      show base'.val ≤ t.addr.val ∧ t.addr.val + t.size.val ≤ c'.address.val + ((ss.map LoadCosts.hang).sum + o.word.val)
      cases o_ : LoadPlace.overlay t with
      | false => have := own t m l o_; omega
      | true =>
        obtain ⟨h,all_,le⟩ := LoadCosts.hung (rules := ruled o bss) (order := order) (ss := ss) R.row.once
        obtain ⟨lo,hi⟩ := near.hangs h all_ t m l o_
        have lo : address.val ≤ t.addr.val := lo
        have hi : t.addr.val + t.size.val ≤ c'.address.val + LoadBody.upTo h ss.length := hi
        have le : LoadBody.upTo h ss.length ≤ (ss.map LoadCosts.hang).sum + o.word.val := le
        omega
  have some_ : length.val ≠ 0 := some_
  -- A range with bytes starts where the layout said.
  have from_ : c'.relro_start = some start := by
    unfold «protected» at runP
    cases h : c'.relro_start with
    | none =>
      simp only [uncursor,h] at runP
      obtain ⟨rfl,rfl⟩ : 0#u64 = start ∧ 0#u64 = length := by simpa using runP
      exact absurd rfl some_
    | some x =>
      simp only [uncursor,h] at runP
      by_cases asked : o.relro = true
      swap
      · rw [ite_eq_right asked] at runP
        obtain ⟨rfl,rfl⟩ : 0#u64 = start ∧ 0#u64 = length := by simpa using runP
        exact absurd rfl some_
      rw [ite_eq_left asked] at runP
      obtain ⟨up,-,runP⟩ := bound runP
      cases up with
      | none => simp [core.option.FromResidual.from_residual] at runP
      | some up =>
        simp only [core.option.Try.branch,bind_ok] at runP
        first
        | obtain ⟨d,-,runP⟩ := bound runP
          obtain ⟨rfl,-⟩ : x = start ∧ d = length := by simpa using runP
          rfl
        | simp only [lift,bind_ok] at runP
          obtain ⟨rfl,-⟩ : x = start ∧ _ = length := by simpa using runP
          rfl
  have listed : RelroPlace.Listed outs' ss' := fun s mem lives => by
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
    by_cases here : k ∈ order.val.map LoadBody.number
    · obtain ⟨i,-,-,q⟩ := N.at here
      exact List.mem_of_getElem? (q.trans f)
    · exact absurd (N.whole k s (by rw [← N.others.2 k here]; exact f) lives.1) here
  have among : ∀ s ∈ ss', s ∈ outs'.val := fun s mem => by
    have m : some s ∈ order.val.map fun id => outs'.val[LoadBody.number id]? := by rw [N.after.row]; exact List.mem_map_of_mem mem
    obtain ⟨id,-,e⟩ := List.mem_map.mp m
    exact List.mem_of_getElem? e
  obtain ⟨k,s,s',-,at',live,e,-⟩ := starts rfl _ from_
  obtain ⟨p,runS',held,all_⟩ := RelroPlace.placed outs' ss' listed among L (by rw [ends]; scalar_tac) start base' (staged s')
    (List.mem_map_of_mem (List.mem_of_getElem? at')) live e
  obtain rfl : p = spot := by simpa using runS'.symm.trans runS
  have page : 0 < a.page := valid_pos paged.valid
  refine ⟨fun x mem lives below => ?_,held,all_⟩
  obtain ⟨n,f⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨y,f₀,-,keep⟩ := same.back f
  obtain rfl := keep lives
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? f₀)
  exact RelroPlace.alone ahead starts rfl from_ L page (staged t) (List.mem_map_of_mem (listed t mt lives)) lives below

#print axioms assigned
end DefaultStage
