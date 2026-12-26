import OrdinaryStage
import DynOrderInputs

/-! From the outputs of stages 83 and 84 to the input of ordinary ordering.
Use the joined permissions of a nonempty part, including a divided one. Only
sections without such a part need an independent permission and storage check. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic.Merge NameTests LoadStage
open LinkObjects LinkReference
namespace StageOrderInputs

def key (s : Step.Section) := OrderInputs.key (bytes s.name) s.flags.val s.sh_type.val

/-- Profile before consulting the output flags. The part supplies the access, TLS
bit and storage, while the output supplies its final name and note type. -/
def FromPart (g : BaldStage.Plan) (t : BaldStage.Target) (s : Step.Section) (u : Bool) (p : Part) :=
  OrderInputs.Profile (bytes s.name) (partPermissions (Named.joined (g.cut t).parts g.joined p))
    (isTls p.flags) p.zeroFill (s.sh_type.val == 7) u

def Own (s : Step.Section) (u : Bool) :=
  OrderInputs.Profile (bytes s.name) (BaldStage.access s.flags.val) (isTls s.flags.val)
    (s.sh_type.val == 8) (s.sh_type.val == 7) u

def Contributor (g : BaldStage.Plan) (t : BaldStage.Target) (i : Nat) (p : Part) :=
  p ∈ g.parts t ∧ (g.place p.block.id).1 = i ∧ 0 < p.size

structure Facts (g : BaldStage.Plan) (t : BaldStage.Target) (outs : Slice Step.Section) (u : Step.Section → Bool) : Prop where
  room : outs.val.length < Std.U32.max
  script : ∀ s ∈ outs.val, s.script_command = none
  metadata : ∀ s ∈ outs.val, OrderInputs.Metadata (bytes s.name) s.flags.val (u s)
  tables : ∀ s ∈ outs.val, bald_layout_builtin_order.unwind_place false s.name ≠ ok none → u s
  slots : ∀ s ∈ outs.val, bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok true →
    bytes s.name ∈ RelroNames.got
  got : ∀ s ∈ outs.val, bytes s.name = str ".got.plt" → s.flags.val &&& 0x81000000 = 0
  parts : ∀ (i : Nat) s, outs.val[i]? = some s → ∀ p, Contributor g t i p → FromPart g t s (u s) p
  other : ∀ (i : Nat) s, outs.val[i]? = some s → loaded s → (¬ ∃ p, Contributor g t i p) → Own s (u s)

variable {σ : Type} [bald_output_apply_types.Foreign σ] {d : BaldStage.Demand} {sizes : List Nat}
  {sections : BaldStage.Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ}
  {t : BaldStage.Target} {g : BaldStage.Plan} {outs : Slice Step.Section} {u : Step.Section → Bool}

def Headers (outs : Slice Step.Section) (u : Step.Section → Bool) :=
  ∀ s ∈ outs.val, OrderInputs.Header (bytes s.name) s.flags.val s.sh_type.val (u s)

private theorem partFits (a : BaldStage.Arranged d sizes sections m b t g) (merged : BaldStage.Merged sections m b t g)
    (p : Part) (mp : p ∈ g.parts t) : BaldStage.Fits sections g (g.cut t).parts p := by
  by_cases div : g.divided p.block.id
  · exact merged.fits p mp div
  · exact a.fits p mp div

theorem fromStages (a : BaldStage.Arranged d sizes sections m b t g) (merged : BaldStage.Merged sections m b t g)
    (same : sections.outputs = outs.val.map staged) (facts : Facts g t outs u) : Headers outs u := by
  intro s mem
  obtain ⟨i,f⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨facts.metadata s mem,fun live => ?_⟩
  by_cases has : ∃ p, Contributor g t i p
  rotate_left
  · exact facts.other i s f ((allocated_bit s).mpr live) has
  obtain ⟨p,h⟩ := has
  have fits := partFits a merged p h.1
  have at_ : sections.outputs[(g.place p.block.id).1]? = some (staged s) := by
    rw [same,h.2.1,List.getElem?_map,f,Option.map_some]
  obtain ⟨o,found,_,_,_,positive⟩ := fits.inside
  rw [Option.some.inj (found.symm.trans at_)] at positive
  obtain ⟨access,zero⟩ := positive h.2.2
  have tls := (fits.memory _ at_).2
  have z : p.zeroFill = (s.sh_type.val == 8) := Bool.eq_iff_iff.mpr (by rw [beq_iff_eq]; exact zero)
  have profile := facts.parts i s f p h
  unfold FromPart at profile
  rw [access,← tls,z] at profile
  exact profile

private theorem plain {s : Step.Section} {table : Bool}
    (h : OrderInputs.Header (bytes s.name) s.flags.val s.sh_type.val table)
    (none_ : s.script_command = none)
    (slots : bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok true →
      bytes s.name ∈ RelroNames.got) (now : Bool) : RankFits.Plain now s := by
  obtain ⟨lazy,_,_,run,rfl⟩ := RelroNames.kept_exact s now
  obtain ⟨lazy',_,_,header,rfl⟩ := RelroNames.header_exact s none_
  refine ⟨none_,?_,?_,fun t => ⟨(OrderInputs.thread h t).1,(OrderInputs.thread h t).2.1⟩,
    fun t => (OrderInputs.thread h t).2.2.1,?_,slots,fun p => OrderInputs.code h (.inr p)⟩
  · intro test
    rcases test with k|k
    · have p := OrderInputs.protectedData h now lazy s.rank.val (.inl (RankFits.same (run.symm.trans k)))
      exact ⟨p.1,p.2.1,p.2.2.1⟩
    · have p := OrderInputs.protectedData h now lazy' s.rank.val (.inr (RankFits.same (header.symm.trans k)))
      exact ⟨p.1,p.2.1,p.2.2.1⟩
  · intro k
    exact (OrderInputs.protectedData h now lazy s.rank.val (.inl (RankFits.same (run.symm.trans k)))).2.2.2
  · intro w p
    rw [(OrderInputs.code h (.inl p)).2.1] at w
    contradiction

private theorem off {f mask : Std.U64} {k : Nat} (bit : mask.val = 2^k) (h : f.val.testBit k = false) :
    f &&& mask = 0#u64 := by
  rw [← bne_eq_false_iff_eq,SectionStep.flag f mask k bit,h]

def Binned (outs : Slice Step.Section) :=
  OrderInputs.Bins (outs.val.map key) (outs.val.map (·.align.val))

theorem inputs (bins : Binned outs) (facts : Facts g t outs u) (headers : Headers outs u) (now : Bool) :
    DefaultOrder.Inputs now outs := by
  refine ⟨Nat.le_of_lt facts.room,fun s m => (SectionStep.powerOfTwo _ (by exact UScalar.hBounds s.align)).mp (bins.powers _ (List.mem_map_of_mem m)),
    fun s m => ?_,fun s m r _ => plain (s := {s with rank := r}) (headers s m) (facts.script s m) (facts.slots s m) now,
    fun s m l n => ?_,fun s m l ro => ?_,fun s m l n => ?_,fun s m l _ table => ?_⟩
  · have sound := OrderInputs.sound (headers s m)
    constructor
    · intro a z
      apply bne_iff_ne.mp
      rw [SectionStep.flag _ _ 0 rfl]
      exact (sound ((allocated_bit s).mp ((OrderStage.memory s).mp a))).1 ((UScalar.eq_equiv _ _).mp z)
    · intro a w
      apply off (k := 2) rfl
      have bit := bne_iff_ne.mpr w
      rw [SectionStep.flag _ _ 0 rfl] at bit
      exact (sound ((allocated_bit s).mp ((OrderStage.memory s).mp a))).2 bit
  · exact off (k := 0) rfl (OrderInputs.readOnly (headers s m) ((allocated_bit s).mp l) (.inl ((UScalar.eq_equiv _ _).mp n))).1
  · have p := OrderInputs.readOnly (headers s m) ((allocated_bit s).mp l) (.inr (.inl ro))
    exact ⟨off (k := 0) rfl p.1,off (k := 2) rfl p.2⟩
  · exact off (k := 2) rfl (OrderInputs.readOnly (headers s m) ((allocated_bit s).mp l) (.inl ((UScalar.eq_equiv _ _).mp n))).2
  · have a := (allocated_bit s).mp l
    have e := facts.tables s m table
    exact ⟨off (k := 2) rfl (OrderInputs.readOnly (headers s m) a (.inr (.inr e))).2,
      OrderInputs.tableRank (headers s m) a e now⟩

/-- The binner gives distinct keys and power-of-two alignments (BinRows.orderBins). Later additions must preserve
that fact. This supplies Ready.alone, used by OrdinaryStage.placed for OrderNotes.ahead. -/
theorem readyFromStages (a : BaldStage.Arranged d sizes sections m b t g) (merged : BaldStage.Merged sections m b t g)
    (same : sections.outputs = outs.val.map staged) (facts : Facts g t outs u)
    (bins : Binned outs) (live : ∃ p, p ∈ g.parts t)
    {link : bald_layout_default_addresses.Link} {o : bald_layout_default_addresses.Options} {r : bald_layout_segments.Grouping}
    (made : bald_layout_default_addresses.options link (over DefaultCalls.given outs) = ok (some o))
    (page : 4096 ∣ link.page.val) (word : Relr.Dynamic.Place.valid link.word.val)
    (grouping : r.inserted = false ∧ r.rosegment = true) : OrdinaryStage.Ready link.now outs o r := by
  have h := fromStages a merged same facts
  refine OrdinaryStage.ready made page word (inputs bins facts h _) ?_ facts.room ?_ ?_ ?_ grouping
  · obtain ⟨p,mp⟩ := live
    obtain ⟨o,f,_⟩ := (partFits a merged p mp).inside
    intro empty
    simp [same,empty] at f
  · intro i j s t ne f g x y
    have canonical {k : Nat} {v : Step.Section} (at_ : outs.val[k]? = some v) (name_ : bytes v.name = str ".got.plt") :
        (outs.val.map key)[k]? = some (OrderInputs.key (str ".got.plt") 3 1) := by
      have mem := List.mem_of_getElem? at_
      rw [List.getElem?_map,at_,Option.map_some,key,OrderInputs.gotKey (h v mem) (facts.got v mem name_) name_]
    exact ne (OrderInputs.oneGot bins.distinct (canonical f x) (canonical g y))
  · exact fun s m p => (OrderInputs.code (h s m) (.inl p)).2.1
  · intro s m name_
    cases e : s.flags.val.testBit 10
    · rfl
    · exact absurd name_ (OrderInputs.thread (h s m) e).2.2.2

#print axioms fromStages
#print axioms inputs
#print axioms readyFromStages
end StageOrderInputs
