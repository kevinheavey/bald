import PlacesExample
import RankLink
import PaddedBss
import LoadCosts
import HeadStage
import RelroPlace
import WindowStage

/-! Theorems about single output sections and about the loop that places them, for the sections of `SampleSections` and the places of `PlacesExample`. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic.Merge NameTests
set_option maxRecDepth 100000
namespace StepExample
open Sample PlacesExample LoadStage LayoutStage

/-! ## Names -/

/-- GNU mode on x86-64. -/
def ranks : relro.RankRules := {lld := false,now := false,scripted := false,ppc64 := false,ppc32 := false,aarch64 := false}

/-- `.bss` keeps its rank 42, isn't protected, and has no header of a lazy GOT. -/
theorem example_bss : Gives (fun v => v.val = 42) (relro.linked_rank 42#u32 bss.name bss.flags bss.sh_type ranks) ∧ relro.in_relro_for bss false false = ok false ∧
    relro.has_lazy_header bss = ok false := by
  refine ⟨?_,RelroNames.bss_free bss false names.2.2.2.2 (by decide),no_header rfl rfl⟩
  obtain ⟨v,run,is⟩ := RankLink.linked_exact (now := false) (rules := ranks) ⟨rfl,rfl,rfl,rfl,rfl⟩ 42#u32 bss.name bss.flags bss.sh_type
  exact ⟨v,run,is.trans (by rw [names.2.2.2.2]; decide)⟩

/-! ## The loop -/

def rules (word : Std.U64) (b : Option Std.Usize) : plain.Rules := {pages := ⟨4096#u64,4096#u64⟩,separate := .Code,relro := true,lazy := 0#u64,bss := b,word,apart := false}
/-- RELRO protects the thread-local data. -/
def traits (s : Step.Section) : plain.Traits := ⟨s.flags.val.testBit 10,false⟩

theorem example_costs : (∃ h, LoadBody.Hung (rules 8#u64 (some 4#usize)) order outs.val (fun _ => True) h ∧ LoadBody.upTo h 5 ≤ 8) ∧
    LoadBody.spent (rules 8#u64 (some 4#usize)) traits order outs.val 0 5 ≤ 4260 + 68 + 8 + 4096 := by
  obtain ⟨h,hung,most⟩ := LoadCosts.hung (rules := rules 8#u64 (some 4#usize)) (order := order) (ss := outs.val) (by decide)
  refine ⟨⟨h,hung,most.trans (by decide +kernel)⟩,(LoadCosts.total (by decide) fun i j a b => ?_).trans (by decide +kernel)⟩
  -- RELRO ends once, before `.data`.
  have third {i : Nat} (a : LoadCosts.Leaves (rules 8#u64 (some 4#usize)) traits outs.val i) : i = 3 := by
    obtain ⟨s,at_,-,j,t,-,lt,there,shield,none_⟩ := a
    have at_two : j = 2 := by
      have thread : (traits t).relro = true := by have := shield.2; revert this; simp [rules]
      have only_ : ∀ k : Fin 5, (traits (outs.val[k.val]'k.isLt)).relro = true → k.val = 2 := by decide +kernel
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp there
      exact only_ ⟨j,h⟩ thread
    subst at_two
    by_contra other
    have small : i < 5 := (List.getElem?_eq_some_iff.mp at_).1
    exact none_ 3 data (by omega) (by omega) rfl ⟨by decide,by decide⟩
  exact (third a).trans (third b).symm

/-- Only `.bss` is padded. -/
theorem example_padded : plain.padded_bss outs 8#u64 = ok (some 4#usize) ∧ ∀ i s, LoadBody.grows (rules 8#u64 (some 4#usize)) order i → outs.val[i]? = some s → bytes s.name = str ".bss" := by
  obtain ⟨r,run,-,first⟩ := PaddedBss.found outs 8#u64
  have first := first (by decide)
  have five_ : ∀ k : Fin 5, PaddedBss.Bss (outs.val[k.val]'k.isLt) ↔ k.val = 4 := by unfold PaddedBss.Bss; decide +kernel
  have is : r = some 4#usize := by
    cases r with
    | none => exact absurd ((five_ 4).mpr rfl) (first.2 rfl bss (by rw [outs_]; simp))
    | some i =>
      obtain ⟨s,at_,own,-⟩ := first.1 i rfl
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp at_
      exact congrArg some (UScalar.eq_of_val_eq ((five_ ⟨i.val,h⟩).mp own))
  exact ⟨is ▸ run,fun i s g f => PaddedBss.named ordered (rules := rules 8#u64 (some 4#usize)) (is ▸ run) g f⟩

/-! ## RELRO -/

/-- The loop before and after the sections. RELRO starts at the thread-local data. -/
def before : plain.Cursor := ⟨4194872#u64,568#u64,none,0#u64⟩
def after : plain.Cursor := ⟨4210720#u64,12312#u64,some 4206584#u64,4206592#u64⟩

theorem ahead : RelroPlace.Ahead (rules 0#u64 none) traits outs.val placed := by
  have guarded (s : Step.Section) : LoadPlace.Guarded (rules 0#u64 none) (traits s) ↔ s.flags.val.testBit 10 = true := by simp [LoadPlace.Guarded,rules,traits]
  refine ⟨each (fun _ h => ?_) (fun _ h => ?_) (fun _ _ => by decide) (fun _ h => ?_) (fun _ h => ?_),fun i j s t lt f g _ _ w h => ?_,fun i s s' f g _ => ?_⟩
  · exact absurd ((guarded _).mp h) (by decide)
  · exact absurd ((guarded _).mp h) (by decide)
  · exact absurd ((guarded _).mp h) (by decide)
  · exact absurd ((guarded _).mp h) (by decide)
  · have thread : ∀ k : Fin 5, (outs.val[k.val]'k.isLt).flags.val.testBit 10 = true → k.val = 2 := by decide +kernel
    have write : ∀ k : Fin 5, (outs.val[k.val]'k.isLt).flags.val.testBit 0 = true → 2 ≤ k.val := by decide +kernel
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp f
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp g
    have x : j = 2 := thread ⟨j,hj⟩ ((guarded _).mp h)
    have y : 2 ≤ i := write ⟨i,hi⟩ w
    omega
  · rcases i with _ | _ | _ | _ | _ | i <;> first | (cases f; cases g; rfl) | (cases f)

theorem starts : Starts (rules 0#u64 none) traits outs.val placed before after := by
  intro _ x is
  cases is
  refine ⟨2,tdata,settled tdata 4206584#u64 12280#u64,rfl,rfl,by decide +kernel,rfl,.inl (by decide +kernel),fun j t lt f _ => ?_⟩
  rcases j with _ | _ | j
  · cases f; exact fun h => absurd h.2.2 (by decide +kernel)
  · cases f; exact fun h => absurd h.2.2 (by decide +kernel)
  · omega

/-- **What is loaded before RELRO ends on an earlier page**, and RELRO is at offset 12280 of the file. -/
theorem example_relro : (∀ o ∈ placed.map staged, Lives o → o.addr.val < 4206584 → o.addr.val + o.size.val ≤ 4206584 / 4096 * 4096) ∧
    ∃ r, relro.file_offset outs' 4206584#u64 4194304#u64 = ok r ∧ ∀ h ∈ addresses.loads, h.segment.vaddr ≤ 4206584 → 4206584 < h.segment.vaddr + h.segment.filesz →
      r.val + h.segment.vaddr = h.segment.offset + 4206584 := by
  refine ⟨RelroPlace.alone ahead starts rfl rfl laid (by decide),?_⟩
  obtain ⟨r,run,-,is⟩ := RelroPlace.placed outs' placed (fun s m _ => m) (fun s m => m) laid (by show 12312 ≤ U64.max; scalar_tac) 4206584#u64 4194304#u64 (staged (settled tdata 4206584#u64 12280#u64))
    (by simp [placed]) (by decide +kernel) rfl
  exact ⟨r,run,is⟩

/-! ## One step -/

/-- `.data` after the thread-local data. -/
def step : Step := ⟨data,.Normal,4096#u64,false,4206584#u64,12280#u64,4206592#u64,12288#u64,some 4206584#u64,4206592#u64,false,true,none⟩

theorem coherent : Relr.Dynamic.Place.Coherent (SectionStep.config step) (SectionStep.cursors step) := by unfold Relr.Dynamic.Place.Coherent; decide +kernel

theorem example_step : ∃ t, place_label step false = ok (some (),t) ∧ t.section.addr = 4206592#u64 ∧ t.address.val = 4206616 ∧
    Relr.Dynamic.Place.Monotone (SectionStep.cursors step) (SectionStep.cursors t) := by
  obtain ⟨t,run,at_,-,stop,-⟩ := SectionStep.lands_at_cursors step (by decide) (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide)
  exact ⟨t,run,at_,stop,(SectionStep.placed_safely step t false (by decide) coherent run).2.2.2.2⟩

/-! ## The headers and the first LOAD -/

def grouping : bald_layout_segments.Grouping := {lld := false,scriptless := true,rosegment := true,xosegment := false,inserted := false}

/-- The order of the sections is one that the loop can use. -/
theorem usual : Usual outs.val := by
  have all_ : ∀ s ∈ outs.val, loaded s := each rfl rfl rfl rfl rfl
  refine ⟨by decide +kernel,fun i j s t _ f _ _ => all_ s (List.mem_of_getElem? f),each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,fun i j s t lt f g _ z _ => ?_⟩
  any_goals first | exact fun _ h => absurd h (by decide +kernel) | exact fun _ _ => (by decide +kernel)
  have zero : ∀ k : Fin 5, LoadPlace.zero (outs.val[k.val]'k.isLt) = true → k.val = 4 := by decide +kernel
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp f
  have x : i = 4 := zero ⟨i,hi⟩ z
  have : j < 5 := (List.getElem?_eq_some_iff.mp g).1
  omega

/-- **The step that opens the LOADs and places the sections runs.** -/
theorem example_headed : ∃ v g res outs₂ segs base c,
    bald_layout_segments.default_segments (over grouped outs) order grouping = ok v ∧
      plain.layout_with_headers outs order g 4194304#u64 ⟨4194872#u64,568#u64,none,0#u64⟩ (rules 8#u64 (some 4#usize)) false = ok (res,outs₂,segs,base,c) := by
  obtain ⟨T,-,tests⟩ := RelroTests.tests false
  obtain ⟨v,run,rest⟩ := HeadStage.headed false outs order outs.val ordered usual grouping rfl rfl (rules 8#u64 (some 4#usize)) ⟨by decide,by decide,by decide⟩ (by decide)
    4194304#u64 568#u64 ⟨4194872#u64,568#u64,none,0#u64⟩ (by decide) (by rw [outs_]; simp) (by show 5 < _; scalar_tac) T tests
  obtain ⟨res,outs₂,segs,base,c,size,run',-⟩ := rest (.from (v.val.map opened) (by simp)) (by simp)
  exact ⟨v,_,res,outs₂,segs,base,c,run,run'⟩

/-! ## Unwind tables -/

/-- `.eh_frame_hdr` before `.eh_frame`, in the first LOAD. -/
def tables : List Out.Section := [{staged (settled note 4194872#u64 568#u64) with sh_type := 1#u32},{staged (settled note 4194904#u64 600#u64) with sh_type := 1#u32}]
def framed : BaldStage.Addresses := {addresses with outputs := tables,segments := [⟨4#u32,0#usize,0#usize,4194304#u64,4194304#u64,0#u64,632#u64,632#u64,4096#u64⟩],finish := 632}

theorem pair {P : Nat → Out.Section → Prop} (a : P 0 tables[0]) (b : P 1 tables[1]) : ∀ (k : Nat) o, tables[k]? = some o → P k o := by
  intro k o f
  rcases k with _ | _ | k
  · cases f; exact a
  · cases f; exact b
  · simp [tables] at f

theorem sited : Sited tables framed where
  same := ⟨rfl,fun k o o' f f' => by obtain rfl := Option.some.inj (f.symm.trans f'); exact ⟨rfl,rfl,Nat.le_refl _,Nat.dvd_refl _⟩⟩
  aligned := by decide +kernel
  carried := by decide +kernel
  apart := fun i j o o' ne f f' _ _ => by
    have low := (List.getElem?_eq_some_iff.mp f).1
    have low' := (List.getElem?_eq_some_iff.mp f').1
    have both : framed.outputs.length = 2 := rfl
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    all_goals first
      | exact absurd rfl ne
      | (cases f; cases f'; decide +kernel)
      | omega
  files := fun k i zone => by
    obtain ⟨o,f,_,_,lo,hi⟩ := zone
    have both := pair (P := fun k o => 568 + 32 * k = o.offset.val ∧ o.size.val = 32 ∧ k < 2) (by decide +kernel) (by decide +kernel)
    obtain ⟨a,b,c⟩ := both k o f
    refine ⟨show 568 ≤ i by omega,show i < 632 by omega,fun n ne ⟨u,g,_,_,lo',hi'⟩ => ?_⟩
    obtain ⟨a',b',c'⟩ := both n u g
    omega
  segments := by decide +kernel
  order := by decide +kernel

/-- The sections of the layout: only the numbers of the two tables matter here. -/
def two : BaldStage.Sections := ⟨tables,fun _ _ => none,[],fun _ => [],[],[0,1],none,[]⟩

theorem example_framed : BaldStage.Framed two framed ⟨4#u32,0#usize,0#usize,4194904#u64,4194904#u64,600#u64,32#u64,32#u64,4#u64⟩ tables[0] tables[1] :=
  LayoutStage.framed (LayoutStage.refiled (l := tables) sited ⟨rfl,fun k o o' f f' => by obtain rfl := Option.some.inj (f.symm.trans f'); exact ⟨rfl,fun _ => rfl⟩⟩) (i := 0) (j := 1) (by decide) rfl rfl rfl (by decide +kernel) ⟨rfl,rfl,rfl,rfl⟩

/-! ## Thread-local data -/

/-- `has_tls_sections_in` sees `.tdata`. -/
theorem example_reserved : bald_layout_segments.has_tls_sections_in (over grouped outs) false = ok true := by
  have run := Relr.Dynamic.TlsLayout.Extracted.reservation (over grouped outs) false
  rw [TlsStage.reserved run (s := grouped tdata) (by show grouped tdata ∈ List.map grouped outs.val; exact List.mem_map_of_mem (by rw [outs_]; simp)) (by decide +kernel) (.inl (by decide +kernel))] at run
  exact run

/-! ## The room that a program may take -/

open LinkObjects (Part)

/-- One input for each output section. -/
def object : LinkResolve.Object := {groups := [],defs := [],required := [],fileSlot := some 0,visibility := [],properties := [],ordinaryGroups := [],undefined := [],linkonce := {}}
def part (id size align : Nat) (s : Step.Section) : Part :=
  ⟨⟨object,id,[],false,false,[],none⟩,size,s.flags.val,s.sh_type.val == 8,bytes s.name,align,[],0,[],false,none⟩
def parts : List Part := [part 0 32 4 note,part 1 100 16 text,part 2 8 8 tdata,part 3 24 8 data,part 4 4096 32 bss]
def kept_ : BaldStage.Plan := ⟨[],[],[],[],fun id => (id,0)⟩

/-- **The sizes of the sections come from their inputs**, and everything that is loaded is close to the base. -/
theorem example_window : ((outs.val.map (·.size.val)).sum ≤ (parts.map fun p => 2 * p.size + max 1 p.alignment).sum + 0 ∧
      (outs.val.map (·.align.val)).sum ≤ (parts.map fun p => max 1 p.alignment).sum + 0) ∧
    WindowStage.Window addresses kept_ parts 4194304 (4210720 + 0 + 32) := by
  have held : Held 4194304 4210720 0 addresses := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  refine ⟨?_,WindowStage.window held parts ?_ (by decide +kernel) (fun o mo tls some_ => ?_) (by decide) (by decide)⟩
  · refine WindowStage.sums (held := parts.map fun p => ([p],0)) ?_ (.refl _)
    rw [outs_]
    exact .cons ⟨by decide,.inl ⟨_,List.mem_cons_self,by decide⟩⟩ (.cons ⟨by decide,.inl ⟨_,List.mem_cons_self,by decide⟩⟩ (.cons ⟨by decide,.inl ⟨_,List.mem_cons_self,by decide⟩⟩
      (.cons ⟨by decide,.inl ⟨_,List.mem_cons_self,by decide⟩⟩ (.cons ⟨by decide,.inl ⟨_,List.mem_cons_self,by decide⟩⟩ .nil))))
  · have loaded_ : ∀ o ∈ addresses.outputs, o.flags.val.testBit 1 := by decide +kernel
    exact fun p _ o f => loaded_ o (List.mem_of_getElem? f)
  · have thread : ∀ o ∈ addresses.outputs, o.flags.val.testBit 10 → o.align.val = 2^3 ∧ o.flags.val.testBit 1 := by decide +kernel
    obtain ⟨x,y⟩ := thread o mo tls
    exact ⟨y,⟨3,x⟩,by rw [x]; decide⟩

/-- The program of these parts, and a command without files. -/
def job : LinkObjects.Job := {source := ⟨⟨[],[],.lazy⟩,[],[],false,[]⟩,parts,start := ⟨0,0,0,0,0,0,none⟩,options := {},absolute := []}
def demand : BaldStage.Demand := {mode := .ordinary,request := {regular := []},index := false,named := []}

/-- The program stays within the room that the claim gives it. -/
theorem example_room : 4210720 + ((outs.val.map LoadCosts.hang).sum + 8) + 32 ≤ 4194304 + LinkReference.Equivalence.room demand job := by
  obtain ⟨sizes,aligns⟩ := example_window.1
  refine WindowStage.sparing (rules 8#u64 (some 4#usize)) traits (base := 4194304) (headers := 568) (extra := 0) (ps := parts) ?_ ?_ sizes aligns ?_ (Nat.le_add_left _ _) ?_
  all_goals decide +kernel

#print axioms example_bss
#print axioms example_costs
#print axioms example_padded
#print axioms example_relro
#print axioms example_step
#print axioms example_headed
#print axioms example_framed
#print axioms example_reserved
#print axioms example_window
#print axioms example_room
end StepExample
