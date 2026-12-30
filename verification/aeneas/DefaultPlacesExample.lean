import DefaultOrderExample
import OrdinaryStage
import LayoutUse
import LayoutEnds
import StageOrderInputs
import OrdinaryOptions
import ProgramExample
import SectionSortExample

/-! The options of an ordinary link for the sections of `SampleSections`, and what their order and their places say. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
set_option maxRecDepth 4000
namespace DefaultPlacesExample
open LoadStage LayoutStage OrdinaryStage Sample DefaultOrderExample
open LayoutPlaces (Use)
open SectionSortExample (ranked)

/-- A link at the usual address, with RELRO and pages of 4096 bytes. -/
def options (now : Bool) : bald_layout_default_addresses.Options :=
  { base := 4194304#u64, headers := 568#u64, pages := ⟨4096#u64,4096#u64⟩, separate := .Code, relro := true, lazy := if now then 0#u64 else 24#u64, word := 8#u64
    apart := false, now }
def grouping : bald_layout_segments.Grouping := { lld := false, scriptless := true, rosegment := true, xosegment := false, inserted := false }

theorem ready (now : Bool) : Ready now outs (options now) grouping := by
  obtain ⟨a,b,c,d,e⟩ := names
  have few : outs.val.length = 5 := by rw [outs_]; rfl
  refine ⟨inputs now,by rw [outs_]; simp,by rw [few]; scalar_tac,fun i j s t _ f _ n => ?_,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,rfl,⟨rfl,rfl⟩,by exact (by decide : valid 4096 ∧ valid 4096 ∧ valid 8),by exact (by decide : 4096 ∣ 4096)⟩
  · revert n
    refine each (P := fun s => bytes s.name = str ".got.plt" → _) ?_ ?_ ?_ ?_ ?_ s (List.mem_of_getElem? f)
    · rw [a]; exact fun h => absurd h (by decide)
    · rw [b]; exact fun h => absurd h (by decide)
    · rw [c]; exact fun h => absurd h (by decide)
    · rw [d]; exact fun h => absurd h (by decide)
    · rw [e]; exact fun h => absurd h (by decide)
  · exact fun _ => by decide
  · exact fun _ => by decide
  · rw [c]; exact fun h => absurd h (by decide)
  · rw [d]; exact fun h => absurd h (by decide)
  · rw [e]; exact fun h => absurd h (by decide)
  all_goals first
    | exact fun _ => by decide
    | (rw [c]; exact fun h => absurd h (by decide))

/-- **The sections get their places**: whenever the two functions return, all is where stage 85 wants it. -/
theorem example_placed (now shared : Bool) : ∃ (order : alloc.vec.Vec OrderCalls.Given.Id) (outs' : Slice Step.Section),
    bald_layout_default_order.arrange (σ := Unit) ranks (over OrderCalls.given outs) (link now) 62#u16 shared () = ok (order,over OrderCalls.given outs') ∧
    ∀ (v : alloc.vec.Vec Seg.Segment) (g : alloc.vec.Vec DefaultCalls.Given.Segment) A outs₂,
      bald_layout_segments.default_segments (over grouped outs') order.slice grouping = ok v → g.val = v.val.map DefaultCalls.back →
      bald_layout_default_addresses.assign (σ := Unit) (over DefaultCalls.given outs') order.slice g (options now) = ok (.Ok A,outs₂) → A.memory.val < 2^47 →
      ∃ (final_ : Slice Step.Section) (finish : Std.U64), outs₂ = over DefaultCalls.given final_ ∧
        ∀ a : BaldStage.Addresses, a.outputs = final_.val.map staged → a.segments = A.segments.val.map (fun g => final (DefaultCalls.mapped g)) → a.finish = finish.val →
          Paged a (UScalar.val (ty := .U64) (options now).pages.load) → a.headers ≤ (options now).headers.val → Sited (outs.val.map staged) a ∧ Alone a := by
  obtain ⟨T,-,tests⟩ := RelroTests.tests now
  obtain ⟨order,outs',run,rest⟩ := placed (σ := Unit) ⟨⟨_,rfl⟩⟩ (link := link now) ⟨rfl,rfl,rfl,rfl,rfl⟩ tests (ready now) ranks () ⟨_,rfl⟩ shared
  refine ⟨order,outs',run,fun v g A outs₂ a b c d => ?_⟩
  obtain ⟨_,final_,finish,_,_,_,out,_,_,_,_,_,_,_,all_⟩ := rest v g A outs₂ a b c d
  exact ⟨final_,finish,out,fun a x y z p h => ⟨(all_ a x y z p h).1,(all_ a x y z p h).2.1⟩⟩

/-! ## The names of the edges -/

/-- In the order of their ranks, the sections are as an ordinary link has them. -/
theorem row : Row false ranked := by
  have all_ : ∀ s ∈ ranked, loaded s := by unfold loaded; decide +kernel
  have flags : ∀ k : Fin 5, let s := ranked[k.val]'k.isLt; (LoadPlace.zero s = true → k.val = 4) ∧ (s.flags &&& 4#u64 ≠ 0#u64 → k.val = 1) ∧ (s.flags &&& 1#u64 ≠ 0#u64 ↔ 2 ≤ k.val) ∧
      (s.sh_type = 8#u32 → k.val = 4) := by decide +kernel
  have ranks : ∀ i j : Fin 5, i ≤ j → (ranked[i.val]'i.isLt).rank.val ≤ (ranked[j.val]'j.isLt).rank.val ∧ (ranked[j.val]'j.isLt).rank.val ≤ 40 := by decide +kernel
  have sound : ∀ s ∈ ranked, s.flags &&& 1#u64 ≠ 0#u64 → s.flags &&& 4#u64 = 0#u64 := by decide +kernel
  have zeros : ∀ s ∈ ranked, LoadPlace.zero s = true → SectionLoads.writable (grouped s) = true := by decide +kernel
  have code : ∀ s ∈ ranked, SectionLoads.writable (grouped s) = true → s.flags &&& 4#u64 = 0#u64 := by decide +kernel
  refine ⟨⟨by decide +kernel,fun i j s t _ f _ _ => all_ s (List.mem_of_getElem? f),fun s m _ => code s m,fun s m _ => zeros s m,fun i j s t lt f g _ z _ => ?_⟩,SectionSortExample.ordinary,
    fun i k j s u t lo hi f _ g x y => ?_,fun i j s t lt f g w _ => ?_,fun i j s t lt f g w w' => ?_⟩
  all_goals obtain ⟨hi_,rfl⟩ := List.getElem?_eq_some_iff.mp f
  all_goals obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp g
  · have := (flags ⟨i,hi_⟩).1 z; have : j < 5 := hj; simp only at *; omega
  · have := (flags ⟨i,hi_⟩).2.1 x.2.2; have := (flags ⟨j,hj⟩).2.1 y.2.2; simp only at *; omega
  · have := (flags ⟨i,hi_⟩).2.2.1.mp w; exact (flags ⟨j,hj⟩).2.2.1.mpr (by simp only at *; omega)
  · have le := ranks ⟨i,hi_⟩ ⟨j,hj⟩ (Nat.le_of_lt lt)
    have own : ¬RelroOrder.orphan (OrderStage.sorted (ranked[i]'hi_)) := fun h => by
      have no : ¬(ranked[i]'hi_).sh_type = 8#u32 := fun z => by
        have := (flags ⟨i,hi_⟩).2.2.2 z; have : j < 5 := hj; simp only at *; omega
      unfold RelroOrder.orphan bald_layout_builtin_order.gnu_nobits_orphan at h
      rw [ite_eq_right (show ¬(OrderStage.sorted (ranked[i]'hi_)).sh_type = bald_layout_builtin_order.bald_elf_types.SHT_NOBITS from by
        rw [show bald_layout_builtin_order.bald_elf_types.SHT_NOBITS = 8#u32 by simp only [global_simps]]; exact no)] at h
      simp at h
    unfold RelroOrder.place
    rw [ite_eq_right own]
    split
    · exact Nat.le_trans (Nat.mul_le_mul_right 4 (Nat.le_trans le.1 le.2)) (by decide)
    · exact Nat.mul_le_mul_right 4 le.1

/-- **The names of the edges see an image as an ordinary link has it**: nothing stored follows `.bss`, the code is one run, and writable sections come last. -/
theorem example_edges : EdgeStage.Usual (LayoutEnds.image (PlacesExample.placed.map staged)) ∧
    ∀ (i j : Nat) (o p : Out.Section), i < j → (LayoutEnds.image (PlacesExample.placed.map staged))[i]? = some o → (LayoutEnds.image (PlacesExample.placed.map staged))[j]? = some p →
      EdgeStage.writes o → EdgeStage.writes p := by
  have both {P : Nat → Step.Section → Step.Section → Prop} (h : ∀ k : Fin 5, P k.val (ranked[k.val]'k.isLt) (PlacesExample.placed[k.val]'k.isLt)) :
      ∀ (k : Nat) s s', ranked[k]? = some s → PlacesExample.placed[k]? = some s' → P k s s' := fun k s s' f g => by
    obtain ⟨h₁,rfl⟩ := List.getElem?_eq_some_iff.mp f
    obtain ⟨h₂,rfl⟩ := List.getElem?_eq_some_iff.mp g
    exact h ⟨k,h₁⟩
  have keeps := both (P := fun _ s s' => s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s.size.val ≤ s'.size.val) (by decide +kernel)
  have small : ∀ s ∈ ranked, s.flags &&& 0x10000000#u64 = 0#u64 := by decide +kernel
  have named : ∀ s ∈ ranked, bytes s.name ≠ str ".ldata" ∧ (bytes s.name = str ".bss" → s.sh_type.val = 8 ∧ s.flags.val.testBit 10 = false) := fun s m => by
    obtain ⟨t,mt,r,rfl⟩ := SectionSortExample.base s m
    obtain ⟨a,b,c,d,e⟩ := names
    exact each (P := fun t => bytes t.name ≠ str ".ldata" ∧ (bytes t.name = str ".bss" → t.sh_type.val = 8 ∧ t.flags.val.testBit 10 = false)) (by rw [a]; decide) (by rw [b]; decide)
      (by rw [c]; decide) (by rw [d]; decide) ⟨by rw [e]; decide,fun _ => by decide⟩ t mt
  exact ⟨LayoutEnds.usual row ⟨rfl,keeps⟩ (both (P := fun _ s s' => s'.name = s.name) (fun k => by fin_cases k <;> rfl)) (fun s m => ⟨small s m,(named s m).1⟩) fun s m => (named s m).2,
    fun i j o p lt f g w => LayoutEnds.writes_late (ss' := PlacesExample.placed) row ⟨rfl,fun k s s' a b => (keeps k s s' a b).1⟩ i j o p lt f g w⟩

/-! ## What RELRO protects -/

/-- The `.data` of an input, as the claim reads it. -/
def piece : SystemLink.Stages.LayoutPart := {file := 0,index := 3,named := true,«name» := ".data",size := 24,align := 8,code := false,writes := true,zero := false,thread := false,note := false}

/-- RELRO leaves `.data` out, since it always changes. -/
theorem example_fits : ∃ T : Step.Section → bald_layout_builtin_step.plain.Traits,
    LayoutRelro.Fits (fun _ => {change := .always}) (DefaultStage.ruled (options false) none) T 3 data ∧ (T data).relro = false := by
  obtain ⟨T,-,tests⟩ := RelroTests.tests false
  have fits := LayoutUse.fits (uses := fun _ => {change := .always}) (rules := DefaultStage.ruled (options false) none) (k := 3) (tests data) (no_slots rfl) rfl (by decide)
    (LayoutUse.from_inputs (p := piece) (by rw [names.2.2.2.1]; decide +kernel) (by decide) (by decide) (.inr (by decide +kernel)) (by decide +kernel))
  exact ⟨T,fits,(fits.2 rfl).1⟩

/-! ## The sections of a program -/

private theorem turn {n pm pm' tls tls' z z' note_ u} (m : pm = pm' ∧ tls = tls' ∧ z = z') (h : OrderInputs.Profile n pm' tls' z' note_ u) : OrderInputs.Profile n pm tls z note_ u := by
  obtain ⟨rfl,rfl,rfl⟩ := m; exact h

open StageOrderInputs in
/-- What each part says of its output section. None has the name of an unwind table. -/
theorem facts : Facts StepExample.kept_ ProgramExample.program outs fun _ => false := by
  obtain ⟨a,b,c,d,e⟩ := names
  have few : outs.val.length = 5 := by rw [outs_]; rfl
  have meta_ : ∀ s ∈ outs.val, OrderInputs.Metadata (bytes s.name) s.flags.val false :=
    each (by rw [a]; constructor <;> decide) (by rw [b]; constructor <;> decide) (by rw [c]; constructor <;> decide) (by rw [d]; constructor <;> decide) (by rw [e]; constructor <;> decide)
  refine ⟨by rw [few]; scalar_tac,each rfl rfl rfl rfl rfl,meta_,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,each ?_ ?_ ?_ ?_ ?_,fun i s f p h => ?_,fun i s f _ no => ?_⟩
  iterate 5 exact fun x => absurd (short (by simp [note,text,tdata,data,bss,made])) x
  iterate 5 exact fun x => absurd ((no_slots rfl).symm.trans x) (by simp)
  · rw [a]; exact fun h => absurd h (by decide)
  · rw [b]; exact fun h => absurd h (by decide)
  · rw [c]; exact fun h => absurd h (by decide)
  · rw [d]; exact fun h => absurd h (by decide)
  · rw [e]; exact fun h => absurd h (by decide)
  · obtain ⟨mp,seat,-⟩ := h
    subst seat
    have mode : ∀ k : Fin 5, let p := StepExample.parts[k.val]'k.isLt
        LinkReference.partPermissions (LinkReference.Named.joined (StepExample.kept_.cut ProgramExample.program).parts StepExample.kept_.joined p) = [4,5,6,6,6][k.val]'k.isLt ∧
          LinkObjects.isTls p.flags = decide (k.val = 2) ∧ p.zeroFill = decide (k.val = 4) := by decide +kernel
    refine ProgramExample.each_part (P := fun p => outs.val[(StepExample.kept_.place p.block.id).1]? = some s → FromPart StepExample.kept_ ProgramExample.program s false p)
      (fun f => ?_) (fun f => ?_) (fun f => ?_) (fun f => ?_) (fun f => ?_) p mp f
    · obtain rfl : note = s := Option.some.inj f
      exact turn (mode 0) (by rw [a]; constructor <;> decide)
    · obtain rfl : text = s := Option.some.inj f
      exact turn (mode 1) (by rw [b]; constructor <;> decide)
    · obtain rfl : tdata = s := Option.some.inj f
      exact turn (mode 2) (by rw [c]; constructor <;> decide)
    · obtain rfl : data = s := Option.some.inj f
      exact turn (mode 3) (by rw [d]; constructor <;> decide)
    · obtain rfl : bss = s := Option.some.inj f
      exact turn (mode 4) (by rw [e]; constructor <;> decide)
  · refine absurd ?_ no
    have big : ∀ k : Fin 5, (StepExample.kept_.place (StepExample.parts[k.val]'k.isLt).block.id).1 = k.val ∧ 0 < (StepExample.parts[k.val]'k.isLt).size := by decide +kernel
    have k : i < 5 := by have := (List.getElem?_eq_some_iff.mp f).1; rw [few] at this; exact this
    exact ⟨_,ProgramExample.member ⟨i,k⟩,big ⟨i,k⟩⟩

/-- **What stage 85 asks of the sections follows from the parts** of `ProgramExample`. -/
theorem example_ready : ∃ o, bald_layout_default_addresses.options ⟨4194304#u64,568#u64,4096#u64,4096#u64,.Code,true,false,24#u64,8#u64,false⟩ (over DefaultCalls.given outs) = ok (some o) ∧
    Ready false outs o grouping := by
  obtain ⟨r,made,-,none_⟩ := OrdinaryOptions.options_exact ⟨4194304#u64,568#u64,4096#u64,4096#u64,.Code,true,false,24#u64,8#u64,false⟩ (over DefaultCalls.given outs)
  cases r with
  | none =>
    have never : ∀ s ∈ outs.val, s.align.val ≤ 4096 := by decide +kernel
    rcases none_ rfl with ⟨s,m,wide⟩ | no
    · obtain ⟨t,mt,rfl⟩ : ∃ t ∈ outs.val, DefaultCalls.given t = s := by simpa [over] using m
      exact absurd wide.1 (Nat.not_lt.mpr (never t mt))
    · exact absurd ⟨⟨12,by decide⟩,⟨12,by decide⟩⟩ no
  | some o =>
    obtain ⟨a,b,c,d,e⟩ := names
    refine ⟨o,made,StageOrderInputs.readyFromStages ProgramExample.arranged ProgramExample.merged rfl facts ⟨?_,?_⟩ ⟨_,ProgramExample.member 0⟩ made (by decide) (by decide) ⟨rfl,rfl⟩⟩
    · rw [outs_]
      simp only [List.map_cons,List.map_nil,StageOrderInputs.key,a,b,c,d,e]
      decide +kernel
    · have powers : ∀ s ∈ outs.val, s.align.val = 4 ∨ s.align.val = 16 ∨ s.align.val = 8 ∨ s.align.val = 32 := by decide +kernel
      intro n m
      obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
      rcases powers s ms with h | h | h | h <;> rw [h]
      exacts [⟨2,rfl⟩,⟨4,rfl⟩,⟨3,rfl⟩,⟨5,rfl⟩]

#print axioms example_placed
#print axioms example_edges
#print axioms example_fits
#print axioms example_ready
end DefaultPlacesExample
