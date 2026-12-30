import LayoutImages
import ProgramHeaderExample

/-! The layout behind the small PIE of `ProgramHeaderExample`: seven output sections in four LOADs, with thread-local data and RELRO. -/
open Aeneas Aeneas.Std Result
open bald_output_program_headers HeaderRows HeaderKinds LayoutHeaders
open SystemLink.Stages (LayoutImage Setting)
open ProgramHeaderExample LayoutStage LayoutPlaces
open LoadStage (Out.Section Lives)
namespace LayoutImageExample

def outputs : List Out.Section := sections.map LayoutRows.out

/-- The addresses that layout gives the header writer. -/
def places : BaldStage.Addresses where
  outputs := outputs
  segments := pie.segments.val.map HeaderStage.segment
  page := 4096
  tls := some ⟨4#u32,0#usize,0#usize,0x3e00#u64,0x3e00#u64,0x2e00#u64,0x10#u64,0x10#u64,8#u64⟩
  index := some ⟨4#u32,0#usize,0#usize,0x2000#u64,0x2000#u64,0x2000#u64,0x1c#u64,0x1c#u64,4#u64⟩
  headers := 0x318
  finish := 0x3000
  values _ _ := 0
  entry := 0x1000

/-- What holds for the seven sections holds for all. -/
theorem each {P : Nat → Out.Section → Prop} (h : ∀ k (low : k < 7), P k (outputs[k]'low)) : ∀ (k : Nat) o, places.outputs[k]? = some o → P k o := fun k o at_ => by
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  exact h k low

theorem all_ {P : Out.Section → Prop} (h : ∀ k (low : k < 7), P (outputs[k]'low)) : ∀ o ∈ places.outputs, P o := fun o mo => by
  obtain ⟨k,low,rfl⟩ := List.mem_iff_getElem.mp mo
  exact h k low

def loads : List LinkReference.Program := [⟨⟨1,0,0,0x358,0x358⟩,4,0x1000,0⟩,⟨⟨1,0x1000,0x1000,0x80,0x80⟩,5,0x1000,0x1000⟩,
  ⟨⟨1,0x2000,0x2000,0x1c,0x1c⟩,4,0x1000,0x2000⟩,⟨⟨1,0x2e00,0x3e00,0x200,0x220⟩,6,0x1000,0x3e00⟩]
theorem loads_ : places.loads = loads := by
  unfold BaldStage.Addresses.loads BaldStage.Addresses.program BaldStage.Addresses.start BaldStage.Addresses.step
  rw [show places.segments = pie.segments.val.map HeaderStage.segment from rfl,ProgramHeaderExample.segments]
  decide +revert +kernel

instance (o : Out.Section) : Decidable (Takes o) := by unfold Takes; infer_instance
instance (o : Out.Section) : Decidable (Lives o) := by unfold Lives; infer_instance

theorem powers (k : Nat) (low : k < 7) : Relr.Dynamic.Place.valid (outputs[k]'low).align.val = true := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
  | k + 7 => omega

theorem fine (k : Nat) (low : k < 7) : (outputs[k]'low).align.val ≤ 0x1000 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
  | k + 7 => omega

theorem pages : ∀ g ∈ places.segments, g.align.val = 0x1000 := by
  rw [show places.segments = pie.segments.val.map HeaderStage.segment from rfl,ProgramHeaderExample.segments]; decide +kernel

/-- The LOAD of each section. -/
def home : Nat → Nat
  | 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => 3

theorem carried (k : Nat) (low : k < 7) : BaldStage.Carries (outputs[k]'low) (loads[home k]'(by unfold home; split <;> decide)) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact ⟨by decide +revert +kernel,by decide +revert +kernel,by decide +revert +kernel,by decide +revert +kernel⟩
  | k + 7 => omega

theorem ranges (k : Nat) (low : k < 7) : (outputs[k]'low).sh_type.val ≠ 8 → (outputs[k]'low).offset.val = [0x318,0x338,0x1000,0x2000,0x2e00,0x2e10,0][k] ∧
    (outputs[k]'low).offset.val + (outputs[k]'low).size.val = [0x334,0x358,0x1080,0x201c,0x2e10,0x3000,0][k] ∧ k < 6 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
  | k + 7 => omega

theorem zone {k i : Nat} (z : BaldStage.Zone places k i) : (k = 0 ∧ 0x318 ≤ i ∧ i < 0x334) ∨ (k = 1 ∧ 0x338 ≤ i ∧ i < 0x358) ∨ (k = 2 ∧ 0x1000 ≤ i ∧ i < 0x1080) ∨
    (k = 3 ∧ 0x2000 ≤ i ∧ i < 0x201c) ∨ (k = 4 ∧ 0x2e00 ≤ i ∧ i < 0x2e10) ∨ (k = 5 ∧ 0x2e10 ≤ i ∧ i < 0x3000) := by
  obtain ⟨o,at_,kind,_,lo,hi⟩ := z
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have low : k < 7 := low
  obtain ⟨a,b,c⟩ := ranges k low kind
  change (outputs[k]'low).offset.val ≤ i at lo
  change i < (outputs[k]'low).offset.val + (outputs[k]'low).size.val at hi
  rw [b] at hi; rw [a] at lo
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp at lo hi; simp [lo,hi]
  | k + 6 => omega

theorem sited : Sited outputs places where
  same := ⟨rfl,fun k o o' h h' => by cases h.symm.trans h'; exact ⟨rfl,rfl,Nat.le_refl _,Nat.dvd_refl _⟩⟩
  aligned := all_ (P := fun o => Takes o → o.addr.val % max 1 o.align.val = 0 ∧ o.addr.val + o.size.val < 2^47) fun k low _ => by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
    | k + 7 => omega
  carried := all_ (P := fun o => Takes o → 0 < o.size.val → ∃ h ∈ places.loads, BaldStage.Carries o h) fun k low _ _ =>
    ⟨_,by rw [loads_]; exact List.getElem_mem _,carried k low⟩
  apart i j o o' ne h h' _ _ := by
    obtain ⟨x,rfl⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨y,rfl⟩ := List.getElem?_eq_some_iff.mp h'
    have all : ∀ i : Fin 7, ∀ j : Fin 7, i ≠ j → (outputs[i.val]'i.isLt).addr.val + (outputs[i.val]'i.isLt).size.val ≤ (outputs[j.val]'j.isLt).addr.val ∨
        (outputs[j.val]'j.isLt).addr.val + (outputs[j.val]'j.isLt).size.val ≤ (outputs[i.val]'i.isLt).addr.val := by decide +revert +kernel
    exact all ⟨i,x⟩ ⟨j,y⟩ fun e => ne (congrArg Fin.val e)
  files k i z := by
    have h := zone z
    refine ⟨by show 0x318 ≤ i; omega,by show i < 0x3000; omega,fun n ne z' => ?_⟩
    have h' := zone z'
    omega
  segments := by
    rw [loads_]
    simp only [loads,List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,by simp⟩ <;> exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,rfl⟩
  order := by rw [loads_]; decide +revert +kernel

theorem alone : Alone places where
  pages := by rw [loads_]; decide +revert +kernel
  extent := by rw [loads_]; decide +revert +kernel
  front _ := ⟨_,by rw [show places.segments = pie.segments.val.map HeaderStage.segment from rfl,ProgramHeaderExample.segments]; exact List.mem_cons_self,by decide,by decide⟩
  level := all_ (P := fun o => o.flags.val.testBit 1 → o.flags.val.testBit 10 ∧ o.sh_type.val = 8 → o.addr.val % max 1 o.align.val = 0) fun k low => by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
    | k + 7 => omega
  wide := all_ (P := fun o => Lives o → ∃ g ∈ places.segments, BaldStage.Carries o (places.program g) ∧ Relr.Dynamic.Place.valid o.align.val ∧
      (o.align.val ≤ g.align.val ∨ g.offset.val = 0 ∧ g.vaddr.val ≠ 0)) fun k low _ => by
    have c := carried k low
    have at_ : places.loads[home k]? = some (loads[home k]'(by unfold home; split <;> decide)) := by rw [loads_]; exact List.getElem?_eq_getElem _
    unfold BaldStage.Addresses.loads at at_
    rw [List.getElem?_map] at at_
    obtain ⟨g,here,e⟩ := Option.map_eq_some_iff.mp at_
    refine ⟨g,List.mem_of_getElem? here,e ▸ c,powers k low,.inl ?_⟩
    rw [pages g (List.mem_of_getElem? here)]
    exact fine k low

/-- `.tdata` and `.dynamic` only change before the program starts, and `.bss` changes later. -/
def uses : Nat → Use
  | 4 | 5 => {change := .early}
  | 6 => {change := .always}
  | _ => {}

theorem range : LayoutImages.range pie = some (0x3e00,0x4000) := by decide

theorem fence : LayoutRows.Protected pie places := by
  rintro r ⟨⟩
  refine ⟨all_ (P := fun o => Lives o → o.addr.val < 0x3e00 → o.addr.val + o.size.val ≤ 0x3e00 / 4096 * 4096) fun k low _ => ?_,?_,?_⟩
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
    | k + 7 => omega
  · rw [loads_]; decide +revert +kernel
  · rw [loads_]; decide +revert +kernel

theorem good (rows : List Phdr) (size : rows.length = 13) : LayoutImages.Good (rows := rows) asked uses outputs pie places (image rows) lead where
  sited := sited
  alone := alone
  sizes _ _ _ h h' _ _ := by cases h.symm.trans h'; rfl
  heads := by show 64 + 56 * (rows.map shown).length ≤ 0x318; rw [List.length_map,size]
  suits := ⟨each (P := fun k o => o.flags.val.testBit 1 → (uses k).change ≠ .never → o.flags.val.testBit 0) fun k low => by
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
      | k + 7 => omega,
    each (P := fun k o => o.flags.val.testBit 1 → (uses k).change = .never → o.sh_type.val ≠ 8 → ¬o.flags.val.testBit 0) fun k low => by
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
      | k + 7 => omega⟩
  threads := by
    rw [loads_]
    refine ⟨?_,?_,?_,?_⟩ <;> unfold LinkReference.Tls.Audit.Holds <;> [decide +kernel; decide +kernel; (unfold LinkReference.Tls.Audit.Backs; decide +kernel); decide +kernel]
  leading := by unfold Leading LinkReference.Tls.Audit.Holds; decide +kernel
  discrete i j o o' lt h h' a b c d := by
    obtain ⟨x,rfl⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨y,rfl⟩ := List.getElem?_eq_some_iff.mp h'
    have none_ : ∀ k (low : k < 7), ¬((outputs[k]'low).flags.val.testBit 10 = true ∧ (outputs[k]'low).sh_type.val = 8) := fun k low => by
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
      | k + 7 => omega
    exact sited.apart i j _ _ (Nat.ne_of_lt lt) h h' ⟨a,none_ i x⟩ ⟨c,none_ j y⟩
  own := by decide +revert +kernel
  pointer _ t mt := by cases mt; show (0x3e10 : Nat) = _; clear size; decide +kernel
  fence := fence
  off no := by cases no
  covers _ := by
    rw [range]
    exact ⟨by decide,fun k o o' _ h _ _ => each (P := fun k o => (uses k).change = .early → 0x3e00 ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ 0x4000) (fun k low => by
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
        | k + 7 => omega) k o' h,
      fun k o o' _ h _ _ => each (P := fun k o => (uses k).change = .always → o.size.val ≤ (uses k).head ∨ o.addr.val + o.size.val ≤ 0x3e00 / 4096 * 4096 ∨ 0x4000 ≤ o.addr.val + (uses k).head) (fun k low => by
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
        | k + 7 => omega) k o' h⟩
  free _ := ⟨.inl rfl,by rw [show places.segments = pie.segments.val.map HeaderStage.segment from rfl,ProgramHeaderExample.segments]; decide +revert +kernel⟩
  notes := each (P := fun k o => Takes o → 0 < o.size.val → o.sh_type.val = 7 → ∃ n ∈ pie.note_segments.val, n.address.val ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ n.address.val + n.size.val)
    fun k low _ _ => by
      rw [ProgramHeaderExample.notes]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +revert +kernel
      | k + 7 => omega
  leads := leads rows
  stack := by rintro code ⟨⟩; exact ⟨rfl,rfl⟩
  table := settled.own
  told := settled.told
  stored := settled.notes
  lodged := by
    rintro r ⟨⟩
    rw [show places.segments = pie.segments.val.map HeaderStage.segment from rfl,ProgramHeaderExample.segments]
    decide +revert +kernel
  size := size

/-- **Every condition of the claim about places and headers holds for this PIE.** -/
theorem pie_good : ∃ rows, program_headers pie = ok (.Ok rows) ∧ ∀ c ∈ (image rows.val).parts asked (rooms uses outputs) lead, c.2 = true := by
  obtain ⟨rows,run,kinds,size⟩ := pie_headers
  refine ⟨rows,run,LayoutImages.good (l := pie) (a := places) ⟨usual,kinds,rfl,rfl,rfl,Nat.dvd_refl _,rfl,?_,?_,rfl⟩ (good rows.val size)⟩
  · show sections.map LayoutRows.out = _; rw [outsecs]
  · show (sections.map LayoutHeaders.place).toArray = ((sections.map LayoutRows.out).map LayoutPlaces.place).toArray
    rw [List.map_map]; rfl

/-! ## The static program -/

theorem described : HeaderStage.Described ProgramHeaderExample.static places where
  static := fixed
  gnu := rfl
  machine := rfl
  segments := rfl
  page := rfl
  tls := rfl
  index := .inr ⟨3#u32,section_ 2#u64 1#u32 4#u64 0x1c#u64 0x2000#u64 0x2000#u64,_,rfl,by rw [show ProgramHeaderExample.static.outsecs = pie.outsecs from rfl,outsecs]; rfl,rfl,rfl,rfl,rfl,rfl⟩
  entry := rfl
  planned := by rw [few]; decide
  few := by decide
  headers := by decide

/-- **What its headers name lies in the file.** -/
theorem static_rows : HeaderImage.Rowed ProgramHeaderExample.static places 0x3000 := by
  have o : ProgramHeaderExample.static.outsecs.val = sections := outsecs
  refine LayoutRows.rowed described ?_ (fun r e => fence r e) ?_ ?_ ?_ ?_ (Nat.le_refl _)
  · rw [o]; rfl
  · rw [o]
    rintro id x (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | h) at_
    · cases at_; decide +revert +kernel
    · cases at_; decide +revert +kernel
    · cases h
  · rw [o]; decide +revert +kernel
  · rw [show ProgramHeaderExample.static.note_segments = pie.note_segments from rfl,ProgramHeaderExample.notes]; decide +revert +kernel
  · rintro t ⟨⟩; decide

#print axioms pie_good
#print axioms static_rows
end LayoutImageExample
