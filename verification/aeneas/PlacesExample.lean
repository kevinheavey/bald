import SampleSections
import LayoutThread

/-! The sections of `SampleSections` with their places: the note after the headers, code on the next page, and data of which the first 8 bytes become read-only.
What the proofs about layouts assume holds for them. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
set_option maxRecDepth 100000
namespace PlacesExample
open LoadStage LayoutStage Sample
open BaldStage (Addresses Carries Sound)
open LayoutPlaces
open SystemLink.Stages (LayoutImage Setting)

def settled (s : Step.Section) (addr offset : Std.U64) : Step.Section := {s with addr, offset, lma := addr}

def placed : List Step.Section := [settled note 4194872#u64 568#u64,settled text 4198400#u64 4096#u64,settled tdata 4206584#u64 12280#u64,settled data 4206592#u64 12288#u64,
  settled bss 4206624#u64 12312#u64]
def outs' : Slice Step.Section := .from placed (by simp [placed]; scalar_tac)
def order : Slice LoadBody.Id := .from [0#u32,1#u32,2#u32,3#u32,4#u32] (by simp; scalar_tac)

/-- Three LOADs, and the thread-local block. -/
def addresses : Addresses where
  outputs := placed.map staged
  segments := [⟨4#u32,0#usize,0#usize,4194304#u64,4194304#u64,0#u64,600#u64,600#u64,4096#u64⟩,⟨5#u32,0#usize,0#usize,4198400#u64,4198400#u64,4096#u64,100#u64,100#u64,4096#u64⟩,
    ⟨6#u32,0#usize,0#usize,4206584#u64,4206584#u64,12280#u64,32#u64,4136#u64,4096#u64⟩]
  page := 4096
  tls := some ⟨4#u32,0#usize,0#usize,4206584#u64,4206584#u64,12280#u64,8#u64,8#u64,8#u64⟩
  index := none
  headers := 568
  finish := 12312
  values _ _ := 0
  entry := 4198400

instance (o : Out.Section) (h : LinkReference.Program) : Decidable (Carries o h) :=
  decidable_of_iff (h.flags = BaldStage.access o.flags.val ∧ h.segment.vaddr ≤ o.addr.val ∧
      (o.sh_type.val ≠ 8 → o.addr.val + o.size.val ≤ h.segment.vaddr + h.segment.filesz ∧ o.offset.val = h.segment.offset + (o.addr.val - h.segment.vaddr)) ∧
      (o.sh_type.val = 8 → h.segment.vaddr + h.segment.filesz ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ h.segment.vaddr + h.segment.memsz ∧
        (h.flags = 6 ∨ h.segment.filesz = 0 ∨ LinkReference.up (h.segment.vaddr + h.segment.filesz) ≤ o.addr.val)))
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

instance (h : LinkReference.Program) : Decidable (Sound h) :=
  decidable_of_iff (h.segment.filesz ≤ h.segment.memsz ∧ h.segment.vaddr + h.segment.memsz < 2^47 ∧ h.segment.offset % LinkReference.page = h.segment.vaddr % LinkReference.page ∧
      (h.flags = 4 ∨ h.flags = 5 ∨ h.flags = 6) ∧ h.align &&& (h.align-1) = 0 ∧ h.segment.offset % max 1 h.align = h.segment.vaddr % max 1 h.align ∧ h.physical = h.segment.vaddr)
    ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

theorem laid : Laid (outs.val.map staged) addresses.outputs addresses 568 where
  same := by
    refine ⟨rfl,fun k o o' f f' => ?_⟩
    rw [outs_] at f
    rcases k with _ | _ | _ | _ | _ | k
    all_goals first | (cases f; cases f'; exact ⟨rfl,rfl,Nat.le_refl _,rfl⟩) | (cases f)
  aligned := by decide +kernel
  carried := by decide +kernel
  wide := by
    have wide : ∀ o ∈ addresses.outputs, o.flags.val.testBit 1 → ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) → 0 < o.size.val →
      ∃ g ∈ addresses.segments, Carries o (addresses.program g) ∧ o.align.val ≤ g.align.val := by decide +kernel
    have power : ∀ o ∈ addresses.outputs, valid o.align.val := by decide +kernel
    intro o m a b c
    obtain ⟨g,mg,x,y⟩ := wide o m a b c
    exact ⟨g,mg,x,power o m,.inl y⟩
  apart := by decide +kernel
  files := by decide +kernel
  runs := by
    intro i j o o' le f f' _ _ same
    have one : ∀ o ∈ addresses.outputs, o.sh_type.val ≠ 8 → ∃ h ∈ addresses.loads, Carries o h := by decide +kernel
    have two : ∃ h ∈ addresses.loads, Carries (staged (settled tdata 4206584#u64 12280#u64)) h ∧ Carries (staged (settled data 4206592#u64 12288#u64)) h := by decide +kernel
    obtain ⟨x,at_,-,stored,access⟩ := same j le (Nat.le_refl _)
    obtain rfl := Option.some.inj (at_.symm.trans f')
    obtain ⟨y,at_,-,stored',-⟩ := same i (Nat.le_refl _) le
    obtain rfl := Option.some.inj (at_.symm.trans f)
    by_cases e : i = j
    · subst e
      obtain rfl := Option.some.inj (f.symm.trans f')
      obtain ⟨h,mh,c⟩ := one _ (List.mem_of_getElem? f) stored
      exact ⟨h,mh,c,c⟩
    · rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j
      all_goals first
        | omega
        | (cases f; done)
        | (cases f'; done)
        | (cases f; cases f'; exact two)
        | (cases f; cases f'; exact absurd access (by decide +kernel))
        | (cases f; cases f'; exact absurd rfl stored)
  separate := by decide +kernel
  sound := by decide +kernel
  extent := by decide +kernel
  order := by decide +kernel
  pages := by decide +kernel

theorem ordered : LoadBody.Ordered outs order outs.val := ⟨by rw [outs_]; rfl,by decide⟩

theorem numbered : Numbered outs outs' order outs.val placed :=
  ⟨ordered,⟨rfl,by decide⟩,⟨rfl,fun i no => by
    have : 5 ≤ i := by
      by_contra less
      have : i ∈ order.val.map LoadBody.number := by
        rcases i with _ | _ | _ | _ | _ | i <;> first | decide | omega
      exact no this
    rw [List.getElem?_eq_none (by rw [show outs'.val.length = 5 from rfl]; exact this),List.getElem?_eq_none (by rw [show outs.val.length = 5 from rfl]; exact this)]⟩,
    fun k s f _ => by
      have : k < 5 := (List.getElem?_eq_some_iff.mp f).1
      rcases k with _ | _ | _ | _ | _ | k <;> first | decide | omega⟩

/-- **The places are ones that stage 85 accepts.** -/
theorem example_sited : Sited (outs.val.map staged) addresses := sited numbered laid rfl (Nat.le_refl _)

/-! ## The image -/

/-- What the sections are for. The thread-local data becomes read-only. -/
def purpose : Nat → Use
  | 2 => {change := .early}
  | 3 | 4 => {change := .always}
  | _ => {}

/-- The headers: three LOADs, the note, the thread-local block and RELRO. -/
def image : LayoutImage where
  places := (addresses.outputs.map place).toArray
  headers := [(⟨1,0,4194304,600,600⟩,4,4096),(⟨1,4096,4198400,100,100⟩,5,4096),(⟨1,12280,4206584,32,4136⟩,6,4096),(⟨4,568,4194872,32,32⟩,4,4),
    (⟨7,12280,4206584,8,8⟩,4,8),(⟨0x6474e552,12280,4206584,8,8⟩,4,1)]
  finish := 12312
  pointer := 4206592

def setting : Setting := {shared := false,moves := false,page := 4096,relro := true,now := true,stack := some false}

theorem drawn : Drawn addresses image where
  places := rfl
  loads := .cons ⟨rfl,rfl,rfl,rfl,fun _ => rfl,rfl⟩ (.cons ⟨rfl,rfl,rfl,rfl,fun _ => rfl,rfl⟩ (.cons ⟨rfl,rfl,rfl,rfl,fun _ => rfl,rfl⟩ .nil))
  finish := rfl

/-- What holds for the five pairs holds for each section, before and after. -/
theorem five {P : Nat → Out.Section → Out.Section → Prop} (each : ∀ k : Fin 5, P k.val ((outs.val.map staged)[k.val]'(k.isLt)) (addresses.outputs[k.val]'(k.isLt))) :
    ∀ (k : Nat) o o', (outs.val.map staged)[k]? = some o → addresses.outputs[k]? = some o' → P k o o' := by
  intro k o o' f f'
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp f
  obtain ⟨h',rfl⟩ := List.getElem?_eq_some_iff.mp f'
  exact each ⟨k,h⟩

instance (o : Out.Section) : Decidable (Takes o) := inferInstanceAs (Decidable (_ ∧ _))
instance (o : Out.Section) : Decidable (Lives o) := inferInstanceAs (Decidable (_ ∧ _))
instance (h : LinkReference.Program) (s : Relr.Dynamic.TlsLayout.Mir.Section) : Decidable (LinkReference.Tls.Audit.Backs h s) := by unfold LinkReference.Tls.Audit.Backs; infer_instance
instance (s : Relr.Dynamic.TlsLayout.Mir.Section) : Decidable (LinkReference.Tls.Audit.Holds s) := by unfold LinkReference.Tls.Audit.Holds; infer_instance

theorem suits : Suits purpose (outs.val.map staged) := by
  have both := five (P := fun k o _ => (o.flags.val.testBit 1 → (purpose k).change ≠ .never → o.flags.val.testBit 0) ∧
    (o.flags.val.testBit 1 → (purpose k).change = .never → o.sh_type.val ≠ 8 → ¬o.flags.val.testBit 0)) (by decide +kernel)
  have other {k : Nat} {o} (f : (outs.val.map staged)[k]? = some o) : ∃ o', addresses.outputs[k]? = some o' :=
    ⟨_,List.getElem?_eq_getElem (l := addresses.outputs) (List.getElem?_eq_some_iff.mp f).1⟩
  exact ⟨fun k o f => (other f).elim fun o' f' => (both k o o' f f').1,fun k o f => (other f).elim fun o' f' => (both k o o' f f').2⟩

theorem range : Range purpose (outs.val.map staged) addresses.outputs 4206584 4206592 where
  page := by decide
  early := five (by decide +kernel)
  always := five (by decide +kernel)

/-- **The image meets the conditions of the claim about memory and the file.** -/
theorem example_image :
    let r := rooms purpose (outs.val.map staged)
    image.kept r = true ∧ image.aligned r = true ∧ image.mapped r = true ∧ image.cleared r = true ∧ image.reachable r = true ∧ image.modest = true ∧ image.separate r = true ∧
      image.paged = true ∧ image.files r = true ∧ image.protected_ setting r = true ∧ image.stepped setting r = true ∧ image.noted r = true ∧ image.block setting r = true := by
  have S := example_sited
  have D := drawn
  have own : Discrete addresses.outputs := by
    intro i j o o' lt f f' _ a _ b
    have third : ∀ k : Fin 5, (addresses.outputs[k.val]'k.isLt).flags.val.testBit 10 = true → k.val = 2 := by decide +kernel
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp f
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp f'
    have x : i = 2 := third ⟨i,hi⟩ a
    have y : j = 2 := third ⟨j,hj⟩ b
    omega
  refine ⟨kept S D (five (by decide +kernel)),aligned S D (by decide +kernel),mapped S D,cleared S D,reachable S D suits,modest S D,separate S D (copies_apart S D own),
    paged S D (by decide) (by decide) laid.pages laid.extent,files S D (by decide),protected_ S D (some (4206584,4206592)) rfl (fun h => by cases h) fun _ => range,
    stepped S D (by decide +kernel) (fun h => by cases h),noted S D (fun k o' f => ?_),
    block S D (by decide +kernel) ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩ (by unfold Leading; decide +kernel) (by decide) (fun _ t mt => ?_)⟩
  · have notes : ∀ o' ∈ addresses.outputs, Takes o' → 0 < o'.size.val → o'.sh_type.val = 7 → ∃ x ∈ image.headers, x.1.kind = 4 ∧
      x.1.vaddr ≤ o'.addr.val ∧ o'.addr.val + o'.size.val ≤ x.1.vaddr + x.1.filesz := by decide +kernel
    exact notes o' (List.mem_of_getElem? f)
  · cases mt; decide +kernel

#print axioms example_sited
#print axioms example_image
end PlacesExample
