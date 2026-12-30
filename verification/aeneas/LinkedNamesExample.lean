import PlacedWitness
import AddressedStage
import PlacedNames
import EdgeStage
import PlacesExample

/-! The names of the edges in the program of `PlacedWitness`, whose sections are `.text`, `.data` and `.bss`, and stage 85 for this program as a whole. -/
open Aeneas Aeneas.Std Result
set_option maxRecDepth 100000
namespace LinkedNamesExample
open LinkObjects LinkReference LinkPlan BaldStage LinkShared SharedObjects ArrangeWitness PlacedWitness EdgeStage
open LinkResolve hiding Common Demand
open bald_layout_linker_names (ImageEdges)

instance (o : Out) : Decidable (zero o) := by unfold zero; infer_instance
instance (o : Out) : Decidable (EdgeStage.code o) := by unfold EdgeStage.code; infer_instance
instance (o : Out) : Decidable (writes o) := by unfold writes; infer_instance
instance (o : Out) : Decidable (bss_ o) := by unfold bss_; infer_instance

theorem at_ {k : Nat} {o : Out} (f : outputs_[k]? = some o) : k < 3 ∧ (zero o ↔ k = 2) ∧ (EdgeStage.code o ↔ k = 0) ∧ (writes o ↔ 1 ≤ k) ∧ (bss_ o ↔ k = 2) := by
  have by_number : ∀ k : Fin 3, let o := outputs_[k.val]'k.isLt; (zero o ↔ k.val = 2) ∧ (EdgeStage.code o ↔ k.val = 0) ∧ (writes o ↔ 1 ≤ k.val) ∧ (bss_ o ↔ k.val = 2) := by decide +kernel
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp f
  exact ⟨h,by_number ⟨k,h⟩⟩

/-! ## The places -/

/-- The three sections as the address stage has them. -/
def step (o : Out) (addr offset : Std.U64) : LoadStage.Step.Section :=
  { «name» := o.name, flags := o.flags, sh_type := o.sh_type, script_command := none, align := o.align, size := o.size, entsize := o.entsize, addr, lma := 0#u64, offset, rank := 0#u16, mbind_node := 0#u16
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }
def before : List LoadStage.Step.Section := [step outputs_[0] 0#u64 0#u64,step outputs_[1] 0#u64 0#u64,step outputs_[2] 0#u64 0#u64]
def after : List LoadStage.Step.Section := [step outputs_[0] 4198400#u64 4096#u64,step outputs_[1] 4202496#u64 8192#u64,step outputs_[2] 4202504#u64 8194#u64]
def order : Slice LoadBody.Id := .from [0#u32,1#u32,2#u32] (by simp; scalar_tac)
def outs : Slice LoadStage.Step.Section := .from before (by simp [before]; scalar_tac)
def outs' : Slice LoadStage.Step.Section := .from after (by simp [after]; scalar_tac)

theorem laid_ : LoadStage.Laid (before.map LoadStage.staged) (after.map LoadStage.staged) addresses 176 where
  same := by
    refine ⟨rfl,fun k o o' f f' => ?_⟩
    rcases k with _ | _ | _ | k
    all_goals first | (cases f; cases f'; exact ⟨rfl,rfl,Nat.le_refl _,rfl⟩) | (cases f)
  aligned := by decide +kernel
  carried := by decide +kernel
  wide := by
    have wide : ∀ o ∈ after.map LoadStage.staged, o.flags.val.testBit 1 → ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) → 0 < o.size.val →
      ∃ g ∈ addresses.segments, Carries o (addresses.program g) ∧ o.align.val ≤ g.align.val := by decide +kernel
    have power : ∀ o ∈ after.map LoadStage.staged, Relr.Dynamic.Place.valid o.align.val := by decide +kernel
    intro o m a b c
    obtain ⟨g,mg,x,y⟩ := wide o m a b c
    exact ⟨g,mg,x,power o m,.inl y⟩
  apart := by decide +kernel
  files := by decide +kernel
  runs := by
    intro i j o o' le f f' _ _ same
    have one : ∀ o ∈ after.map LoadStage.staged, o.sh_type.val ≠ 8 → ∃ h ∈ addresses.loads, Carries o h := by decide +kernel
    obtain ⟨x,at_,-,stored,access⟩ := same j le (Nat.le_refl _)
    obtain rfl := Option.some.inj (at_.symm.trans f')
    by_cases e : i = j
    · subst e
      obtain rfl := Option.some.inj (f.symm.trans f')
      obtain ⟨h,mh,c⟩ := one _ (List.mem_of_getElem? f) stored
      exact ⟨h,mh,c,c⟩
    · rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
      all_goals first
        | omega
        | (cases f; done)
        | (cases f'; done)
        | (cases f; cases f'; exact absurd access (by decide +kernel))
        | (cases f; cases f'; exact absurd rfl stored)
  separate := by decide +kernel
  sound := by decide +kernel
  extent := by decide +kernel
  order := by decide +kernel
  pages := by decide +kernel

theorem ordered : LoadBody.Ordered outs order before := ⟨rfl,by decide⟩

theorem numbered : LayoutStage.Numbered outs outs' order before after :=
  ⟨ordered,⟨rfl,by decide⟩,⟨rfl,fun i no => by
    have : 3 ≤ i := by
      by_contra less
      have : i ∈ order.val.map LoadBody.number := by
        rcases i with _ | _ | _ | i <;> first | decide | omega
      exact no this
    rw [List.getElem?_eq_none (by rw [show outs'.val.length = 3 from rfl]; exact this),List.getElem?_eq_none (by rw [show outs.val.length = 3 from rfl]; exact this)]⟩,
    fun k s f _ => by
      have : k < 3 := (List.getElem?_eq_some_iff.mp f).1
      rcases k with _ | _ | _ | k <;> first | decide | omega⟩

theorem sited : LayoutStage.Sited sections.outputs addresses := LayoutStage.sited numbered laid_ rfl (Nat.le_refl _)

theorem whole : Image outputs_ outputs_ := ⟨.refl _,fun _ m _ _ _ => m⟩

theorem usual_ : EdgeStage.Usual outputs_ where
  alive := by decide +kernel
  small := by decide +kernel
  bss := fun i j o p lt f g b => by have := (at_ f).2.2.2.2.mp b; have := (at_ g).1; omega
  code := fun i j k o p q lo hi f g _ x y => by have := (at_ f).2.2.1.mp x; have := (at_ g).2.2.1.mp y; omega

/-! ## The names -/

def edges_ : ImageEdges := {header := some 0#u64,base := 0#u64,exec_end := 4198402#u64,file_backed_end := 4202498#u64,bss_start := 4202504#u64,«end» := 4202520#u64,lld := false}

theorem ends : ∃ k o, LastCode outputs_ k ∧ outputs_[k]? = some o ∧ edges_.exec_end.val = fin o :=
  ⟨0,_,⟨⟨_,rfl,by decide +kernel⟩,fun o f c => by have := (at_ f).2.2.1.mp c; omega⟩,rfl,by decide +kernel⟩

theorem split_ (j : Job) : Split edges_ outputs_ j 0 := by
  have cuts (n : Nat) (lo : 4202498 ≤ n) (hi : n ≤ 4202504) : Cuts outputs_ n := by
    have low : ∀ k : Fin 3, k.val ≠ 2 → fin (outputs_[k.val]'k.isLt) ≤ 4202498 := by decide +kernel
    have high : ∀ k : Fin 3, k.val = 2 → (outputs_[k.val]'k.isLt).addr.val = 4202504 := by decide +kernel
    intro o m _
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp m
    have a := at_ f
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp f
    exact ⟨fun nz _ => le_trans (low ⟨k,h⟩ fun e => nz (a.2.1.mpr e)) lo,fun z _ => by have := high ⟨k,h⟩ (a.2.1.mp z); simp only at this; omega⟩
  exact .data (cuts _ (by decide) (by decide)) (cuts _ (by decide) (by decide)) ⟨_,rfl,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem same_ : EdgeParts.Same sections addresses := ⟨sited.same.1,fun k o o' f f' => by obtain ⟨a,b,c,-⟩ := sited.same.2 k o o' f f'; exact ⟨a,b,c⟩⟩

theorem kept_ : EdgeParts.Kept addresses outputs_ := fun _ m _ => m

section
variable {t : Target} (knows : Knows settings demand [first,second] files match_ binding (fun _ _ => true) t) (scanned : Scanned t)
  (every : ∀ p ∈ decoded.2.1, p ∈ t.job.parts)
include knows scanned every

theorem sits_ {j : Job} (is : t.job = Named.unframed j) : Sits j ((plan t).layout addresses t) outputs_ ∧ Rests j ((plan t).layout addresses t) outputs_ := by
  have a := arranged knows scanned every
  have m := merged knows scanned every
  have u := unique_ knows scanned
  refine ⟨EdgeParts.sits is u a m same_ kept_ fun p mp _ o f => ?_,EdgeParts.rests is knows.selects u a m same_ kept_⟩
  obtain ⟨n,low,rfl,-,at_k⟩ := where_ knows scanned every p mp
  have f : outputs_[(seat (part n low).block.id).1]? = some o := f
  rw [at_k] at f
  have titled : Named.outputName (part n low).name = LinkReserved.ascii ".bss" ↔ [0,1,2,0,1,2][n]'low = 2 := by
    rw [(facts n low).2.1]
    have all_ : ∀ n : Fin 6, Named.outputName (shapes[n.val]'n.isLt).title = LinkReserved.ascii ".bss" ↔ [0,1,2,0,1,2][n.val]'n.isLt = 2 := by decide +kernel
    exact all_ ⟨n,low⟩
  exact titled.trans (at_ f).2.2.2.2.symm

theorem full : Addressed demand [first,second] match_ sections addresses t (plan t) := by
  have A := addressed knows scanned every
  obtain ⟨none_,tls,-⟩ := still_ knows
  have lone (p : Part) (mp : p ∈ ((plan t).cut t).parts) : p.block.linkOrder = none := by
    rw [(cut_ knows scanned every).1] at mp
    have h := plain p (inside knows mp)
    simp only [simple,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    exact h.2
  refine AddressedStage.addressed (low := 4194304) (top := 4202520) (over := 0) (most := 1) (key := fun _ => (0,0)) knows.selects (arranged knows scanned every) (merged knows scanned every) sited (by decide +kernel)
    ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩ (by decide) (by decide +kernel) (fun o m no => absurd no ((by decide +kernel : ∀ o ∈ addresses.outputs, ¬o.flags.val.testBit 10 = true) o m)) (Nat.le_refl _) (by decide +kernel) ?_ ?_ ?_ ⟨A.framed,A.thread,A.ordinary,A.template⟩
    ⟨A.placed,A.values,A.missing,A.entry⟩
  · rw [((cut_ knows scanned every).2.2 _).2]
    have wide : 2^20 ≤ LinkReference.Equivalence.room demand t.job := by unfold LinkReference.Equivalence.room; omega
    omega
  · exact fun p q peers o eo => absurd eo (by rw [lone p peers.1]; simp)
  · exact fun p q peers o eo => absurd eo (by rw [lone p peers.1]; simp)

end

/-- **Stage 85 for this program**, from its parts: the names serve it, and its addresses are those that the claim asks for. -/
theorem example_linked : ∃ t, Selects demand t ∧ Addressed demand [first,second] match_ sections addresses t (plan t) ∧
    ∃ c j, Named.Resolves demand.request c j ∧ t.job = Named.unframed j ∧ Sits j ((plan t).layout addresses t) outputs_ ∧ Rests j ((plan t).layout addresses t) outputs_ ∧
      Named.Placed c j ((plan t).layout addresses t) addresses.loads := by
  obtain ⟨t,knows,scanned,every⟩ := known
  obtain ⟨c,j,resolves,told⟩ := job_of knows
  have is : t.job = Named.unframed j := by rw [told]
  obtain ⟨no,none_,_⟩ := (choiceless resolves).1
  have both := sits_ knows scanned every is
  have simple_ (p : Part) (mp : p ∈ j.parts) : p.block.unwind = false := by
    have h := plain p ((inner resolves).1 p mp)
    cases w : p.block.unwind with
    | false => rfl
    | true => simp [simple,w] at h
  refine ⟨_,knows.selects,full knows scanned every,c,j,resolves,is,both.1,both.2,PlacedNames.placed resolves (e := edges_) ?_ (fun p mp u => absurd u (by rw [simple_ p mp]; decide)) ?_ ?_⟩
  · refine ⟨?_,?_,?_,?_⟩ <;> rw [no] <;> exact fun _ h => nomatch h
  · have inside {p : Part} (mp : p ∈ (Named.unframed j).parts) : p ∈ j.parts := (List.mem_filter.mp mp).1
    exact edges laid_ whole usual_ (fun p mp => both.1 p (inside mp)) (fun p mp => both.2 p (inside mp)) ends (Nat.zero_le _) (split_ _) fun h => absurd h (by decide +kernel)
  · rw [none_]; exact fun _ h => nomatch h

#print axioms example_linked
end LinkedNamesExample
