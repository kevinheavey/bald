import DriverScanProgramsJobs
import BindFinish

/-! Rule out Dynamic throughout the finished definition column, including
unreferenced globals. A successful bind that is not translated says nothing about
that column. Use the translated order.settle and the merged walk contract.
Keep Dynamic intact across type families, including its source. -/
open Aeneas Aeneas.Std Result bald_resolve_assign
namespace LinkReference.Equivalence.DriverScanPrograms
open DriverProductionFlags (regular)
open bald_resolve_names (NameIndex)
open bald_resolve_types (Global Definition)

def assigned : Definition → SharedTypes.bald_resolve_types.Definition
  | .Section o => .Section ⟨o.file,o.sym⟩
  | .Common size align => .Common size align
  | .LinkerDefined => .LinkerDefined
  | .Absolute a b c d => .Absolute a b c d
  | .WeakUndef => .WeakUndef
  | .DeferredUndef => .DeferredUndef
  | .Dynamic a b c d => .Dynamic a b c d
  | .DiscardedCommon size => .DiscardedCommon size

variable {β γ : Type} [Foreign β] [bald_resolve_walk.Foreign γ]
  {look : NameIndex (σ := β) → List Nat → Option Nat}
  {spell : bald_global_name.ShortBytes (σ := β) → List Nat}
  {sh sh' : NameIndex (σ := β)} {gs out : List (Global (σ := β))}
  {may must : List Nat → Prop} {bounds : Bool} {xs : List (List Nat × Std.U64)}

theorem regularAfter (merged : BindFinish.Merged (ρ := γ) gs)
    (done_ : Settled look spell may must bounds xs sh gs sh' out) :
    ∀ g ∈ out, regular (assigned g.def) := by
  intro g mem
  obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
  let n := spell g.name
  have at_ : At look sh' out n = some g := by
    rw [At,(done_.tabled n i).mpr ⟨g,here,rfl⟩]
    exact here
  have old (a) (h : At look sh gs n = some a) : regular (assigned a.def) := by
    obtain ⟨_,_,get⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,_,_,_,_,same⟩ := merged a (List.mem_of_getElem? get)
    generalize a.def = d at same ⊢
    generalize b.def = e at same
    cases same <;> trivial
  by_cases own : bounds = true ∧ Three n
  · obtain ⟨a,h,def_,_⟩ := done_.own own.1 n own.2
    cases Option.some.inj (h.symm.trans at_)
    rw [def_]
    trivial
  have free : bounds = true → ¬ Three n := fun b t => own ⟨b,t⟩
  cases last : latest xs n with
  | some v =>
    obtain ⟨a,h,def_,_⟩ := done_.defsym n v free last
    cases Option.some.inj (h.symm.trans at_)
    rw [def_]
    trivial
  | none =>
    by_cases known : ∃ a, At look sh gs n = some a ∧ a.rank ≠ 0#u8
    · obtain ⟨a,h,rank⟩ := known
      obtain ⟨b,found,def_,_⟩ := done_.object n a free last h rank
      cases Option.some.inj (found.symm.trans at_)
      rw [def_]
      exact old a h
    push Not at known
    obtain ⟨_,other⟩ := done_.rest n g free last known at_
    rcases other with ⟨a,h,eq⟩ | eq | ⟨eq,_⟩ | eq
    · rw [eq]
      exact old a h
    all_goals rw [eq]; trivial

variable {σ : Type} [bald_reloc_scan_x86_64.Foreign σ]

/-- The boundary at the returned binding. The hook contracts are those
of OrderedNames. The copied column includes every payload of each
definition. Neither a name lookup nor a filtered subtable suffices. -/
def Finished (β γ : Type) [Foreign β] [Calls β] [bald_resolve_walk.Foreign γ]
    (b : BaldStage.Binding σ) : Prop :=
  ∃ (O : Type) (inst : order.Others (σ := β) O) (plan : order.Plan)
    (gs : alloc.vec.Vec (Global (σ := β))), ∃ look spell keys may must arena shards values state r,
    BindFinish.Merged (ρ := γ) gs.val ∧ Finds look spell keys ∧ Idle inst ∧
    Binds inst spell may must ∧ Tabled look spell shards gs.val ∧
    gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32 ∧
    order.settle inst arena shards gs values keys plan state = ok r ∧
    b.globals.map (·.def) = r.2.2.1.val.map (fun g => assigned g.def)

theorem definitions [Calls β] {b : BaldStage.Binding σ} (h : Finished β γ b) :
    ∀ g ∈ b.globals, regular g.def := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,merged,finds,idle,binds,tabled,few,run,column⟩ := h
  have all := regularAfter merged (settled finds idle binds few tabled run).1
  intro g mem
  have here := List.mem_map_of_mem (f := fun a => a.def) mem
  rw [column] at here
  obtain ⟨a,m,eq⟩ := List.mem_map.mp here
  rw [← eq]
  exact all a m

theorem dynamic (a b c d) : ¬ regular (assigned (.Dynamic a b c d)) := by
  exact fun h => h

#print axioms regularAfter
#print axioms definitions
#print axioms dynamic
end LinkReference.Equivalence.DriverScanPrograms
