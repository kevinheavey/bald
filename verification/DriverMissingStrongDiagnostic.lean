import DriverMissingStrong

/-! Natural-number projections of the inputs to bald_undefined_diagnose.undefined_refused.
The generated Aeneas types live in a separate translation. This file does not
identify reference keys with Bald IDs, or assume a successful reference scan. -/
namespace DriverMissingStrong
open SystemLink SystemLink.Meaning SystemLink.Stages LinkReference.Equivalence

structure Row where
  name : String
  rank : Nat
  weakUndef : Bool
  strong : Nat
  visibility : Nat

structure Table where
  globals : Array Row
  undefined : List Nat
  tail : Nat
  /-- Lookup after subtracting first_global, indexed here by the original symbol. -/
  lookup : Nat → Nat → Option Nat
  fail : Bool
  reportObjects : Bool
  ignored : List String

/-- A sufficient part of the GNU final-link errors. In particular this does
not model every way a link can fail, or every diagnostic action. -/
def Table.errors (d : Table) (uses : List (Nat × Reloc)) : List Nat :=
  (d.undefined ++ List.range' d.tail (d.globals.size - d.tail)).filter fun i =>
    d.globals[i]?.any fun g =>
      g.rank == 0 && g.weakUndef && g.strong != 0 &&
      (g.visibility != 0 || (d.fail && d.reportObjects && !d.ignored.contains g.name)) &&
      uses.any fun (f,r) => d.lookup f r.symbol == some i

variable {p : Selection} {a : Atom} {r : Reloc} {c : Chosen} {d : Table}

/-- Correspondence needed from binding and argument handling. These are
conditions on rows and settings, independent of the diagnostic result.
A weak undefined *definition tag* is compatible with a strong reference. -/
structure Tracks (p : Selection) (c : Chosen) (d : Table) : Prop where
  prefixListed : ∀ i g, d.globals[i]? = some g → i < d.tail → g.rank = 0 → i ∈ d.undefined
  rows : ∀ f r, (f,r) ∈ c.uses p → let k := p.link.key f r.symbol
    k ∈ c.used p → ∃ i g, d.lookup f r.symbol = some i ∧ d.globals[i]? = some g ∧
      g.name = p.link.name k ∧
      (c.homes[g.name]? = some .missing → g.rank = 0 ∧ g.weakUndef = true) ∧
      (g.strong != 0) = p.link.source.globals[k]!.strong ∧
      g.visibility = p.link.source.globals[k]!.visibility
  strict : (p.plan.shared = false ∨ p.options.defs = true) →
    d.fail = true ∧ d.reportObjects = true ∧ d.ignored = []

theorem diagnostic (ev : Evidence p c a r) (track : Tracks p c d)
    {live : List (Nat × Reloc)} (includes : c.uses p ⊆ live) :
    ∃ i, d.lookup a.file r.symbol = some i ∧ i ∈ d.errors live := by
  obtain ⟨i,g,id,row,name,tag,strong,vis⟩ := track.rows a.file r ev.use ev.used
  obtain ⟨rank,weak⟩ := tag (by rw [name]; exact ev.home)
  have listed : i ∈ d.undefined ++ List.range' d.tail (d.globals.size - d.tail) := by
    apply List.mem_append.mpr
    rcases Nat.lt_or_ge i d.tail with lt | ge
    · exact .inl (track.prefixListed i g row lt rank)
    have bound := (Array.getElem?_eq_some_iff.mp row).1
    exact .inr (List.mem_range'_1.mpr ⟨ge,by omega⟩)
  have policy : (g.visibility != 0 || (d.fail && d.reportObjects && !d.ignored.contains g.name)) = true := by
    rcases ev.policy with exe | defs | hidden
    · obtain ⟨fail,report,ignored⟩ := track.strict (.inl exe)
      simp [fail,report,ignored]
    · obtain ⟨fail,report,ignored⟩ := track.strict (.inr defs)
      simp [fail,report,ignored]
    · simp [vis,hidden]
  refine ⟨i,id,List.mem_filter.mpr ⟨listed,?_⟩⟩
  have seen : (live.any fun (f,t) => d.lookup f t.symbol == some i) = true :=
    List.any_eq_true.mpr ⟨(a.file,r),includes ev.use,by simp [id]⟩
  simp only [row,Option.any_some,rank,beq_self_eq_true,weak,strong,ev.strong,policy,seen,Bool.and_self]

/-- If the selected report describes the driver inputs and a successful
undefined call passes this necessary check, the entire driver refuses.
An earlier selection failure needs no report. -/
theorem refuses {i : Between} {calls : LinkRoutes.Calls i.types} {files args}
    (u : RootUse p a r) (lack : p.plan.lacks (p.link.key a.file r.symbol) = true)
    (report : LinkRoutes.Program i.types → Chosen)
    (table : LinkRoutes.Program i.types → Table)
    (uses : LinkRoutes.Program i.types → List (Nat × Reloc))
    (select : ∀ x, LinkRoutes.Stage.inputs calls files args = some x →
      (report x).Fits p ∧ Tracks p (report x) (table x) ∧ (report x).uses p ⊆ uses x)
    (pass : ∀ x : LinkRoutes.Program i.types, calls.undefined x.settings x.files x.binding x.live = some () →
      (table x).errors (uses x) = []) :
    (driven calls).link files args = none := by
  unfold Pipeline.link driven
  dsimp only
  cases sel : LinkRoutes.Stage.inputs calls files args with
  | none => rfl
  | some x =>
    obtain ⟨fit,track,includes⟩ := select x sel
    obtain ⟨i,_,mem⟩ := diagnostic (evidence u fit lack) track includes
    cases result : calls.undefined x.settings x.files x.binding x.live with
    | none => simp [result,Option.bind]
    | some value =>
      rw [pass x result] at mem
      cases mem

#print axioms diagnostic
#print axioms refuses
end DriverMissingStrong
