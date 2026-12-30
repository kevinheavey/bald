import DriverProductionMissingStage
import DriverTwiceBindStages

/-! Two consequences of ordinary static inputs. A live use can be
diagnosed without a successful selection report (Chosen.Fits) or scan.
A lazy duplicate needs only the first pass when there are no DSOs. -/
namespace LinkReference.Equivalence.DriverRefusal
open SystemLink SystemLink.Meaning DriverProductionMissing DriverMissingStrong
open DriverGnuDomain.MissingPair.Direct (references)

/-- The lookup uses the implementation's global ID. The row describes
the symbol before deferral. No condition on the list of live sites. -/
def Symbols (p : Selection) (d : Table) : Prop :=
  ∀ a ∈ p.atoms, ∀ r ∈ a.data.relocs,
    let k := p.link.key a.file r.symbol
    p.link.isGlobal k = true →
    ∃ i g, d.lookup a.file r.symbol = some i ∧ d.globals[i]? = some g ∧
      g.name = p.link.name k ∧ g.visibility = p.link.source.globals[k]!.visibility ∧
      (g.strong != 0) = p.link.source.globals[k]!.strong ∧
      (p.link.place k = .missing → g.rank = 0 ∧ g.weakUndef = true)

structure RowsAgree (p : Selection) (d : Table) : Prop where
  listed : ∀ i g, d.globals[i]? = some g → g.rank = 0 → i < d.tail → i ∈ d.undefined
  strict : d.fail = true ∧ d.reportObjects = true ∧ d.ignored = []
  symbol : Symbols p d

variable {p : Selection} {a : Atom} {r : Reloc} {d : Table}

/-- The guard inspected by the diagnostic, including the actual
undefined prefix and tail, and both TLS resolver spellings. -/
theorem candidate {sites : List (Nat × Reloc)} (rows : RowsAgree p d)
    (mem : a ∈ p.atoms) (rel : r ∈ a.data.relocs)
    (lack : p.plan.lacks (p.link.key a.file r.symbol) = true)
    (early : Early p (p.link.key a.file r.symbol)) (seen : (a.file,r) ∈ sites) :
    ∃ i, d.lookup a.file r.symbol = some i ∧ i ∈ (classified d).errors sites := by
  simp only [Plan.lacks,Bool.and_eq_true,beq_iff_eq] at lack
  obtain ⟨⟨⟨⟨global,place⟩,strong⟩,_⟩,_⟩ := lack
  obtain ⟨i,g,key,row,name,vis,needed,tag⟩ := rows.symbol a mem r rel global
  obtain ⟨rank,weak⟩ := tag place
  refine ⟨i,key,(error_iff row).mpr ⟨List.mem_filter.mpr ⟨?_,?_⟩,?_⟩⟩
  · apply List.mem_append.mpr
    rcases Nat.lt_or_ge i d.tail with lt | ge
    · exact .inl (rows.listed _ _ row rank lt)
    have bound := (Array.getElem?_eq_some_iff.mp row).1
    exact .inr (List.mem_range'_1.mpr ⟨ge,by omega⟩)
  · have hit : (sites.any fun (f,t) => d.lookup f t.symbol == some i) = true :=
      List.any_eq_true.mpr ⟨(a.file,r),seen,by simp [key]⟩
    obtain ⟨fail,report,ignored⟩ := rows.strict
    simp only [row,Option.any_some,rank,beq_self_eq_true,weak,needed,hit,fail,report,ignored]
    simp; exact strong
  · rcases early with hidden | ⟨one,two⟩
    · simp [deferred,vis,hidden]
    · simp [deferred,resolver,name,one,two]

variable {i : Between} {c : LinkRoutes.Calls i.types} {x : LinkRoutes.Program i.types}
    {fs : CoreLink.Files} {xs : List String}

/-- The live bit comes from the actual no-GC route, and the relocation
from the original input directory. PC32 also rules out R_NONE in LLD. -/
theorem live_error {us : List ObjectFile} {u : ObjectFile}
    (sel : LinkRoutes.Stage.inputs c fs xs = some x) (mask : NoGC c x p)
    (orig : Original p a) (mem : a ∈ p.atoms) (rel : r ∈ a.data.relocs)
    (lack : p.plan.lacks (p.link.key a.file r.symbol) = true)
    (early : Early p (p.link.key a.file r.symbol)) (rows : RowsAgree p d)
    (slot : us[a.file]? = some u) (same : u.sections = p.link.source.files[a.file]!.sections) :
    r.code = 2 ∧ ∃ id, d.lookup a.file r.symbol = some id ∧
      id ∈ (classified d).errors (references us x.live) :=
  ⟨orig.pc r rel,candidate rows mem rel lack early
    (enumerated orig rel slot same (liveSite sel mask orig))⟩

/-- Flatten groups but do not expand archives. With no shared inputs
the library filter changes neither the input nor its length. -/
theorem first_pass {q : SystemLink.Request} {inputs : List Input}
    (plain : ∀ x ∈ inputs.flatMap Lazy.flatten, ∀ l b, x ≠ .shared l b)
    (twice : Lazy.Twice q inputs) : Lazy.Duplicate q (inputs.flatMap Lazy.flatten) := by
  unfold Lazy.Twice at twice
  dsimp only at twice
  have same (f : Input → Input) (h : ∀ x ∈ inputs.flatMap Lazy.flatten, f x = x) :
      (inputs.flatMap Lazy.flatten).map f = inputs.flatMap Lazy.flatten :=
    (List.map_congr_left (g := id) h).trans (List.map_id _)
  rw [same] at twice
  case h =>
    intro x mem
    cases x <;> first | rfl | exact False.elim (plain _ mem _ _ rfl)
  rcases twice with h | ⟨a,_,short,_⟩
  · exact h
  · exfalso
    apply short
    congr 1
    apply List.filter_eq_self.mpr
    intro x mem
    cases x <;> first | rfl | exact False.elim (plain _ mem _ _ rfl)

#print axioms candidate
#print axioms live_error
#print axioms first_pass
end LinkReference.Equivalence.DriverRefusal
