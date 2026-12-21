import LinkReferenceDynamicVersionProofs
import LinkReferenceDynamicGotProofs

namespace LinkReference.Dynamic
open Relr.Dynamic

namespace Batch

theorem selected (ds : List Relr.Elf.Objects.Symbol) (d : Relr.Elf.Objects.Symbol) :
    selectDefinition ds = some d ↔
      (strong d ∧ ∃ pre post, ds = pre ++ d::post ∧ ∀ x ∈ pre, strong x = false) ∨
      ((∀ x ∈ ds, strong x = false) ∧ ds.head? = some d) := by
  have first := List.find?_eq_some_iff_append (xs := ds) (p := strong) (b := d)
  have absent := List.find?_eq_none (l := ds) (p := strong)
  simp only [Bool.not_eq_true'] at first
  simp only [Bool.not_eq_true] at absent
  rw [← first,← absent]
  unfold selectDefinition
  cases ds.find? strong <;> simp

theorem mandatoryWins {imports mandatory : List Import} {i : Import}
    (h : i ∈ mandatory) : i ∉ weakOnly imports mandatory := by
  simp [weakOnly,h]

end Batch

variable {j : Job} {b : ByteArray} {imp : Import} {i : Nat}

/-- An imported symbol's binding comes from the declarations in the
consumer. The definition in the provider can have either binding. -/
theorem importBinding {o : Dso} {m : Map} {extra : List (Option Request)}
    (pub : PublishesAt j o m extra) (row : j.imports[i]? = some imp) (kind : imp.kind < 16) :
    ∃ s, o.symbols[i+1]? = some s ∧ s.defined = false ∧ s.visibility = 0 ∧
      s.bindLocal = false ∧ s.weak = j.weakImports.contains imp := by
  have raw := importRow pub row
  have bind : ((if j.weakImports.contains imp then 32 else 16)+imp.kind)/16 =
      (if j.weakImports.contains imp then 2 else 1) := by split <;> omega
  simp only [Dso.symbols,symbolsOf,List.getElem?_map,List.indexed,List.getElem?_indexedFrom,
    raw,Option.map_some,Nat.zero_add]
  simp only [interpret,bind]
  cases j.weakImports.contains imp <;> simp

/-- For an absent optional definition, the GOT word remains zero after
any history. A caller can therefore test it before invoking the PLT. -/
theorem weakZero (c : Certificate j b) (row : j.imports[i]? = some imp)
    (kind : imp.kind < 16) (weak : imp ∈ j.weakImports)
    {r : Access} (use : r ∈ j.fixups.indirect) (index : r.sym = i+1) :
    let site := j.fixups.target (plan j).spots r
    ∃ s, c.obj.symbols[i+1]? = some s ∧ s.weak = true ∧
      (search false (scopeOf c.group.objects) s = none →
        ∀ history, Relr.Elf.peek 8 (c.group.after c.obj history).mem site = 0) := by
  intro site
  obtain ⟨s,sym,_,vis,ext,w⟩ := importBinding c.published row kind
  have isWeak : s.weak = true := w.trans (List.contains_iff_mem.mpr weak)
  refine ⟨s,sym,isWeak,?_⟩
  intro absent history
  have zero := missing_import vis ext absent
  rw [isWeak,ite_eq_left rfl] at zero
  obtain ⟨t,ht,req⟩ := gotRequest c use
  rw [index,show c.obj.symbols[i+1]? = _ from sym] at ht
  cases ht
  have valid := (((Lazy.group_sound c.group).2.2 c.obj (inScope c)).2.2.2.2 history).1
  obtain ⟨v,win,word⟩ := valid.rows _ (List.mem_iff_getElem?.mpr ⟨_,req⟩)
  have addr := (resolve_iff ..).mpr win
  rw [zero] at addr
  cases addr
  exact word

end LinkReference.Dynamic
