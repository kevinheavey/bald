import GcObject
import LiveWitness
import PreparedScan
import TargetRows

/-! Where the global symbols of a file lead, from the call that makes the file's table of targets. -/
namespace BaldStage
open bald_output_apply_types
open bald_gc_mark.bald_gc_closure (GcTarget)
open DenseRank (bit before)
open GcExpand (sectionOf)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_gc_mark.Foreign τ] [bald_gc_mark.Calls τ]

/-- The two translations agree about the definitions that name a section: `leads` is what the driver finds for the symbols of the file. -/
def SameSections (us : List (Parsed σ)) (b : Binding σ) (file : Nat) (leads : Nat → Option bald_gc_mark.bald_resolve_types.Definition) : Prop :=
  ∀ sym (s : bald_input_types.InputSymbolId), (∃ r, leads sym = some (.Section r) ∧ r.file.val = s.file.val ∧ r.sym.val = s.sym.val) ↔
    ∃ g, b.of us file sym = some g ∧ g.def = .Section s

/-- The call of `file_targets` for a file, on an empty table with a row for each symbol that an edge refers to. The lookup of a symbol is that of the driver. -/
def GcTargeted (objs : List (GcFile τ)) (us : List (Parsed σ)) (b : Binding σ) (file : GcFileId) (words : Aeneas.Std.Slice Aeneas.Std.U64)
    (targets : Aeneas.Std.Slice GcTarget) : Prop :=
  ∃ (D : Type) (find : bald_gc_mark.bald_gc_closure.targets.Definitions D) (d : D) (files : Aeneas.Std.Slice (GcFile τ)) (recorded : Aeneas.Std.Slice Aeneas.Std.U32)
    (cache : bald_gc_mark.bald_gc_closure.targets.TargetCache) (out : Aeneas.Std.Slice GcTarget) (leads : Nat → Option bald_gc_mark.bald_resolve_types.Definition),
    files.val = objs ∧ SameSections us b file.val leads ∧ TargetRows.Finds find files d recorded file leads ∧
    TargetTable.Honest find files d recorded cache ∧ out.val.length = before words.val (64 * words.val.length) ∧ (∀ w ∈ out.val, w = (0#u64 : Aeneas.Std.U64)) ∧
    bald_gc_mark.bald_gc_closure.targets.file_targets find files file words d recorded cache out = .ok targets

private def pair (t : GcSection) : Nat × Nat := (t.file.val,t.section.val)
private theorem pair_injective {s t : GcSection} (h : pair s = pair t) : s = t := by
  obtain ⟨a,b⟩ := s
  obtain ⟨c,d⟩ := t
  obtain ⟨x,y⟩ := Prod.mk.inj h
  rw [show a = c from Aeneas.Std.UScalar.eq_of_val_eq x,show b = d from Aeneas.Std.UScalar.eq_of_val_eq y]

/-- **The table of targets leads where the binding of names says.** -/
theorem GcTargeted.goes {objs : List (GcFile τ)} {us : List (Parsed σ)} {b : Binding σ} {file : GcFileId} {words : Aeneas.Std.Slice Aeneas.Std.U64}
    {targets : Aeneas.Std.Slice GcTarget} (h : GcTargeted objs us b file words targets) (twins : Twins us objs) (short : Short us b)
    (few : 64 * words.val.length < 2^32) :
    ∃ goes, GoesTo objs us b file.val goes ∧
      ∀ n, bit words.val n = true → ∃ t, targets.val[before words.val n]? = some t ∧ sectionOf t = goes n := by
  classical
  obtain ⟨D,find,d,files,recorded,cache,out,leads,rfl,same,finds,honest,length,empty,run⟩ := h
  have goal (n : Nat) (t : GcSection) : (leads n).bind (TargetRows.home files.val) = some (pair t) ↔ ∃ g s obj, b.of us file.val n = some g ∧ g.def = .Section s ∧
      files.val[s.file.val]? = some obj ∧ t.file.val = s.file.val ∧ SymbolEdge.homeOf obj s.sym.val = some t.section.val := by
    constructor
    · intro is
      obtain ⟨x,leads_,is⟩ := Option.bind_eq_some_iff.mp is
      unfold TargetRows.home at is
      split at is
      · rename_i r
        obtain ⟨obj,here,is⟩ := Option.bind_eq_some_iff.mp is
        obtain ⟨k,home,is⟩ := Option.map_eq_some_iff.mp is
        obtain ⟨one,two⟩ := Prod.mk.inj is
        obtain ⟨g,bound_,def_⟩ := (same n ⟨r.file,r.sym⟩).mp ⟨r,leads_,rfl,rfl⟩
        exact ⟨g,_,obj,bound_,def_,here,one.symm,by rw [← two]; exact home⟩
      · cases is
    · rintro ⟨g,s,obj,bound_,def_,here,one,home⟩
      obtain ⟨r,leads_,file_,sym_⟩ := (same n s).mpr ⟨g,bound_,def_⟩
      rw [leads_,Option.bind_some]
      simp only [TargetRows.home,file_,sym_,here,Option.bind_some,home,Option.map_some,pair,one]
  refine ⟨fun n => if h : ∃ t, (leads n).bind (TargetRows.home files.val) = some (pair t) then some h.choose else none,fun n t => ?_,fun n used => ?_⟩
  · rw [← goal]
    beta_reduce
    split
    · rename_i h
      constructor
      · intro is; rw [← Option.some.inj is]; exact h.choose_spec
      · intro is; rw [pair_injective (Option.some.inj (h.choose_spec.symm.trans is))]
    · rename_i h
      exact ⟨fun no => (by cases no),fun is => absurd ⟨t,is⟩ h⟩
  · have max : 2^32 ≤ Aeneas.Std.Usize.max + 1 := by scalar_tac
    obtain ⟨t,at_,is⟩ := TargetRows.table_exact finds honest (by omega) length empty run used (PreparedScan.bit_low used)
    refine ⟨t,at_,?_⟩
    beta_reduce
    obtain ⟨⟨obj,here,far⟩,none_⟩ | is := is
    · rw [none_,dite_eq_right]
      rintro ⟨t,is⟩
      obtain ⟨g,_,_,bound_,_⟩ := (goal n t).mp is
      obtain ⟨u,parsed,low⟩ := short _ _ _ bound_
      obtain ⟨obj',here',twin⟩ := twins.at parsed
      obtain rfl := Option.some.inj (here.symm.trans here')
      have := congrArg List.length twin.symbols
      simp only [List.length_map] at this
      omega
    · cases found : sectionOf t with
      | none =>
        rw [found] at is
        rw [dite_eq_right]
        rintro ⟨t,no⟩
        rw [← is] at no
        cases no
      | some s =>
        rw [found] at is
        have ex : ∃ t, (leads n).bind (TargetRows.home files.val) = some (pair t) := ⟨s,is.symm⟩
        rw [dite_eq_left ex,pair_injective (Option.some.inj (is.trans ex.choose_spec))]

#print axioms GcTargeted.goes
end BaldStage
