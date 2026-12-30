import GcExpand
import SymbolEdge
import TargetTable

/-! The table of targets of a file, from the call that makes it: the slot of a symbol that an edge refers to has the section of the symbol's definition. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open DenseRank (bit before)
open GcExpand (sectionOf)
open SymbolEdge (homeOf)
open TargetTable (Honest Slot Row word)
namespace TargetRows
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ] {D : Type}

/-- The section that a definition names, in the file of the definition. -/
def home (files : List (bald_input_types.ObjectFile (σ := σ))) : bald_resolve_types.Definition → Option (Nat × Nat)
  | .Section r => files[r.file.val]?.bind fun obj => (homeOf obj r.sym.val).map (r.file.val,·)
  | _ => none

/-- What the driver passes for a file. `leads` gives the definition of the global that a symbol of the file has. -/
structure Finds (find : targets.Definitions D) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (d : D) (recorded : Slice Std.U32)
    (file : bald_input_types.FileId) (leads : Nat → Option bald_resolve_types.Definition) : Prop where
  none_ : ∀ sym : Std.Usize, find.slot d file sym = ok none → leads sym.val = none
  slot : ∀ (sym s : Std.Usize), find.slot d file sym = ok (some s) → s ≠ targets.NO_SLOT ∧ ∃ x, find.definition d s = ok x ∧ leads sym.val = some x ∧
    /- A section index that the binding of names has kept is that of the symbol. -/
    ∀ r v, x = .Section r → recorded.val[s.val]? = some v → v ≠ 0#u32 → ∃ obj, files.val[r.file.val]? = some obj ∧ homeOf obj r.sym.val = some (v.val - 1)
  known : ∀ n r, leads n = some (.Section r) → ∃ obj s, files.val[r.file.val]? = some obj ∧ obj.symbols.val[r.sym.val]? = some s ∧
    (s.st_shndx.val = 0xffff → r.sym.val < obj.shndx_ext.val.length)
  few : files.val.length < 2^32

omit [Calls σ] in
/-- `defined_in` gives the section of the definition, whether the binding of names has kept it or not. -/
theorem defined_exact {files : Slice (bald_input_types.ObjectFile (σ := σ))} {recorded : Slice Std.U32} {s : Std.Usize} {x : bald_resolve_types.Definition}
    (known : ∀ r, x = .Section r → ∃ obj s, files.val[r.file.val]? = some obj ∧ obj.symbols.val[r.sym.val]? = some s ∧
      (s.st_shndx.val = 0xffff → r.sym.val < obj.shndx_ext.val.length))
    (kept : ∀ r v, x = .Section r → recorded.val[s.val]? = some v → v ≠ 0#u32 → ∃ obj, files.val[r.file.val]? = some obj ∧ homeOf obj r.sym.val = some (v.val - 1)) :
    ∃ o, targets.defined_in files x recorded s = ok o ∧ o.map (fun t => (t.file.val,t.section.val)) = home files.val x := by
  obtain ⟨o,plain,is⟩ := SymbolEdge.definition_exact files x known
  have is : o.map (fun t => (t.file.val,t.section.val)) = home files.val x := by rw [is]; cases x <;> rfl
  cases x with
  | Section r =>
    unfold targets.defined_in
    dsimp only
    by_cases inside : s.val < recorded.val.length
    · have at_ : recorded.val[s.val]? = some recorded.val[s.val] := List.getElem?_eq_getElem inside
      have load : Slice.index_usize recorded s = ok recorded.val[s.val] := by
        unfold Slice.index_usize; rw [show recorded[s]? = some _ from at_]
      by_cases zero : recorded.val[s.val] = 0#u32
      · exact ⟨o,by simp [UScalar.lt_equiv,inside,load,zero,plain],is⟩
      · obtain ⟨obj,file,at_⟩ := kept r _ rfl at_ zero
        have some_ : 1 ≤ recorded.val[s.val].val := by
          by_contra low
          exact zero (UScalar.eq_of_val_eq (by simpa using low))
        obtain ⟨z,sub,wsub,z_⟩ := Straight.minus32 recorded.val[s.val] 1#u32 (by simpa using some_)
        have zero' : ¬recorded.val[s.val].val = 0 := by omega
        refine ⟨some ⟨r.file,z⟩,?_,?_⟩
        · simp [zero',UScalar.lt_equiv,inside,load,zero,sub,wsub,lift,bald_input_types.SectionId.from_u32,bald_input_types.InputSectionId.new]
        · simp only [home,file,Option.bind_some,at_,Option.map_some,z_]; rfl
    · exact ⟨o,by simp [UScalar.lt_equiv,inside,plain],is⟩
  | _ => exact ⟨o,plain,is⟩

/-- The symbols with a slot, in order. -/
theorem slot_of {words : List Std.U64} {n : Nat} (used : bit words n = true) (low : n < 64 * words.length) :
    ((List.range (64 * words.length)).filter (bit words))[before words n]? = some n := by
  obtain ⟨k,is⟩ := Nat.exists_eq_add_of_lt low
  rw [is,show n + k + 1 = n + (k + 1) by omega,List.range_add,List.filter_append]
  unfold before
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp [List.range_succ_eq_map,used]

/-- **The table of targets.** The table has a row for each symbol that an edge refers to, and is empty before the call. -/
theorem table_exact {find : targets.Definitions D} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {d : D} {recorded : Slice Std.U32}
    {file : bald_input_types.FileId} {words : Slice Std.U64} {cache : targets.TargetCache} {leads : Nat → Option bald_resolve_types.Definition}
    (finds : Finds find files d recorded file leads) (honest : Honest find files d recorded cache) (small : 64 * words.val.length ≤ Std.Usize.max)
    {out out' : Slice GcTarget} (length : out.val.length = before words.val (64 * words.val.length)) (empty : ∀ w ∈ out.val, w = (0#u64 : Std.U64))
    (run : targets.file_targets find files file words d recorded cache out = ok out') {n : Nat} (used : bit words.val n = true)
    (low : n < 64 * words.val.length) :
    ∃ w, out'.val[before words.val n]? = some w ∧ ((∃ obj, files.val[file.val]? = some obj ∧ obj.symbols.val.length ≤ n) ∧ sectionOf w = none ∨
      (sectionOf w).map (fun t => (t.file.val,t.section.val)) = (leads n).bind (home files.val)) := by
  obtain ⟨obj,at_,same,rows⟩ := TargetTable.targets_exact find files d recorded file words cache honest small run
  have inside : before words.val n < out.val.length := by rw [length]; exact DenseRank.ordered _ _ _ low used
  have old : out.val[before words.val n]? = some (0#u64 : Std.U64) := by
    rw [List.getElem?_eq_getElem inside,empty _ (List.getElem_mem inside)]
  have zero : sectionOf (0#u64 : Std.U64) = none := by simp [sectionOf]
  obtain ⟨s,slot,row⟩ := rows _ inside
  rw [slot_of used low] at slot
  unfold Slot at slot
  dsimp only at slot
  split at slot
  · obtain ⟨i,o,rfl,found,rfl⟩ := slot
    cases o with
    | none =>
      rw [Option.getD_none,ite_eq_left rfl,old] at row
      exact ⟨_,row,.inr (by rw [zero,finds.none_ i found]; rfl)⟩
    | some s =>
      obtain ⟨some_,x,def_,is,kept⟩ := finds.slot i s found
      rw [Option.getD_some,ite_eq_right some_] at row
      obtain ⟨w,at',made⟩ := row
      refine ⟨w,at',.inr ?_⟩
      obtain ⟨o,run,leads_⟩ := defined_exact (fun r h => finds.known _ r (h ▸ is)) kept
      unfold word at made
      rw [def_] at made
      simp only [Aeneas.Std.bind_ok,run] at made
      rw [is,Option.bind_some,← leads_]
      cases o with
      | none =>
        obtain rfl := ok_injective made
        rw [show sectionOf GcTarget.UNRESOLVED = none by unfold GcTarget.UNRESOLVED; exact zero]
      | some t =>
        have few : t.file.val < 2^32 - 1 := by
          have := finds.few
          unfold home at leads_
          split at leads_
          · rename_i r
            obtain ⟨obj,here,is⟩ := Option.bind_eq_some_iff.mp leads_.symm
            obtain ⟨_,_,is⟩ := Option.map_eq_some_iff.mp is
            have := (List.getElem?_eq_some_iff.mp here).choose
            have := (Prod.mk.inj is).1
            omega
          · cases leads_
        obtain ⟨w',made',is⟩ := GcExpand.resolved_section t few
        obtain rfl := ok_injective (made.symm.trans made')
        rw [is]
  · rename_i far
    rw [ite_eq_left slot,old] at row
    exact ⟨_,row,.inl ⟨⟨obj,at_,by omega⟩,zero⟩⟩

#print axioms table_exact
end TargetRows
