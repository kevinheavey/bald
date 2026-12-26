import ParseSymbols
import GroupHashes

/-! The row that the parser keeps for the name of each global. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_input_parse
open bald_input_parse_groups
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_elf_abi (Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_parse_tables (SymbolTables)

/-- Where the rows come from: a relink cache, the scan of an archive, or the hash of each name. -/
inductive Metas (keys : bald_input_name.NameHashKeys) (t : SymbolTables) (lookup : CacheLookup)
    (scanned : Option (Slice GsymMeta)) (m : Slice GsymMeta) : Prop
  | cached {c} : lookup.tables = some c → m = c.globals → Metas keys t lookup scanned m
  | scanned : lookup.tables = none → scanned = some m → m.val.length = (t.symbols.val.drop t.first_global.val).length → Metas keys t lookup scanned m
  | fresh : lookup.tables = none ∨ t.symbols.val.drop t.first_global.val = [] →
      List.Forall₂ (fun x m => Hashed keys t.strtab (Sym.st_name x) m) (t.symbols.val.drop t.first_global.val) m.val →
      Metas keys t lookup scanned m

theorem tail_ok {T : Type} {s t : Slice T} {n : Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s { start := n } = ok t) :
    t.val = s.val.drop n.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · rw [← same h]; simp
  · simp at h

omit [Calls σ] in
theorem fresh_ok {par storage keys t heads m} (h : fresh_metadata (σ := σ) par storage keys t heads = ok m) :
    List.Forall₂ (fun x m => Hashed keys t.strtab (Sym.st_name x) m) (t.symbols.val.drop t.first_global.val) m.val := by
  unfold fresh_metadata at h
  peel h with globals part
  peel h with blank zeros
  peel h with rows hash
  have size : blank.val.length = globals.val.length := by
    cases same zeros
    simp
  have all := hashed_rows size hash
  rw [tail_ok part] at all
  split at h
  · cases heads with
    | none => cases same h; exact all
    | some p =>
      dsimp only at h
      peel h with gm first
      peel h with b alone
      split at h
      · peel h with i2 flag
        peel h with i3 more
        peel h with r second
        cases same h
        have open_ := first
        unfold Slice.index_mut_usize at second
        rw [first] at second
        peel second with x0 got
        cases same got
        cases same second
        have here := at_ok first
        cases e : rows.val with
        | nil => simp [e] at here
        | cons x xs =>
          rw [e] at all here
          generalize List.drop t.first_global.val t.symbols.val = gs at all
          cases here
          cases all with
          | cons one rest =>
            show List.Forall₂ _ _ (Slice.set _ _ _).val
            simp only [Slice.set_val_eq,e]
            exact .cons one rest
      · cases same h; exact all
  · cases same h; exact all

omit [Calls σ] in
theorem metas_ok {par storage keys t lookup heads scanned m}
    (h : global_symbol_metadata (σ := σ) par storage keys t lookup heads scanned = ok m) : Metas keys t lookup scanned m := by
  unfold global_symbol_metadata at h
  dsimp only at h
  split at h
  · rename_i none_
    cases same h
    have : t.symbols.val.length ≤ t.first_global.val := none_
    have := List.drop_eq_nil_of_le this
    refine .fresh (.inr this) ?_
    rw [this]
    exact .nil
  · rename_i more_
    peel h with n count
    peel h with b seen
    peel h with u note
    cases c : lookup.tables with
    | some c' =>
      rw [c] at h
      exact .cached c (same h).symm
    | none =>
      rw [c] at h
      cases scanned with
      | none => exact .fresh (.inl c) (fresh_ok h)
      | some rows =>
        dsimp only at h
        split at h
        · exact .fresh (.inl c) (fresh_ok h)
        · split at h
          · rename_i many
            cases same h
            refine .scanned c rfl ?_
            have := congrArg UScalar.val many
            simp only [Slice.len_val] at this
            have le : t.first_global.val ≤ t.symbols.len.val := by
              have : ¬t.symbols.len.val ≤ t.first_global.val := more_
              omega
            have total : n.val = t.symbols.len.val - t.first_global.val := by diff count using le
            rw [show t.symbols.len.val = t.symbols.val.length from rfl] at total
            rw [List.length_drop]
            show m.val.length = _
            simp only [Slice.length] at this
            omega
          · exact .fresh (.inl c) (fresh_ok h)

#print axioms metas_ok
end bald_input_parse
