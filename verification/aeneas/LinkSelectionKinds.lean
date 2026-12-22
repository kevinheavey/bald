import LinkSelectionReplay

/-! The reference merges STT_OBJECT and STT_COMMON at SHN_COMMON.
Rust also remembers the original type of the first request installed
in a free or weak slot. The type survives later merges and displacement. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkResolve LinkObjects LinkReference.Extracted
namespace LinkReference.Interleaved
open Selector
set_option maxHeartbeats 2000000

/-- Keep the low nibble read from each ELF row, even for SHN_COMMON. -/
def nativeDef (file i : Nat) (s : Relr.Elf.Objects.Symbol) : Defn :=
  { fromSymbol file i s with kind := s.kind }

def canonical (d : Defn) : Defn :=
  if d.common.isSome then {d with kind := 1} else d

theorem canonical_symbol (file i : Nat) (s : Relr.Elf.Objects.Symbol) :
    canonical (nativeDef file i s) = fromSymbol file i s := by
  by_cases tag : s.sect = inputCommon <;> simp [nativeDef,canonical,fromSymbol,tag]

theorem insensitive (ds : List Defn) (k : Nat) :
    summary (ds.map canonical) k = summary ds k ∧
      installed (ds.map canonical) k = installed ds k := by
  rw [← List.reverse_reverse ds]
  generalize ds.reverse = xs
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons d xs ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton,Selector.append,Selector.append,
      append_installed,append_installed,ih.1,ih.2]
    cases h : d.common <;> simp [canonical,h,Summary.add]

def firstKind (ds : List Defn) (k : Nat) : Std.U8 :=
  match (rows ds k).find? decisive with
  | some d => if d.common.isSome then (scalar d.kind : Std.U8) &&& 15#u8 else 1#u8
  | none => 1#u8

theorem append_kind (ds : List Defn) (k : Nat) (d : Defn) :
    firstKind (ds ++ [d]) k =
      if d.key = k ∧ (summary ds k).free ∧ d.common.isSome then
        (scalar d.kind : Std.U8) &&& 15#u8 else firstKind ds k := by
  have more : rows (ds ++ [d]) k = rows ds k ++ rows [d] k := by simp [rows]
  simp only [firstKind,more,List.find?_append,free_iff]
  cases old : (rows ds k).find? decisive with
  | some x => simp
  | none =>
    by_cases key : d.key = k <;> cases common : d.common <;> cases weak : d.weak <;>
      simp [rows,key,common,decisive,weak]

theorem row_map (ds : List Defn) (k : Nat) :
    rows (ds.map canonical) k = (rows ds k).map canonical := by
  have same (d : Defn) : (canonical d).key = d.key := by cases h : d.common <;> simp [canonical,h]
  simp [rows,List.filter_map,same,Function.comp_def]

end LinkReference.Interleaved
