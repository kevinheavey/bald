import DriverProductionNames
import DriverObjectIdBridgeRows

/-! From the GNU object parser to the confirm and length fields consumed
by binding. Row indices here are relative to first_global. -/
open Aeneas Aeneas.Std Result LinkBytes
open BaldStage (Parsed Spells)
open bald_input_parse
open Relr.Elf.Objects (FileInfo readInfoAs)
namespace DriverProductionNames

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {u : Parsed τ} {keys : Keys} {f : FileInfo}

def globals (u : Parsed τ) (f : FileInfo) := f.symbols.toList.drop u.file.first_global.val

/-- Pair every global row with its reference symbol and retain the
witness that its spelling occurs in the input scope. -/
structure Rows (keys : Keys) (u : Parsed τ) (f : FileInfo) : Prop where
  length : u.file.gsym_meta.val.length = (globals u f).length
  row : ∀ (i : Nat) m, u.file.gsym_meta.val[i]? = some m →
    ∃ s, (globals u f)[i]? = some s ∧ Spells u s.name ∧
      (m.c.val,m.len.val) = ((lookOf keys).hash s.name,s.name.length)

theorem rows_of {b} (read : BaldStage.ReadsTables u b f)
    (metas : List.Forall₂ (fun m s => m.len.val = s.name.length ∧ m.c.val = (lookOf keys).hash s.name ∧
      m.h.val % 16 = (lookOf keys).route s.name) u.file.gsym_meta.val (globals u f)) :
    Rows keys u f := by
  obtain ⟨count,each⟩ := List.forall₂_iff_get.mp metas
  refine ⟨count,fun i m at_ => ?_⟩
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have rt : i < (globals u f).length := by omega
  obtain ⟨len,hash,_⟩ := each i lt rt
  have there := List.getElem?_eq_getElem rt
  refine ⟨_,there,.inl ?_,Prod.ext hash len⟩
  unfold globals at there
  rw [List.getElem?_drop,Array.getElem?_toList] at there
  have size := read.symbols.1
  have bound := (Array.getElem?_eq_some_iff.mp there).1
  have here := List.getElem?_eq_getElem (show u.file.first_global.val + i < u.file.symbols.val.length by omega)
  exact ⟨_,List.mem_of_getElem? here,(read.symbols.2 _ _ _ here there).spelling⟩

theorem parsed_rows {σ : Type} [Foreign σ] [Calls σ] (layouts : Layouts σ)
    {par storage options} {nm : Str} {d : Slice Std.U8} {a}
    (hash : KeysOf (σ := σ) storage keys)
    (gnu : options.lld = false) (cache : CacheHolds storage options a) (before : ScanHolds storage options a)
    (small : d.val.length < 2^32)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (same_ : Carried a u.file) (carried : u.file.gsym_meta.val = a.gsym_meta.val.map nameRow)
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    Rows keys u f := by
  exact rows_of (object_file_reads layouts gnu run same_ read)
    (object_file_names layouts gnu (DriverObjectIdBridge.lookup_law hash)
      cache before small run same_ carried read)

/-- Same list of positions, including every repetition and the empty list.
No sorting, first-match convention or uniqueness of symbol occurrences. -/
theorem positions {us : List (Parsed τ)} {extra : List ReadAt} {r : ReadAt}
    (pass : check keys us extra = true) (asked : r ∈ us.flatMap reads ++ extra) (mem : u ∈ us) (rows : Rows keys u f) :
    ((List.range u.file.gsym_meta.val.length).filter fun i =>
      u.file.gsym_meta.val[i]?.any fun m => decide ((m.c.val,m.len.val) = (inspect keys r).1)) =
    ((List.range (globals u f).length).filter fun i =>
      (globals u f)[i]?.any fun s => decide (s.name = spelling r)) := by
  rw [← rows.length]
  refine List.filter_congr fun i hi => ?_
  have get := List.getElem?_eq_getElem (List.mem_range.mp hi)
  obtain ⟨s,there,named,eq⟩ := rows.row _ _ get
  simp only [get,there,Option.any_some,eq,matches_iff pass asked mem named]

#print axioms rows_of
#print axioms parsed_rows
#print axioms positions
end DriverProductionNames
