import WasmText

/-! A flat list of the 98 keys that forbid an operand. All entries in
one row have the row's byte length. The empty rows are intentional. -/
open Aeneas Aeneas.Std Result Wasm.Text
namespace Wasm.Spelling

def row : Nat → List Str
  | 2 => [toStr "-M", toStr "-S", toStr "-h", toStr "-r", toStr "-s", toStr "-t", toStr "-v"]
  | 3 => [toStr "-dn", toStr "-dy"]
  | 4 => [toStr "--dn", toStr "--dy", toStr "-pie"]
  | 5 => [toStr "--pie", toStr "-fork", toStr "-perf"]
  | 6 => [toStr "--fork", toStr "--help", toStr "--perf", toStr "--time", toStr "-repro"]
  | 7 => [toStr "--repro", toStr "--stats", toStr "--trace", toStr "-shared", toStr "-static"]
  | 8 => [toStr "--no-pie", toStr "--shared", toStr "--static", toStr "-Bstatic", toStr "-no-fork"]
  | 9 => [toStr "--Bstatic", toStr "--end-lib", toStr "--no-fork", toStr "--verbose", toStr "--version", toStr "-Bdynamic"]
  | 10 => [toStr "--Bdynamic", toStr "--demangle", toStr "--help-all", toStr "--no-entry", toStr "-Bsymbolic"]
  | 11 => [toStr "--Bsymbolic", toStr "--print-map", toStr "--start-lib", toStr "--strip-all", toStr "-non_shared"]
  | 12 => [toStr "--export-all", toStr "--no-threads", toStr "--non_shared", toStr "--save-temps", toStr "-call_shared"]
  | 13 => [toStr "--call_shared", toStr "--emit-relocs", toStr "--gc-sections", toStr "--help-hidden", toStr "--incremental", toStr "--no-demangle", toStr "--no-warnings", toStr "--relocatable", toStr "--stack-first", toStr "--strip-debug"]
  | 14 => [toStr "--export-table", toStr "--import-table"]
  | 15 => [toStr "--shared-memory", toStr "--whole-archive"]
  | 16 => [toStr "--check-features", toStr "--disable-verify", toStr "--export-dynamic", toStr "--fatal-warnings", toStr "--growable-table", toStr "--no-gc-sections", toStr "--no-incremental", toStr "--no-stack-first", toStr "--noinhibit-exec"]
  | 17 => [toStr "--allow-undefined"]
  | 18 => [toStr "--experimental-pic", toStr "--import-undefined", toStr "--no-export-memory", toStr "--no-whole-archive"]
  | 19 => [toStr "--no-check-features", toStr "--no-export-dynamic", toStr "--no-fatal-warnings", toStr "--no-shlib-sigcheck", toStr "--print-gc-sections"]
  | 20 => [toStr "--no-growable-memory"]
  | 21 => [toStr "--merge-data-segments"]
  | 22 => [toStr "--compress-relocations", toStr "--no-color-diagnostics", toStr "--no-print-gc-sections"]
  | 23 => [toStr "--cooperative-threading"]
  | 24 => [toStr "--lto-debug-pass-manager", toStr "--no-merge-data-segments"]
  | 25 => [toStr "--warn-unresolved-symbols"]
  | 26 => [toStr "--error-unresolved-symbols", toStr "--thinlto-emit-index-files"]
  | 27 => [toStr "--allow-multiple-definition"]
  | 28 => [toStr "--thinlto-emit-imports-files"]
  | 30 => [toStr "--no-allow-multiple-definition"]
  | _ => []

def keys := (List.range 31).flatMap row

set_option maxHeartbeats 2000000 in
theorem count : keys.length = 98 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem labels : (List.range 31).all (fun n => (row n).all fun s => (bytes s).length == n) := by
  decide +kernel

theorem allowed (key : Str) : key ∈ row (bytes key).length ↔ key ∈ keys := by
  rw [keys,List.mem_flatMap]
  constructor
  · intro mem
    refine ⟨_,List.mem_range.mpr ?_,mem⟩
    by_contra large
    have h : row (bytes key).length = [] := by
      unfold row
      split <;> first | rfl | omega
    simp [h] at mem
  · rintro ⟨n,lt,mem⟩
    have here := List.all_eq_true.mp labels n lt
    have size := beq_iff_eq.mp (List.all_eq_true.mp here key mem)
    rw [size]
    exact mem

#print axioms count
#print axioms labels
#print axioms allowed
end Wasm.Spelling
