import LinkCommonTarget
import LinkSelectionRaw

/-! Run the generated cache-writing selector with the original ELF
types. The target consumes just the collision, rank and definition. -/
open Aeneas Aeneas.Std Result
open LinkResolve LinkBinding.Common LinkReference.Extracted
namespace LinkReference.Stream
open Selector Interleaved bald_resolve_binding.bald_input_types
open bald_elf_replace_reloc
set_option maxHeartbeats 2500000

variable {ds : List Defn} {k : Nat}

theorem raw_scan (p : Inputs) (i : Std.Usize) (s : Sections) (fit : Bounded ds k) :
    scan p i s (rows ds k) = ok (project i s (rawAfter p k ds)) := by
  have run := projected_replay p i s k ds (false,false,start p.initial)
  rw [raw_replay p fit,bind_ok] at run
  exact run

theorem raw_pick (p : Inputs) (i : Std.Usize) (s : Sections) (fit : Bounded ds k)
    (lookup : InputSymbolId → Target) (weak : Bool) (base : Std.U64) :
    pick p i s (rows ds k) lookup weak base =
      pick p i s (rows (ds.map canonical) k) lookup weak base := by
  rw [pick,pick,raw_scan p i s fit,scan_rows _ _ _ _ _ fit.valid,bind_ok,bind_ok,
    (insensitive ds k).1,(insensitive ds k).2]
  cases pending : (summary ds k).pending
  · cases old : (summary ds k).ordinary.winner <;>
      simp [project,rawAfter,snapshot,represent,pending,image,old,start,tagged]
  · simp [project,rawAfter,snapshot,represent,pending,Interleaved.storage]

end LinkReference.Stream
