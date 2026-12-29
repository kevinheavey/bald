import DriverScopeDisk
import DriverProductionObserveInput

/-! The early classifier counts the complete section directories before
discarding anything. Carry just their lengths through the ordered eager
reads. The two ordinary ELF64 files use e_shnum directly. -/
namespace LinkReference.Equivalence.DriverClassPrep
open DriverProductionRoot (Front Inputs Raw expand diskBytes)
open DriverProductionObserve (paths)
open DriverScopeDisk (Reads)
open Relr.Elf (number)
open LinkRoutes (Types)

variable {T : Types} {disk : CoreLink.Files} {front : Front T} {x : T.Settings}
  {batch : Inputs T.Object}

/-- This is a local reader obligation on each retained input. No bound on
the batch, correspondence of symbols or interpretation of a drop mask. -/
def Retained {α : Type} (size : α → Nat) (rows : Inputs α) : Prop :=
  ∀ row ∈ rows, size row.object = number row.bytes 60 2

theorem directories (reads : Reads disk .caller)
    (opened : expand front disk x paths = some batch) :
    batch.map (fun row => number row.bytes 60 2) = [8,6] := by
  have bytes := diskBytes opened
  change (do
    let a ← disk.read "a.o"
    let b ← disk.read "b.o"
    pure [a,b]) = some (batch.map Raw.bytes) at bytes
  rw [reads.readA,reads.readB] at bytes
  have eq : batch.map Raw.bytes = [DriverScopeDisk.first .caller,LinkShared.second] :=
    (Option.some.inj bytes).symm
  have rows := congrArg (List.map fun b => number b 60 2) eq
  rw [List.map_map] at rows
  refine rows.trans ?_
  kernel_rfl

theorem sizes (reads : Reads disk .caller)
    (opened : expand front disk x paths = some batch)
    {us : List T.Object} (files : us = batch.map Raw.object)
    {size : T.Object → Nat} (kept : Retained size batch) :
    us.map size = [8,6] := by
  rw [files,List.map_map]
  exact (List.map_congr_left kept).trans (directories reads opened)

/-- A lost header, even in section zero or a discarded row, violates the
handoff. A matching total alone would also accept the reversed pair. -/
theorem shifted (reads : Reads disk .caller)
    (opened : expand front disk x paths = some batch)
    {size : T.Object → Nat}
    (bad : (batch.map Raw.object).map size ≠ [8,6]) : ¬ Retained size batch :=
  fun kept => bad (sizes reads opened rfl kept)

#print axioms directories
#print axioms sizes
#print axioms shifted
end LinkReference.Equivalence.DriverClassPrep
