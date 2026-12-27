import IncrementalElfWrittenSample

/-! Three independent boundaries. The room can claim the right address
but map it one byte late. A successful jump encoder can be given the
wrong destination. A kept piece cannot silently rebind its old field. -/
open Aeneas Aeneas.Std IncrementalElfJoined.Sample
open IncrementalElfNames.Cases (key fresh weak)
open IncrementalElfLeads.Cases (scan)
open bald_elf_replace_placed (Room)
namespace IncrementalElfWritten.Example

variable (mode : Bool) (buf : IncrementalElfLeads.Data) (code : alloc.vec.Vec Std.U8)

def shifted : Slice Room := .from [⟨8192#u64,11#u64,code⟩] (by simp; scalar_tac)

theorem wrongRoom (made : Made code) :
    ¬Prepared { job mode buf code with rooms := shifted code } := by
  intro h
  have home := h.home.inside ⟨8192#u64,11#u64,code⟩ List.mem_cons_self (by
    change (8192#u64).val ≤ (8192#u64).val ∧ (8192#u64).val - (8192#u64).val < code.val.length
    rw [nine made]
    decide)
  change (11#u64).val + ((8192#u64).val - (8192#u64).val) = 10 at home
  exact absurd home (by decide)

theorem wrongTarget (q : IncrementalElf.Moving.Queue) :
    ¬View { job mode buf code with target := 12280#u64 } q (model buf code) (link false) (link true) jobs := by
  intro h
  have picked : IncrementalElfLeads.selected scan (link false) key = some fresh := by
    simp [IncrementalElfLeads.selected,scan,IncrementalElfNames.strong,fresh,weak]
  have addr := (h.picked key fresh picked).2.1
  change 12288#u64 = 12280#u64 at addr
  exact absurd addr (by decide)

theorem wrongLedger :
    let j := job mode buf code
    ¬Ledger { j with new := { j.new with names := fun _ => 12288 } } (model buf code).out.entry := by
  intro j h
  have wrong := (h (callerPiece buf) List.mem_cons_self key List.mem_cons_self).2
  change 12288 = (8192#u64).val at wrong
  exact absurd wrong (by decide)

#print axioms wrongRoom
#print axioms wrongTarget
#print axioms wrongLedger
end IncrementalElfWritten.Example
