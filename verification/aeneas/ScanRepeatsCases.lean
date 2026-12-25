import RelocScanLoop

/-! A list with repeats, in both of the ways that Bald removes them. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_loop bald_reloc_scan_loop.bald_reloc_scan
namespace ScanRepeatsCases

private def entry (n : Nat) : bald_got_key.GotEntry := .Addr (.Global ⟨BitVec.ofNat 32 n⟩)

private def shown : bald_got_key.GotEntry → Nat
  | .Addr (.Global g) => g.val
  | _ => 1000

/-- Ten entries of which four are new. -/
def RepeatsDense : Option (Bool × List Nat) :=
  match (got_demands.dense_addresses (alloc.vec.Vec.from (List.map entry [5,5,3,4,3,5,6,4,3,6]) (by simp; scalar_tac))).match with
  | .ok (b,v) => some (b,v.val.map shown)
  | _ => none

/-- The same with an entry of another kind at the end. The set of the fallback finds the rest. -/
def RepeatsMixed : Option (List Nat) :=
  match (dedup bald_got_key.GotEntry.Insts.CoreMarkerCopy bald_got_key.GotEntry.Insts.CoreCmpEq bald_got_key.GotEntry.Insts.CoreHashHash
      (alloc.vec.Vec.from (List.map entry [5,5,3,4,3,5,6,4,3,6]) (by simp; scalar_tac))).match with
  | .ok v => some (v.val.map shown)
  | _ => none

private def none_ {T : Type} : alloc.vec.Vec T := .from [] (by simp)

/-- A file that only names a variable behind a relaxed access. -/
def RepeatsRelaxed : Option (List Nat) :=
  match (ScanResult.deduped ⟨none,none_,none,true,false,false,none_,none,none_,none_,false,false,0#u8,false,false,
      .from [7#u32] (by simp; scalar_tac),none⟩).match with
  | .ok r => some (r.relaxed_imports.val.map (·.val))
  | _ => none

end ScanRepeatsCases
