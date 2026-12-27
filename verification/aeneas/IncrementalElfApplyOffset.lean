import IncrementalElfApplyMove
import IncrementalElfApplyCheck
import OverflowMode

/-! The offset closure from the checked MIR slice. PT_LOAD uses the
file extent, not the memory extent. The first hit wins. A caller
supplies the text of the missing-address diagnostic. -/
open Aeneas Aeneas.Std Result bald_elf_replace_placed
open ReplacedLink (Layout Placed)
namespace IncrementalElf.Apply

structure Segment where
  load : Bool
  offset : Std.U64
  vaddr : Std.U64
  filesz : Std.U64

def contains (a : Std.U64) (s : Segment) : Bool :=
  s.load && decide (s.vaddr.val ≤ a.val) && decide (a.val < min (2^64 - 1) (s.vaddr.val + s.filesz.val))

def resolve (checked : Bool) (segments : List Segment) (err : Std.U64 → String) (a : Std.U64) :
    Result (core.result.Result Std.U64 String) :=
  match segments.find? (contains a) with
  | none => ok (.Err (err a))
  | some s => do
    if checked then
      let delta ← a - s.vaddr
      let off ← s.offset + delta
      ok (.Ok off)
    else
      ok (.Ok (Std.U64.wrapping_add s.offset (Std.U64.wrapping_sub a s.vaddr)))

def resolver (checked : Bool) (segments : List Segment) (err : Std.U64 → String) : Moving.Resolver Unit :=
  let f := resolve checked segments err
  ⟨⟨⟨fun _ a => f a⟩,fun _ a => do let k ← f a; ok (k,())⟩,fun _ a => f a⟩

variable {checked : Bool} {segments : List Segment} {a : Std.U64} {s : Segment} {err : Std.U64 → String}

theorem mapped (first : segments.find? (contains a) = some s)
    (fit : s.offset.val + (a.val - s.vaddr.val) < 2^64) :
    ∃ o, (resolver checked segments err).call () a = ok (.Ok o) ∧
      o.val = s.offset.val + (a.val - s.vaddr.val) := by
  have inside := List.find?_some first
  simp [contains] at inside
  obtain ⟨d,sub,delta,_⟩ := Straight.result (UScalar.sub_spec (x := a) (y := s.vaddr) inside.2.1)
  have diff : d.val = a.val - s.vaddr.val := by omega
  obtain ⟨o,add,sum⟩ := Straight.result (UScalar.add_spec (x := s.offset) (y := d) (by
    rw [diff]; scalar_tac))
  refine ⟨o,?_,by rw [sum,diff]⟩
  change resolve checked segments err a = _
  cases checked
  · simp [resolve,first,(OverflowMode.sub64 sub).2,(OverflowMode.add64 add).2]
  · simp [resolve,first,sub,add]

theorem direct {rooms : List Room}
    (outside : ∀ r ∈ rooms, ¬PutBytes.Holds r a)
    (first : segments.find? (contains a) = some s)
    (fit : s.offset.val + (a.val - s.vaddr.val) < 2^64) :
    Located (resolver checked segments err) () rooms a (s.offset.val + (a.val - s.vaddr.val)) := by
  obtain ⟨o,get,eq⟩ := mapped (checked := checked) (err := err) first fit
  refine ⟨fun r h held => (outside r h held).elim,?_⟩
  intro _ other h
  rw [core.result.Result.Ok.inj (ok_injective (h.symm.trans get)),eq]

theorem missing (miss : segments.find? (contains a) = none) (q : Moving.Queue) (next : Stream)
    (machine : Mir.Machine) (kind : Kind) (n : Std.U64) (nz : n.val ≠ 0) (fits : n.val ≤ Std.Usize.max) :
    release (resolver checked segments err) () Mir.body machine kind (a,n,true) next Moving.noRooms q =
      ok (.Err (err a)) := by
  apply unmapped _ _ _ _ _ nz fits
  change resolve checked segments err a = _
  simp [resolve,miss]

/-- The decoded producer returns the actual put trace and finish on
every successful execution. No trace is required as input. -/
theorem fromMir {lib arch own loads tree} {N : Type} {new : Layout N UInt8}
    {gone fresh : List (Placed N UInt8)} {rooms : List Room}
    {rows : List Freed} {sections : List Plain} {machine : Mir.Machine} {kind : Kind} {length : Nat}
    (mir : Mir.Check.read checked lib arch own loads = .ok tree)
    (plan : Moving.Plan new gone fresh (Mir.trap machine) (fun a n => Mir.clears (kind a n)) length)
    (bound : length ≤ Std.Usize.max)
    (oldRows : List.Forall₂ (Abandons (resolver checked segments err) () rooms) rows gone)
    (newRows : List.Forall₂ (Copies (resolver checked segments err) () rooms) sections fresh) :
    Produces (resolver checked segments err) () rooms
      (run (resolver checked segments err) () tree machine kind rows sections) (Moving.requests (Mir.trap machine) gone fresh) := by
  rw [Mir.Check.accepted mir]
  exact produced plan bound oldRows newRows

#print axioms mapped
#print axioms direct
#print axioms missing
#print axioms fromMir
end IncrementalElf.Apply
