import LinkReferenceArch

/-! AAELF64 PATCHINST. Resolve each replacement after archive and
section selection and before identifying address pairs or allocating
GOT slots and branch veneers. Each patch starts a fresh expression. -/
namespace LinkReference.AArch64.Patch
open Arch LinkObjects LinkPlan LinkResolve Relr.Elf

def patches (r : Fixup) := if r.code == 316 then r.terms else r.more

/-- Script symbols share resolver section zero. Only assignments
whose output symbol is SHN_ABS can supply instructions. -/
def absolute (j : Job) (d : Defn) :=
  j.absoluteIds.contains d.sectionId &&
    j.options.definitions.all fun a => a.defn.key != d.key || a.owner.isNone

def valid (j : Job) (t : Term) :=
  t.code == 316 && (t.winner j).all fun d =>
    let x := (d.value : Int) + t.addend
    absolute j d && decide (0 ≤ x ∧ x < 2^32)

/-- An undefined symbol has no effect. The last resolved patch wins
even when other relocation offsets intervene in the input table.
Only the provisional script sizing pass can use a placeholder word.
The final build always checks every selected patch before writing. -/
def resolve (j : Job) (r : Fixup) (trial : Bool := false) : ResultOf Fixup := do
  let ts := patches r
  need (trial || ts.all (valid j)) "expected absolute PATCHINST symbol and unsigned word"
  let raw := {r with more := []}
  let some t := ts.reverse.find? (fun t => (t.winner j).isSome) | return raw
  let some d := t.winner j | throw "missing PATCHINST definition"
  let w := if trial then r.original else ((d.value : Int) + t.addend).toNat
  return {raw with code := 316, original := w, operand := none, addend := 0, relax := false}

def select (j : Job) (rs : List Fixup) (trial : Bool := false) : ResultOf (List Fixup) :=
  if rs.any (fun r => r.code == 316 || !r.more.isEmpty) then
    rs.mapM fun r => resolve j r trial
  else pure rs

def emit (pc : Nat) (r : Fixup) : ResultOf (List Site) := do
  need (pc % 4 == 0 && r.original < 2^32) "unaligned PATCHINST or invalid word"
  return [word r.owner r.offset r.original]

end LinkReference.AArch64.Patch
