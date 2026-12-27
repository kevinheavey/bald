import IncrementalElfLeadsJump
import IncrementalElfNames

/-! Interpret an address by looking up the body there after at most one
forwarding jump. A body table records file, symbol, section and value.
This fragment excludes distinct destinations folded onto one address. -/
open Aeneas Aeneas.Std Result bald_elf_replace_arch
open IncrementalElfNames
namespace IncrementalElfLeads

abbrev Meaning := ChangedNames.Meaning IncrementalElfNames.File

structure Layout where
  address : Row → Std.U64
  bodies : List Row
  jumps : Nat → Option (List Std.U8)

def lookup (l : Layout) (pc : Nat) : Option Meaning :=
  (l.bodies.find? fun r => (l.address r).val == pc).map Row.place

def follow (l : Layout) (pc : Nat) : Option Meaning :=
  match l.jumps pc with
  | none => lookup l pc
  | some bytes => (jump pc bytes).bind (lookup l)

/-- Local layout facts about a single function, independent of the
contents of any caller's relocation field. -/
structure Body (l : Layout) (r : Row) : Prop where
  present : r ∈ l.bodies
  unique : ∀ q ∈ l.bodies, (l.address q).val = (l.address r).val → q.place = r.place
  direct : l.jumps (l.address r).val = none

theorem located {l : Layout} {r : Row} (h : Body l r) :
    lookup l (l.address r).val = some r.place := by
  unfold lookup
  have aux (xs : List Row) (mem : r ∈ xs)
      (same : ∀ q ∈ xs, (l.address q).val = (l.address r).val → q.place = r.place) :
      (xs.find? fun q => (l.address q).val == (l.address r).val).map Row.place = some r.place := by
    induction xs with
    | nil => simp at mem
    | cons x xs ih =>
      by_cases hit : (l.address x).val = (l.address r).val
      · simp [List.find?,hit,same x List.mem_cons_self hit]
      · have tail := ih ((List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction))
          (fun q hq => same q (List.mem_cons_of_mem _ hq))
        have miss : ((l.address x).val == (l.address r).val) = false := by simpa using hit
        simpa only [List.find?,miss] using tail
  exact aux _ h.present h.unique

/-- Either the body occupies this entry or the entry contains exactly
the code returned by the replacement machine for that body. -/
inductive Entry (l : Layout) (pc : Std.U64) (r : Row) : Prop where
  | direct (same : pc = l.address r)
  | moved {guarded code}
      (run : Machine.thunk .X86_64 guarded pc (l.address r) = ok (.Ok code))
      (installed : l.jumps pc.val = some code.val)

theorem arrives {l : Layout} {pc : Std.U64} {r : Row} (body : Body l r) (entry : Entry l pc r) :
    follow l pc.val = some r.place := by
  cases entry with
  | direct same => rw [same,follow,body.direct]; exact located body
  | moved run installed =>
    rw [follow,installed]
    simp only [forwarded run,Option.bind_some]
    exact located body

#print axioms located
#print axioms arrives
end IncrementalElfLeads
