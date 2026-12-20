import RelrRowHistory
import RelrPublished

/-! Match successful replacement to the independent projection of the
old table, the removal predicate and the list of incoming RELA records. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Attempts
open decode Reader Edit Replay

def project (b : Snapshot) (pos : Nat) : Published.Physical :=
  ⟨tableBytes b, field b.input pos 8⟩

def gone (e : Request) (x : Nat) := e.gone (scalar x)
def rows (e : Request) := e.rows.val.map (record e.kind)

def sites (e : Request) (xs : List Nat) :=
  Published.retained (gone e) xs ++ History.targets (rows e)

def grant (b : Snapshot) (e : Request) (xs : List Nat) :=
  allMapped (locations b) e.kind e.rows.val &&
    decide ((Relr.encode 8 (History.canonical (sites e xs))).length ≤ b.layout.relr.capacity.val / 8)

private theorem keptSites (e : Request) (xs : List Nat)
    (fit : ∀ x ∈ xs, x < History.modulus 8) :
    (kept e xs).map UScalar.val = Published.retained (gone e) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨size, rest⟩ := List.forall_mem_cons.mp fit
    have id : (scalar x : Std.U64).val = x := Nat.mod_eq_of_lt size
    specialize ih rest
    unfold kept Published.retained at *
    cases h : e.gone (scalar x) <;> simp [gone, h, id, ih]

private theorem candidates (b : Snapshot) (e : Request) (xs : List Nat)
    (fit : ∀ x ∈ xs, x < History.modulus 8)
    (mapped : allMapped (locations b) e.kind e.rows.val) :
    (inputs b e xs).map UScalar.val = sites e xs := by
  rw [inputs, List.map_append, keptSites e xs fit, sites, rows, destinations _ _ _ mapped]

theorem grantEq (b : Snapshot) (e : Request) (xs : List Nat)
    (fit : ∀ x ∈ xs, x < History.modulus 8) :
    grant b e xs ↔ canPublish b e xs := by
  by_cases mapped : allMapped (locations b) e.kind e.rows.val
  · simp [grant, canPublish, mapped, data, candidates b e xs fit mapped,
      byteSize, Nat.le_div_iff_mul_le (by decide : 0 < 8), Nat.mul_comm]
  · simp [grant, canPublish, mapped]

theorem stagedValue (loc : Locate) (k : Std.U32) (rs : List Rela)
    (mapped : allMapped loc k rs) (q : Nat) (m : History.Memory) :
    rs.foldl (update loc k q) (m q) = (rs.map (record k)).foldl (History.write 8) m q := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    have exactStep : update loc k q (m q) r = History.write 8 m (record k r) q := by
      rw [History.write, eligibleRecord]
      by_cases ok : packs k r
      · have addr : (loc r.offset).isSome := by
          simp [allMapped, ok] at mapped
          exact mapped.1
        have small : r.addend.bv.toNat < History.modulus 8 := r.addend.bv.isLt
        simp only [update, hits, decide_eq_true ok, addr, Bool.true_and, beq_iff_eq,
          ite_true, show (record k r).site = r.offset.val from rfl,
          show (record k r).addend = r.addend.bv.toNat from rfl, Nat.mod_eq_of_lt small]
        simp only [eq_comm (a := q)]
      · simp [update, hits, ok]
    have tail : allMapped loc k rs := by
      by_cases ok : packs k r
      · simp [allMapped, ok] at mapped
        simpa [allMapped] using mapped.2
      · simpa [allMapped, ok] using mapped
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, exactStep]
    exact ih tail _

/-- The reference does not inspect the editor's queue or selected slots.
It independently takes the last eligible addend from the request. -/
theorem patchProjection (b : Snapshot) (e : Request) (q pos : Nat) (r : Published.Reference)
    (h : Published.Agrees 8 false q (project b pos) r)
    (tags : Tags)
    (read : expectedTable (imageFromBytes b.input) =
      .found tags (readWire 8 false (tableBytes b)))
    (mapped : allMapped (locations b) e.kind e.rows.val)
    (table : tableBytes (nextImage b e) = data (inputs b e (readWire 8 false (tableBytes b))))
    (word : field (nextImage b e).input pos 8 = staged b e q (field b.input pos 8)) :
    Published.Agrees 8 false q (project (nextImage b e) pos)
      (Published.patch q (gone e) (rows e) r) := by
  have fit (x) (hx : x ∈ readWire 8 false (tableBytes b)) := (h.addresses x hx).2
  apply Published.patched q _ _ h
  · intro x hx
    rw [rows, destinations _ _ _ mapped] at hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact u.bv.isLt
  · rw [table, inputs, readPlan _ _ _ read]
    exact congrArg History.canonical (candidates b e _ fit mapped)
  · rw [word]
    exact stagedValue _ _ _ mapped q (fun _ => field b.input pos 8)

#print axioms grantEq
#print axioms stagedValue
#print axioms patchProjection
end Relr.Extracted.Attempts
