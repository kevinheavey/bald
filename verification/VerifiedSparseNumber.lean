import SparseNumber

/-! Indexed kernel checks for the two large sparse system files. -/
namespace VerifiedSparseNumber
open SparseFile LinkEvaluate

-- Repeated indexing into a long payload (especially the final directory)
-- dominates kernel reduction. Encode each write once, retaining its length
-- even when its high bytes are zero.
private def encode (xs : List UInt8) : Nat :=
  xs.foldr (fun c n => c.toNat + 256*n) 0

private theorem digit (xs : List UInt8) (i : Nat) (h : i < xs.length) :
    xs[i].toNat = encode xs >>> (8*i) % 256 := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i h)
  | cons x xs ih =>
    change _ = (x.toNat + 256 * encode xs) >>> (8*i) % 256
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.toNat_lt]
      rfl
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (8*i),Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 8]
      change _ = ((x.toNat + 256 * encode xs) / 256) >>> (8*i) % 256
      rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt x.toNat_lt,Nat.zero_add]
      exact ih i (Nat.lt_of_succ_lt_succ h)

def compress (ws : List (Nat × ByteArray)) :=
  ws.map fun (a,b) => (a,b.size,encode b.data.toList)

private def packedLookup : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a,len,n) :: ws, i =>
    if a ≤ i ∧ i-a < len then n >>> (8*(i-a)) % 256 else packedLookup ws i

private theorem read_eq (ws : List (Nat × ByteArray)) (i : Nat) :
    (look ws i).toNat = packedLookup (compress ws) i := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    change _ = packedLookup ((a,b.size,encode b.data.toList) :: compress ws) i
    unfold look packedLookup
    split
    · rename_i h
      exact digit b.data.toList (i-a) h.2
    · exact ih

-- Keep first-write precedence. A discarded write cannot supply any of
-- the 64 bytes, even if the block starts in the middle of a write.
private def overlap (lo : Nat) (ws : List (Nat × Nat × Nat)) :=
  ws.filter fun w => decide (w.1 < lo+64 ∧ lo-w.1 < w.2.1)

private theorem overlap_eq (lo p : Nat) (hp : p < 64) (ws : List (Nat × Nat × Nat)) :
    packedLookup ws (lo+p) = packedLookup (overlap lo ws) (lo+p) := by
  unfold overlap
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,len,n⟩ := w
    rw [List.filter_cons]
    split
    · unfold packedLookup; rw [ih]
    · rename_i miss
      rw [packedLookup.eq_2,ite_eq_right]
      · exact ih
      · exact fun h => miss (decide_eq_true ⟨Nat.lt_of_le_of_lt h.1 (Nat.add_lt_add_left hp lo),
          Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_add_right lo p) a) h.2⟩)

-- Prove the range bound directly to keep the block proofs at propext.
private theorem bound : ∀ p ∈ List.range 64, p < 64 := by decide +kernel

section
variable {ws : List (Nat × ByteArray)} {rows : List (Nat × Nat × Nat)}
  (packed : compress ws = rows)
include packed

private theorem byte_eq (lo p : Nat) (hp : p < 64) :
    (look ws (lo+p)).toNat = packedLookup (overlap lo rows) (lo+p) := by
  rw [read_eq,packed,overlap_eq lo p hp]

private theorem digits_eq (lo : Nat) (ps : List Nat) (h : ∀ p ∈ ps, p < 64) :
    ps.foldr (fun p n => (look ws (lo+p)).toNat + 256*n) 0 =
    ps.foldr (fun p n => packedLookup (overlap lo rows) (lo+p) + 256*n) 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldr_cons,List.foldr_cons,byte_eq packed lo p (h p (.head _)),
        ih (fun i hi => h i (.tail _ hi))]

private def checks (ws : List (Nat × Nat × Nat)) (lo n : Nat) (ps : List Nat) :=
  ps.all fun p => packedLookup (overlap lo ws) (lo+p) == n >>> (8*(lo+p)) % 256

private theorem checks_eq (lo n : Nat) (ps : List Nat) (h : ∀ p ∈ ps, p < 64) :
    (ps.all fun p => (look ws (lo+p)).toNat == n >>> (8*(lo+p)) % 256) =
    checks rows lo n ps := by
  unfold checks
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,List.all_cons,byte_eq packed lo p (h p (.head _)),
        ih (fun i hi => h i (.tail _ hi))]

end

-- Assemble candidate digits in reverse list order. Neither verification
-- path below relies on the correctness of this assembly.
def pack (ws : List (Nat × Nat × Nat)) : Nat :=
  ws.foldr (fun (p,len,data) acc =>
    let lo := 8*p
    let hi := lo + 8*len
    acc % (1 <<< lo) + (data <<< lo) + ((acc >>> hi) <<< hi)) 0

open Lean Elab Command

-- Preserve the names of the existing SystemImport certificates.
private def certificate (id : Name) : CommandElabM Ident := do
  match ← getCurrNamespace with
  | `SystemImport => return mkIdent (`HotImportNumber ++ id)
  | `SystemExport => return mkIdent (`HotExportNumber ++ id)
  | _ => throwUnsupportedSyntax

-- Activate only around numbered_file. Leave its sum, Same predicate,
-- and file theorems to the original elaborator.
scoped elab_rules : command
  | `(computed $x:ident : Nat := part $i:num) => do
    let rows ← certificate `rows
    let packed ← certificate `packed
    -- Wait for numbered_file to declare shape, including its proof fields.
    if i.getNat == 0 then
      -- Only SystemImport needs the original local names in its equations.
      -- SystemExport.pack already names the object file.
      let legacy := (← getCurrNamespace) == `SystemImport
      let compress := mkIdent (if legacy then `compress else ``compress)
      let pack := mkIdent (if legacy then `pack else ``pack)
      let shape := mkIdent `shape
      elabCommand (← `(computed $rows : List (Nat × Nat × Nat) := $compress ($shape).1.2))
      elabCommand (← `(computed $packed : Nat := $pack $rows))
    let .lit (.natVal n) := (← getConstInfo ((← getCurrNamespace) ++ packed.getId)).value!
      | throwError "expected packed numeral"
    let v := (n >>> (512*i.getNat)) % 2^512
    let name := (← getCurrNamespace) ++ x.getId
    -- Match computed's raw literal and reducibility hints.
    liftTermElabM do
      addDecl (.defnDecl {
        name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v,
        hints := .abbrev, safety := .safe })
    let proof := mkIdent (x.getId.appendAfter "_is")
    let eq ← certificate `rows_is
    let part := mkIdent `part
    elabCommand (← `(theorem $proof : $part $i = $x := by
      exact (digits_eq $eq (64*$i) _ bound).trans (by decide +kernel)))
  | `(theorem $x:ident : Same $i:num := by decide +kernel) => do
    let rows ← certificate `rows
    let eq ← certificate `rows_is
    let whole := mkIdent `whole
    let same := mkIdent `Same
    -- Check all 64 bytes against the actual sum independently of part_is.
    -- Keep the generated auxiliary proof at its original Same type.
    let checked := mkIdent (x.getId.appendAfter "_checked")
    elabCommand (← `(private theorem $checked :
      checks $rows (64*$i) $whole (List.range 64) = true := by decide +kernel))
    elabCommand (← `(theorem $x : $same $i := by
      as_aux_lemma => exact (checks_eq $eq (64*$i) $whole _ bound).trans $checked))

end VerifiedSparseNumber
