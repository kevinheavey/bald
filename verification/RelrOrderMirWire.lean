import RelrOrderMirProof

/-!
Read back all four RELA fields and split by the exact count computed
from the stable order. Only the corollary connecting to the relative
loader restricts the type and symbol.
-/
namespace Relr.RustOrder

open RustTables FileHistory Store

def Fits (r : Rela) :=
  r.offset < 2^64 ∧ r.sym < 2^32 ∧ r.kind < 2^32 ∧ -(2^63) ≤ r.addend ∧ r.addend < 2^63

def triples : List Rela → List Nat
  | [] => []
  | r :: rs => r.offset :: Mir.info r :: (r.addend % 2^64).toNat :: triples rs

def readRows : List Nat → Option (List Rela)
  | [] => some []
  | p :: i :: a :: more =>
    (readRows more).map (⟨p, i / 2^32, i % 2^32, signed a⟩ :: ·)
  | _ => none

def decode (bs : List Nat) :=
  if bs.length % 24 = 0 then readRows (readWords 8 false (bs.length/8) bs) else none

private theorem triples_length (xs : List Rela) : (triples xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [triples, List.length_cons, ih]; omega

theorem serialized (xs : List Rela) : xs.flatMap Mir.encode = serialize 8 false (triples xs) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, ih, Mir.encode, triples, serialize, order, Bool.false_eq_true,
      ite_false, List.append_assoc]

theorem extent (xs : List Rela) : (xs.flatMap Mir.encode).length = 24 * xs.length := by
  rw [serialized, byteSize, triples_length, ← Nat.mul_assoc]

private theorem info_exact {r : Rela} (fits : Fits r) : Mir.info r = 2^32 * r.sym + r.kind := by
  rw [Mir.info, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt fits.2.2.1]

private theorem signed_exact (x : Int) (lo : -(2^63) ≤ x) (hi : x < 2^63) :
    signed (x % 2^64).toNat = x := by
  unfold signed
  by_cases neg : x < 0
  · have e : x % 2^64 = x + 2^64 := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have cast := Int.toNat_of_nonneg (a := x + 2^64) (by omega)
    rw [e]; split <;> omega
  · have cast := Int.toNat_of_nonneg (a := x) (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

private theorem roundtrip (xs : List Rela) (ok : ∀ r ∈ xs, Fits r) :
    (∀ a ∈ triples xs, a < 256^8) ∧ readRows (triples xs) = some xs := by
  induction xs with
  | nil => simp [triples, readRows]
  | cons r rs ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨fits, back⟩ := ih ok.2
    have h := info_exact ok.1
    obtain ⟨a,b,c,lo,hi⟩ := ok.1
    have sym : Mir.info r / 2^32 = r.sym := by omega
    have kind : Mir.info r % 2^32 = r.kind := by omega
    simp only [triples, List.forall_mem_cons, readRows, sym, kind, signed_exact _ lo hi, back,
      Option.map_some]
    have bound : r.addend % 2^64 < 2^64 := Int.emod_lt_of_pos _ (by decide)
    have cast := Int.toNat_of_nonneg (Int.emod_nonneg r.addend (b := 2^64) (by decide))
    exact ⟨⟨a, by omega, by omega, fits⟩, trivial⟩

theorem read_back (xs : List Rela) (ok : ∀ r ∈ xs, Fits r) :
    decode (xs.flatMap Mir.encode) = some xs := by
  have len := extent xs
  have split : (xs.flatMap Mir.encode).length/8 = (triples xs).length := by
    rw [triples_length]; omega
  obtain ⟨fits,back⟩ := roundtrip xs ok
  rw [decode, ite_eq_left (by omega), split, serialized, readSerialized _ _ _ fits, back]

variable {sort : Mir.Sorter}

theorem wire (stable : Stable sort) (k : Nat) (xs : List Rela) (ok : ∀ r ∈ xs, Fits r) :
    ∃ o, Mir.new sort k xs = some o ∧ o.split = (lead k xs).length ∧
      (Mir.table o).length = 24 * xs.length ∧
      decode (Mir.table o) = some (lead k xs ++ rest k xs) ∧
      decode ((Mir.table o).take (24 * o.split)) = some (lead k xs) ∧
      decode ((Mir.table o).drop (24 * o.split)) = some (rest k xs) := by
  have perm := List.filter_append_perm (fun r : Rela => r.kind == k) xs
  have l : ∀ r ∈ lead k xs, Fits r := fun r hr => ok r (List.mem_filter.mp hr).1
  have t : ∀ r ∈ rest k xs, Fits r := fun r hr => ok r (List.mem_filter.mp hr).1
  rw [new_exact stable]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact (extent _).trans (congrArg (24 * ·) perm.length_eq)
  · exact read_back _ (List.forall_mem_append.mpr ⟨l,t⟩)
  · simp only [Mir.table, List.flatMap_append, ← extent (lead k xs), List.take_left]
    exact read_back _ l
  · simp only [Mir.table, List.flatMap_append, ← extent (lead k xs), List.drop_left]
    exact read_back _ t

def tags (l : Layout) (address size count : Nat) (idx : Option Nat) :=
  [FileHistory.word 8 false l.addrTag address, FileHistory.word 8 false l.sizeTag size] ++
    (match idx with
    | none => []
    | some slot => [FileHistory.word 8 false slot count])

theorem writes (stable : Stable sort) (k : Nat) (xs : List Rela) (l : Layout)
    (a cap : Nat) (idx : Option Nat) :
    Mir.rebuild sort k xs l a cap idx =
      some (if 24 * xs.length ≤ cap then
        some (putAll (⟨l.offset a, (lead k xs ++ rest k xs).flatMap Mir.encode⟩ ::
          tags l a (24 * xs.length) (lead k xs).length idx))
        else none) := by
  have plen : (lead k xs ++ rest k xs).length = xs.length :=
    (List.filter_append_perm (fun r : Rela => r.kind == k) xs).length_eq
  have len : (lead k xs).length ≤ xs.length := List.length_filter_le _ _
  cases idx <;>
    simp only [Mir.rebuild, new_exact stable, Mir.table, Mir.prefixOf, extent, plen,
      ite_eq_left len, List.take_left, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def] <;> simp [tags] <;>
    split <;> split <;> first | rfl | omega

def relativeRows (rows : Dual.Rows) : List Rela :=
  rows.map fun r => ⟨r.1,0,8,signed r.2⟩

private theorem same_table (rs : Dual.Rows) (ok : Dual.Representable rs) :
    (relativeRows rs).flatMap Mir.encode = Dual.encodeRela rs := by
  rw [serialized, Dual.encodeRela]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [Dual.Representable,List.forall_mem_cons] at ok
    have h := ih ok.2
    simp only [relativeRows] at h ⊢
    simp only [List.map_cons, triples, Dual.triples, h, (signed_bits _ ok.1.2).2.2]
    simp [Mir.info]

/-- The production order, including the optional count, for the x86-64
symbol-free rows supported by the mixed loader. -/
theorem rebuild_exact (stable : Stable sort) (l : Layout) (e : Dual.Edit) (rs : Dual.Rows)
    (ok : Dual.Representable rs) (idx : Option Nat) :
    Mir.rebuild sort 8 (relativeRows rs) l e.address e.capacity idx =
      some (if 24 * rs.length ≤ e.capacity then some (Dual.Rebuild.rebuild l e rs idx) else none) := by
  have front : lead 8 (relativeRows rs) = relativeRows rs := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    rfl
  have tail : rest 8 (relativeRows rs) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp
  have size : (relativeRows rs).length = rs.length := List.length_map _
  rw [writes stable, front, tail, List.append_nil, same_table rs ok, size]
  cases idx <;> simp [Dual.Rebuild.rebuild, Dual.rela_size, tags, Dual.Rebuild.countWrite]

end Relr.RustOrder
