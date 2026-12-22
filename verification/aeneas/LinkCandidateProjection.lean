import LinkCandidateDirect
import LinkPatchRefreshProofs

/-! Project actual typed lookup results to the inputs of the standalone
cache reader. No admission result, edit, or output operation occurs in
the projection. -/
namespace LinkPatch.Builder.Row
open Aeneas Aeneas.Std Result PatchPolicy Admission Cache

structure Locations where
  base : Nat
  size : Nat
  hash : Option Slot
  window : Option Slot

def addressOf (base : Std.Usize) (s : Option Slot) := (s.map (address base)).getD 0

def special (r : Row) :=
  decide (some r.id = r.blob.symtab_idx ∨ some r.id = r.blob.eh_shndx)

def record (r : Row) (c : Columns) (o : Locations) : Stored.Record :=
  let old : Stored.Previous :=
    ⟨c.flag.val,⟨c.size.val,o.size⟩,⟨c.hash.val,addressOf r.blob.sechash_off o.hash⟩,
      ⟨c.window.val,addressOf r.blob.winhash_off o.window⟩,
      r.job.map (fun pair => (pair.1.val,pair.2.val)),r.special⟩
  let v := view r.windows
  let now : Stored.Current :=
    ⟨r.sec.sechash.val,r.sec.winhash.val,r.sec.executable,r.sec.body.offset.val,
      r.sec.body.len.val,r.target.map UScalar.val,Scan.windows (length v) v⟩
  ⟨old,now⟩

def project (r : Row) (c : Columns) (o : Locations) : Stored.Input :=
  ⟨r.record c o,Scan.memory r.data,(Scan.octets r.data).length,o.base⟩

structure Bound (r : Row) (c : Columns) (o : Locations) : Prop where
  read : columns r.blob r.id.val = some c
  valid : recognized c.flag.val
  full : r.cuts = none
  left : r.blob.sechash_slot.val[r.id.val]? = some o.hash
  right : r.blob.window_slot.val[r.id.val]? = some o.window
  fits : Fits r.blob.sechash_off o.hash
  room : Fits r.blob.winhash_off o.window
  sparse : Stored.mode c.flag.val ≠ 0 → o.hash = none
  relative : ∀ s ∈ o.hash, 0 < address r.blob.sechash_off s
  absolute : ∀ s ∈ o.hash, o.base + address r.blob.sechash_off s ≤ Std.Usize.max

variable {r : Row} {c : Columns} {o : Locations}

theorem Bound.present (ok : Bound r c o) : r.available := by
  simp [available,ok.left,ok.right,fitsWord_iff,ok.fits,ok.room]

theorem table_eq (r : Row) : (!r.special && r.target.isNone) = r.table.isNone := by
  cases h : r.target <;> simp [table,special,h]
  split <;> simp_all
  split <;> simp_all

theorem raw (a b : Std.U64) : (a.val == b.val) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv]

theorem scalar (n m : Nat) : (n == m) = decide (n = m) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem skipping (r : Row) (o : Locations) (ok : recognized c.flag.val) :
    (r.record c o).quiet = quiet c.previous r.sec := by
  simp only [Stored.Record.quiet,record,quiet,raw,Columns.previous]
  rw [scalar r.sec.body.len.val c.size.val]
  simp only [recognized,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with h|h|h|h <;>
    simp [Stored.mode,Cache.translate,Cache.mode,h] <;> congr 1 <;>
    apply Bool.eq_iff_iff.mpr <;> simp [Std.U32.max_eq] <;>
    exact ⟨fun h => Nat.le_of_lt_succ (of_decide_eq_true h),
      fun h => decide_eq_true (Nat.lt_succ_of_le h)⟩

theorem checking (ok : recognized c.flag.val) :
    Stored.sized c.flag.val = comparable c.previous.check := by
  simp only [recognized,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with h|h|h|h <;>
    simp [Stored.sized,Stored.mode,comparable,Columns.previous,Cache.translate,Cache.mode,h]

theorem lengthAt {prior : Scan.Block} {pair : Std.U64 × Std.U64}
    (room : (r.input prior c.previous pair).p.available) :
    let i := r.input prior c.previous pair
    (i.p.job i.n).size = r.sec.body.len.val := by
  obtain ⟨_,fit,_⟩ := of_decide_eq_true room
  simp only [input] at fit
  simp only [Scan.Request.job,Scan.Job.size,input,Scan.part_bytes,List.length_take,List.length_drop]
  omega

def size (b : Scan.Block) := (Scan.octets b).length

theorem ready_eq (o : Locations) (prior : Scan.Block) (pair : Std.U64 × Std.U64)
    (ok : recognized c.flag.val) :
    (r.record c o).ready (size r.data) (size prior) pair.1.val pair.2.val =
      (r.table.isNone && r.sec.body.len.val != 0 && r.eligible prior c.previous pair) := by
  let i := r.input prior c.previous pair
  simp only [Stored.Record.ready,record,Option.isNone_map,table_eq,checking ok,eligible]
  by_cases h : i.p.available
  · rw [lengthAt h]
    simp only [raw,Bool.and_assoc,Columns.previous]
    rfl
  · change (r.input prior c.previous pair).p.available ≠ true at h
    simp [h]
    intro _ _ space
    exact False.elim (h space)

end LinkPatch.Builder.Row
#print axioms LinkPatch.Builder.Row.Bound.present
#print axioms LinkPatch.Builder.Row.table_eq
#print axioms LinkPatch.Builder.Row.skipping
#print axioms LinkPatch.Builder.Row.ready_eq
