import MachoLinkReadCommands

/-! Universal containers for finished images. Validate the table before
copying any payloads. The file order need not be the table order. -/
namespace MachoLink
open CoreLink

abbrev ImageSlice := Nat × Nat × ByteArray

namespace Fat
open Read

structure Row where
  index : Nat
  cpu : Nat
  sub : Nat
  start : Nat
  size : Nat
  align : Nat

def Row.entry (b : ByteArray) (r : Row) : ImageSlice :=
  (r.cpu,r.sub,b.extract r.start (r.start+r.size))

def Apart (r s : Row) : Prop :=
  r.start+r.size ≤ s.start ∨ s.start+s.size ≤ r.start

def word (wide : Bool) := if wide then 8 else 4
def stride (wide : Bool) := if wide then 32 else 20

structure Valid (b : ByteArray) (wide : Bool) (count : Nat) (r : Row) : Prop where
  cpu : bigEndian b (8+stride wide*r.index) 4 = .ok r.cpu
  sub : bigEndian b (8+stride wide*r.index+4) 4 = .ok r.sub
  offset : bigEndian b (8+stride wide*r.index+8) (word wide) = .ok r.start
  size : bigEndian b (8+stride wide*r.index+8+word wide) (word wide) = .ok r.size
  align : bigEndian b (8+stride wide*r.index+8+2*word wide) 4 = .ok r.align
  reserved : wide = true → bigEndian b (8+stride wide*r.index+28) 4 = .ok 0
  afterTable : 8+stride wide*count ≤ r.start
  nonempty : 0 < r.size
  bounds : r.start+r.size ≤ b.size
  limit : r.align ≤ 15
  aligned : r.start % 2^r.align = 0

structure Layout (b : ByteArray) (wide : Bool) (count : Nat) (rows : List Row) : Prop where
  magic : bigEndian b 0 4 = .ok (if wide then 0xcafebabf else 0xcafebabe)
  length : bigEndian b 4 4 = .ok count
  count_ok : 0 < count ∧ count < 43
  table : 8+stride wide*count ≤ b.size
  order : rows.map Row.index = List.range count
  valid : ∀ r ∈ rows, Valid b wide count r
  disjoint : rows.Pairwise Apart

private def readRow (b : ByteArray) (wide : Bool) (count i : Nat) : Result Row := do
  let p := 8+stride wide*i
  let cpu ← bigEndian b p 4
  let sub ← bigEndian b (p+4) 4
  let start ← bigEndian b (p+8) (word wide)
  let size ← bigEndian b (p+8+word wide) (word wide)
  let align ← bigEndian b (p+8+2*word wide) 4
  let name := s!"universal slice {i+1}"
  require (8+stride wide*count ≤ start) s!"{name} overlaps the header or table"
  require (0 < size) s!"{name} is empty"
  require (start+size ≤ b.size) s!"{name} exceeds file bounds"
  -- LLVM MachOUniversalBinary::MaxSectionAlignment. Bound the exponent first.
  require (align ≤ 15) s!"{name} has excessive alignment"
  require (start % 2^align == 0) s!"{name} is misaligned"
  if wide then
    require ((← bigEndian b (p+28) 4) == 0) s!"{name} has nonzero reserved field"
  return ⟨i,cpu,sub,start,size,align⟩

private theorem row_ok {b wide count i r} (h : readRow b wide count i = .ok r) :
    r.index = i ∧ Valid b wide count r := by
  unfold readRow at h
  simp only [bind_ok,require_ok,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨cpu,hc,sub,hs,start,ho,size,hn,a,ha,_,ht,_,hp,_,hb,_,hl,_,hd,rest⟩ := h
  cases wide
  · obtain rfl := Except.ok.inj rest
    exact ⟨rfl,hc,hs,ho,hn,ha,by simp,ht,hp,hb,hl,hd⟩
  · simp only [ite_true,bind_ok,require_ok,beq_iff_eq] at rest
    obtain ⟨_,hz,_,rfl,eq⟩ := rest
    obtain rfl := Except.ok.inj eq
    exact ⟨rfl,hc,hs,ho,hn,ha,fun _ => hz,ht,hp,hb,hl,hd⟩

private theorem rows_ok {b wide count rows} {is : List Nat}
    (h : is.mapM (readRow b wide count) = .ok rows) :
    rows.map Row.index = is ∧ ∀ r ∈ rows, Valid b wide count r := by
  induction is generalizing rows with
  | nil => rw [List.mapM_nil] at h; obtain rfl := Except.ok.inj h; simp
  | cons i is ih =>
    rw [List.mapM_cons] at h
    simp only [bind_ok] at h
    obtain ⟨r,hr,rs,hrs,eq⟩ := h
    obtain rfl := Except.ok.inj eq
    simpa [(row_ok hr).1,(ih hrs).1] using And.intro (row_ok hr).2 (ih hrs).2

private instance (a b : Row) : Decidable (Apart a b) := by unfold Apart; infer_instance

def read (b : ByteArray) : Result (List Row) := do
  let magic ← bigEndian b 0 4
  let wide := magic == 0xcafebabf
  require (wide || magic == 0xcafebabe) "bad universal magic"
  let count ← bigEndian b 4 4
  require (0 < count) "empty universal file"
  require (count < 43) "too many universal slices"
  require (8+stride wide*count ≤ b.size) "truncated universal table"
  let rows ← (List.range count).mapM (readRow b wide count)
  require (decide (rows.Pairwise Apart)) "overlapping universal slices"
  return rows

theorem read_sound {b rows} (h : read b = .ok rows) : ∃ wide count, Layout b wide count rows := by
  unfold read at h
  simp only [bind_ok,require_ok,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨magic,hm,_,ok,n,hn,_,hp,_,hl,_,ht,rs,hr,_,hd,eq⟩ := h
  obtain rfl := Except.ok.inj eq
  refine ⟨magic == 0xcafebabf,n,?_,hn,⟨hp,hl⟩,ht,(rows_ok hr).1,(rows_ok hr).2,hd⟩
  rcases ok with rfl | rfl <;> simpa using hm

private theorem map_rows {f : Nat → Result ImageSlice} {b : ByteArray} {rows : List Row}
    (ok : ∀ r ∈ rows, f r.index = .ok (r.entry b)) :
    (rows.map Row.index).mapM f = .ok (rows.map (Row.entry b)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.mapM_cons,ok r (by simp),ih (fun x hx => ok x (by simp [hx]))]
    rfl

/-- The checked ranges give exactly the shared reader's slices, including
the CPU tags. No second parse or comparison of payload bytes is needed. -/
theorem Layout.slices {b wide count rows} (h : Layout b wide count rows) :
    Read.slices b = .ok (rows.map (Row.entry b)).toArray := by
  unfold Read.slices
  rw [h.magic]
  simp only [bind_ok]
  refine ⟨_,rfl,_,h.length,?_⟩
  rw [Array.mapM_eq_mapM_toList,Array.toList_range,← h.order]
  refine congrArg (fun x : Result (List ImageSlice) => List.toArray <$> x) (map_rows ?_)
  intro r hr
  have v := h.valid r hr
  have hw : ((if wide then 0xcafebabf else 0xcafebabe : Nat) == 0xcafebabf) = wide := by
    cases wide <;> rfl
  simp only [hw,bind_ok,require_ok,decide_eq_true_eq]
  refine ⟨_,v.offset,(),v.afterTable,_,v.cpu,_,v.sub,_,v.size,_,?_,rfl⟩
  exact ite_eq_left v.bounds

theorem Valid.entry_size {b wide count r} (v : Valid b wide count r) :
    (r.entry b).2.2.size = r.size := by
  simp [Row.entry,ByteArray.size_extract,Nat.min_eq_left v.bounds]

/-- Each byte of a declared payload is present in the checked image, at
the stated file position, and no other row can claim that position. -/
theorem Layout.byte_exact {b wide count rows} (h : Layout b wide count rows)
    (i k : Nat) (hi : i < rows.length) (hk : k < rows[i].size) :
    let p := rows[i].start + k
    8 + stride wide * count ≤ p ∧ p < b.size ∧
    (rows[i].entry b).2.2[k]? = b[p]? ∧
    ∀ j (hj : j < rows.length), rows[j].start ≤ p → p < rows[j].start + rows[j].size → j = i := by
  have v := h.valid rows[i] (List.getElem_mem hi)
  have inside := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk rows[i].start) v.bounds
  refine ⟨Nat.le_trans v.afterTable (Nat.le_add_right _ _),inside,?_,?_⟩
  · have fits : k < (rows[i].entry b).2.2.size := v.entry_size.symm ▸ hk
    rw [getElem?_pos (rows[i].entry b).2.2 k fits,getElem?_pos b _ inside]
    exact congrArg some (ByteArray.getElem_extract fits)
  · intro j hj lo high
    have apart := List.pairwise_iff_getElem.mp h.disjoint
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · have sep := apart i j hi hj lt
      unfold Apart at sep
      omega
    · exact eq.symm
    · have sep := apart j i hj hi gt
      unfold Apart at sep
      omega

end Fat
end MachoLink
