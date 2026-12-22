import MachoLinkRuntimeHeader

/-! The table in `__unwind_info` and the two bisections that libunwind
does in it (`UnwindCursor::getInfoFromCompactEncodingSection`). Offsets
in the table count from the start of the image. -/
namespace MachoLink.Runtime
open CoreLink Relr.Elf

/-- A section's bytes in the file, and their address. -/
structure Table where
  offset : Nat
  address : Nat
  size : Nat
  deriving Repr, Inhabited, DecidableEq

def Table.read (b : ByteArray) (s : OutputSection) : Result Table := do
  require (!isZero s && s.offset+s.size ≤ b.size) s!"{s.segment},{s.name}: no contents in the file"
  return ⟨s.offset,s.address,s.size⟩

/-- What the unwinder learns about a function. -/
structure Found where
  start : Nat
  encoding : Nat
  /-- The address of the pointer to the personality function. -/
  personality : Option Nat
  lsda : Option Nat
  /-- The unwind program of a function that has a frame in `__eh_frame`. -/
  program : Option ByteArray
  deriving DecidableEq, Inhabited

namespace Compact

structure Index where
  bytes : ByteArray
  table : Table
  /-- The address that offsets count from. -/
  base : Nat
  common : Nat
  commonCount : Nat
  personalities : Nat
  personalityCount : Nat
  /-- One row per page, then one that ends the last page. -/
  top : Nat
  topCount : Nat
  deriving Inhabited

def Index.word (x : Index) (p : Nat) : Nat := number x.bytes (x.table.offset+p) 4
def Index.half (x : Index) (p : Nat) : Nat := number x.bytes (x.table.offset+p) 2

/-- First code offset of page `p`. -/
def Index.first (x : Index) (p : Nat) : Nat := x.word (x.top+12*p)
def Index.page (x : Index) (p : Nat) : Nat := x.word (x.top+12*p+4)
/-- Where the exception tables of page `p` start. They end where the next page's do. -/
def Index.lsdas (x : Index) (p : Nat) : Nat := x.word (x.top+12*p+8)

def Index.compressed (x : Index) (p : Nat) : Bool := x.word (x.page p) == 3
def Index.entries (x : Index) (p : Nat) : Nat := x.page p+x.half (x.page p+4)
def Index.count (x : Index) (p : Nat) : Nat := x.half (x.page p+6)

/-- Code offset of row `e` in page `p`. libunwind compares offsets from
the start of a compressed page. Adding the start to both sides changes nothing. -/
def Index.key (x : Index) (p e : Nat) : Nat :=
  if x.compressed p then x.first p+x.word (x.entries p+4*e)%2^24 else x.word (x.entries p+8*e)

/-- The page's tables lie inside the section. -/
def Index.inside (x : Index) (p : Nat) : Bool :=
  let at_ := x.page p
  at_+8 ≤ x.table.size && 0 < x.count p &&
  if x.word at_ == 3 then
    at_+12 ≤ x.table.size && x.entries p+4*x.count p ≤ x.table.size &&
      at_+x.half (at_+8)+4*x.half (at_+10) ≤ x.table.size
  else x.word at_ == 2 && x.entries p+8*x.count p ≤ x.table.size

def Index.encoding (x : Index) (p e : Nat) : Option Nat :=
  if x.compressed p then
    let i := x.word (x.entries p+4*e)/2^24
    if i < x.commonCount then some (x.word (x.common+4*i))
    else if i-x.commonCount < x.half (x.page p+10) then
      some (x.word (x.page p+x.half (x.page p+8)+4*(i-x.commonCount)))
    else none
  else some (x.word (x.entries p+8*e+4))

/-- UNWIND_HAS_LSDA and UNWIND_PERSONALITY_MASK. -/
def hasLsda (encoding : Nat) : Bool := encoding/2^30%2 == 1
def personalityIndex (encoding : Nat) : Nat := encoding/2^28%4

def Index.lsda (x : Index) (p start : Nat) : Option Nat := do
  let lo := x.lsdas p
  let hi := x.lsdas (p+1)
  guard (lo ≤ hi ∧ hi ≤ x.table.size ∧ (hi-lo)%8 = 0)
  let n := (hi-lo)/8
  let i ← exact_ (fun i => x.word (lo+8*i)) start n 0 n
  return x.base+x.word (lo+8*i+4)

def Index.personality (x : Index) (encoding : Nat) : Option (Option Nat) :=
  match personalityIndex encoding with
  | 0 => some none
  | i+1 => if i < x.personalityCount then some (some (x.base+x.word (x.personalities+4*i))) else none

/-- What row `e` of page `p` says. -/
def Index.entry (x : Index) (p e : Nat) : Option Found :=
  let start := x.key p e
  (x.encoding p e).bind fun encoding =>
  (if hasLsda encoding then (x.lsda p start).map some else some none).bind fun lsda =>
  (x.personality encoding).map fun personality => ⟨x.base+start,encoding,personality,lsda,none⟩

/-- The row that libunwind takes for a code address. -/
def Index.lookup (x : Index) (pc : Nat) : Option Found :=
  let q := pc-x.base
  let p := bisect x.first q (x.topCount-1) x.topCount 0 x.topCount
  if p+1 < x.topCount ∧ x.inside p = true then
    let e := bisect (x.key p) q (x.count p-1) (x.count p) 0 (x.count p)
    if x.key p e ≤ q then x.entry p e else none
  else none

/-- Code offset at which row `e` of page `p` ends. -/
def Index.stop (x : Index) (p e : Nat) : Nat :=
  if e+1 < x.count p then x.key p (e+1) else x.first (p+1)

def read (b : ByteArray) (t : Table) (base : Nat) : Result Index := do
  require (28 ≤ t.size) "truncated __unwind_info"
  let word := fun p => number b (t.offset+p) 4
  require (word 0 == 1) "unsupported __unwind_info version"
  let x : Index := ⟨b,t,base,word 4,word 8,word 12,word 16,word 20,word 24⟩
  require (x.common+4*x.commonCount ≤ t.size && x.personalities+4*x.personalityCount ≤ t.size &&
    x.top+12*x.topCount ≤ t.size) "arrays outside __unwind_info"
  require (x.commonCount ≤ 127) "too many common encodings"
  return x

/-- Both levels are in order, and each page starts where its row in the first level says. -/
structure Index.Ordered (x : Index) : Prop where
  pages : ∀ p, p < x.topCount-1 → x.inside p = true ∧ x.key p 0 = x.first p ∧
    (∀ e, e < x.count p-1 → x.key p e ≤ x.key p (e+1)) ∧ x.key p (x.count p-1) ≤ x.first (p+1)

theorem Index.inside_count {x : Index} {p : Nat} (h : x.inside p = true) : 0 < x.count p := by
  simp only [Index.inside,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

theorem Index.Ordered.lookup {x : Index} (o : x.Ordered) {p e pc : Nat} (hp : p < x.topCount-1)
    (he : e < x.count p) (low : x.base+x.key p e ≤ pc) (high : pc < x.base+x.stop p e) :
    x.lookup pc = x.entry p e := by
  obtain ⟨inside,start,rows,last⟩ := o.pages p hp
  have tops : ∀ i, i < x.topCount-1 → x.first i ≤ x.first (i+1) := fun i lt => by
    obtain ⟨inside,start,rows,last⟩ := o.pages i lt
    rw [← start]
    exact Nat.le_trans (ascending rows (Nat.zero_le _) (Nat.le_refl _)) last
  have below : x.first p ≤ x.key p e := by
    rw [← start]
    exact ascending rows (Nat.zero_le _) (by omega)
  have above : x.stop p e ≤ x.first (p+1) := by
    unfold Index.stop
    split
    · exact Nat.le_trans (ascending rows (show e+1 ≤ x.count p-1 by omega) (Nat.le_refl _)) last
    · exact Nat.le_refl _
  have one : bisect x.first (pc-x.base) (x.topCount-1) x.topCount 0 x.topCount = p :=
    bisect_eq tops (by omega) (.inr (by omega)) (by omega) _ _ _ (by omega) (by omega) (by omega) (by omega)
  have two : bisect (x.key p) (pc-x.base) (x.count p-1) (x.count p) 0 (x.count p) = e := by
    refine bisect_eq rows (by omega) ?_ (by omega) _ _ _ (by omega) (by omega) (by omega) (by omega)
    by_cases h : e+1 < x.count p
    · right
      simp only [Index.stop,ite_eq_left h] at high
      omega
    · left; omega
  simp only [Index.lookup,one,two]
  rw [ite_eq_left ⟨by omega,inside⟩,ite_eq_left (by omega)]

/-- A row and the address at which it ends. -/
structure Row where
  found : Found
  stop : Nat
  deriving DecidableEq, Inhabited

def Index.rows (x : Index) (p : Nat) : List (Option Row) :=
  (List.range (x.count p)).map fun e => (x.entry p e).map fun f => ⟨f,x.base+x.stop p e⟩

def Index.all (x : Index) : List (Option Row) := (List.range (x.topCount-1)).flatMap x.rows

private theorem Index.entry_start {x : Index} {p e : Nat} {f : Found} (h : x.entry p e = some f) :
    f.start = x.base+x.key p e := by
  simp only [Index.entry,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,eq⟩ := h
  rw [← eq]

/-- Any address in a row finds that row. -/
theorem Index.Ordered.row {x : Index} (o : x.Ordered) {r : Row} (mem : some r ∈ x.all) {pc : Nat}
    (low : r.found.start ≤ pc) (high : pc < r.stop) : x.lookup pc = some r.found := by
  simp only [Index.all,Index.rows,List.mem_flatMap,List.mem_map,List.mem_range,Option.map_eq_some_iff] at mem
  obtain ⟨p,hp,e,he,f,eq,rfl⟩ := mem
  rw [Index.entry_start eq] at low
  rw [o.lookup hp he low high,eq]

def Index.check (x : Index) : Result (PLift x.Ordered) := do
  let ⟨pages⟩ ← needBelow (x.topCount-1) (fun p => x.inside p = true ∧ x.key p 0 = x.first p ∧
    ((List.range (x.count p-1)).all fun e => decide (x.key p e ≤ x.key p (e+1))) = true ∧
    x.key p (x.count p-1) ≤ x.first (p+1)) fun p => s!"__unwind_info page {p} is invalid or out of order"
  return ⟨⟨fun p lt => by
    obtain ⟨a,b,c,d⟩ := pages p lt
    exact ⟨a,b,fun e lt => of_decide_eq_true (List.all_eq_true.mp c e (List.mem_range.mpr lt)),d⟩⟩⟩

end Compact
end MachoLink.Runtime
