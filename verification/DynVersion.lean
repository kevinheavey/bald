import IndexedList
import DynVersionTypes

/-! GNU symbol versions. A version index is private to one ELF image.
Only the name and (for requirements) the provider cross that boundary. -/
namespace Relr.Dynamic

open Elf Mapping

namespace VersionTable

def hash (name : NameBytes) : Nat :=
  name.foldl (fun h c =>
    let v := (h * 16 + c) % 2^32
    (v % 2^28) ^^^ ((v / 2^28) * 16)) 0

private def nameAt (b : ByteArray) (strs : Table) (start : Nat) : Except String NameBytes := do
  let mut name := []
  for i in [start:strs.size] do
    let c := bytes b (strs.offset+i)
    if c == 0 then
      need (!name.isEmpty) "empty version name"
      return name.reverse
    name := c :: name
  throw "invalid version string"

private def mappedAt (b : ByteArray) (ss : List Segment) (addr size : Nat) :
    Except String Nat := do
  let some p := mapRange ss b.size addr size | throw "unmapped version table"
  return p

private def chain (ts : Tags) (key : Nat) : Except String (Nat × Nat) := do
  match ts.lookup key, ts.lookup (key+1) with
  | none, none => return (0,0)
  | some addr, some n =>
    need (0 < n && n < 0x8000) "invalid version record count"
    return (addr,n)
  | _, _ => throw "incomplete version table tags"

structure Alias where
  index : Nat
  name : NameBytes
  provider : Option NameBytes
  weak : Bool
  addr : Nat
  ordinal : Nat
  requestHidden : Bool := false
  parents : List NameBytes := []
  deriving DecidableEq, Repr

private abbrev Span := Nat × Nat

private def disjoint : List Span → Bool
  | [] | [_] => true
  | (p,n)::y::ys => p+n ≤ y.1 && disjoint (y::ys)

private def next (delta size : Nat) (last : Bool) : Bool :=
  if last then delta == 0 else size ≤ delta

/-- Accept parent names in either direction. Each round adds all nodes
whose parents are already known. No progress means an unknown name or
an inheritance cycle. -/
private def ordered : Nat → List NameBytes → List Alias → List NameBytes
  | 0, seen, _ => seen
  | fuel+1, seen, pending =>
    let (ready,rest) := pending.partition fun a => a.parents.all seen.contains
    if ready.isEmpty then seen else ordered fuel (seen ++ ready.map Alias.name) rest

def hierarchy (as : List Alias) : List NameBytes :=
  let ds := as.filter (fun a => a.provider.isNone)
  ordered ds.length [] ds

private def definitions (b : ByteArray) (ss : List Segment) (ts : Tags) (strs : Table) :
    Except String (List Alias × List Span) := do
  let (start,n) ← chain ts 0x6ffffffc
  let mut addr := start
  let mut defs : List Alias := []
  let mut spans := []
  let mut base := false
  for i in [:n] do
    let p ← mappedAt b ss addr 20
    spans := (p,20) :: spans
    let flags := number b (p+2) 2
    let idx := number b (p+4) 2
    let cnt := number b (p+6) 2
    let first := number b (p+12) 4
    let delta := number b (p+16) 4
    need (number b p 2 == 1 && cnt > 0 && first ≥ 20 && next delta 20 (i+1 == n))
      "invalid Verdef chain"
    need (flags ≤ 3) "unsupported definition flags"
    let mut pos := addr + first
    let mut names := []
    for j in [:cnt] do
      let q ← mappedAt b ss pos 8
      spans := (q,8) :: spans
      let name ← nameAt b strs (number b q 4)
      names := name :: names
      let step := number b (q+4) 4
      need (next step 8 (j+1 == cnt)) "invalid Verdaux link"
      pos := pos + step
    let name::parents := names.reverse | throw "missing version name"
    need (number b (p+8) 4 == hash name) "Verdef hash"
    if flags % 2 == 1 then
      need (!base && idx == 1 && cnt == 1) "invalid base version"
      base := true
    else
      defs := ⟨idx,name,none,flags == 2,addr,0,false,parents⟩ :: defs
    addr := addr + delta
  return (defs.reverse,spans)

private def requirements (b : ByteArray) (ss : List Segment) (ts : Tags) (strs : Table) :
    Except String (List Alias × List Span) := do
  let (start,n) ← chain ts 0x6ffffffe
  let mut addr := start
  let mut reqs : List Alias := []
  let mut spans := []
  for i in [:n] do
    let p ← mappedAt b ss addr 16
    spans := (p,16) :: spans
    let cnt := number b (p+2) 2
    let first := number b (p+8) 4
    let delta := number b (p+12) 4
    need (number b p 2 == 1 && cnt > 0 && first ≥ 16 && next delta 16 (i+1 == n))
      "invalid Verneed chain"
    let soname ← nameAt b strs (number b (p+4) 4)
    let mut pos := addr + first
    for j in [:cnt] do
      let q ← mappedAt b ss pos 16
      spans := (q,16) :: spans
      let flags := number b (q+4) 2
      let other := number b (q+6) 2
      let name ← nameAt b strs (number b (q+8) 4)
      let step := number b (q+12) 4
      need (next step 16 (j+1 == cnt)) "invalid Vernaux link"
      need (number b q 4 == hash name && (flags == 0 || flags == 2)) "Vernaux hash or flags"
      reqs := ⟨other % 0x8000,name,some soname,flags == 2,addr,j,other ≥ 0x8000,[]⟩ :: reqs
      pos := pos + step
    addr := addr + delta
  return (reqs.reverse,spans)

/-- The second pass walks physical links from the directory for each
header and from the selected header for each auxiliary witness. -/
private def walk (b : ByteArray) (ss : List Segment) (stride : Nat) :
    Nat → Nat → List Nat
  | _, 0 => []
  | addr, n+1 =>
    match mapRange ss b.size addr stride with
    | none => []
    | some p =>
      let delta := number b (p + stride - 4) 4
      if delta == 0 then [addr] else addr :: walk b ss stride (addr+delta) n

private def anchors (b : ByteArray) (ss : List Segment) (ts : Tags) (key stride : Nat) :=
  match ts.lookup key, ts.lookup (key+1) with
  | some addr, some n => walk b ss stride addr n
  | _, _ => []

/-- A path of actual header links bounded by the count tag. -/
inductive Reached (b : ByteArray) (ss : List Segment) (stride : Nat) : Nat → Nat → Nat → Prop
  | here {addr n} : Reached b ss stride addr (n+1) addr
  | next {addr p n dest}
      (map : mapRange ss b.size addr stride = some p)
      (live : number b (p + stride - 4) 4 ≠ 0)
      (rest : Reached b ss stride (addr + number b (p + stride - 4) 4) n dest) :
      Reached b ss stride addr (n+1) dest

def Linked (b : ByteArray) (ss : List Segment) (ts : Tags) (key stride addr : Nat) : Prop :=
  ∃ first count, ts.lookup key = some first ∧ ts.lookup (key+1) = some count ∧
    Reached b ss stride first count addr

private theorem connected {b : ByteArray} {ss : List Segment} {ts : Tags}
    {key stride addr : Nat} (ok : addr ∈ anchors b ss ts key stride) :
    Linked b ss ts key stride addr := by
  unfold anchors at ok
  split at ok
  · rename_i first count a c
    refine ⟨first,count,a,c,?_⟩
    clear a c
    induction count generalizing first with
    | zero => simp [walk] at ok
    | succ n ih =>
      rw [walk] at ok
      split at ok
      · contradiction
      · rename_i p map
        dsimp only at ok
        split at ok
        · have := List.mem_singleton.mp ok
          subst addr
          exact .here
        · rename_i live
          rcases List.mem_cons.mp ok with rfl | h
          · exact .here
          · exact .next map (by simpa using live) (ih _ h)
  · contradiction

def Named (b : ByteArray) (strs : Table) (offset : Nat) (name : NameBytes) : Prop :=
  strs.offset + strs.size ≤ b.size ∧ offset + name.length < strs.size ∧
  Store.read (bytes b) (strs.offset + offset) (name.length+1) = name ++ [0]

instance (b : ByteArray) (strs : Table) (offset : Nat) (name : NameBytes) :
    Decidable (Named b strs offset name) := by unfold Named; infer_instance

/-- The file position of the auxiliary record at an exact ordinal.
Addresses are virtual until the last step, so links may cross mappings. -/
def auxAt (b : ByteArray) (ss : List Segment) (width : Nat) :
    Nat → Nat → Option Nat
  | addr, 0 => mapRange ss b.size addr width
  | addr, i+1 => do
    let off ← mapRange ss b.size addr width
    let delta := number b (off + width - 4) 4
    if delta < width then none else auxAt b ss width (addr+delta) i

inductive AuxPath (b : ByteArray) (ss : List Segment) (width : Nat) :
    Nat → Nat → Nat → Prop
  | here {addr off} (map : mapRange ss b.size addr width = some off) :
      AuxPath b ss width addr 0 off
  | next {addr off i dest} (map : mapRange ss b.size addr width = some off)
      (delta : width ≤ number b (off+width-4) 4)
      (tail : AuxPath b ss width (addr + number b (off+width-4) 4) i dest) :
      AuxPath b ss width addr (i+1) dest

theorem aux_exact {b : ByteArray} {ss : List Segment} {width addr i off : Nat} :
    auxAt b ss width addr i = some off ↔ AuxPath b ss width addr i off := by
  constructor
  · induction i generalizing addr with
    | zero => exact fun h => .here h
    | succ i ih =>
      rw [auxAt]
      cases m : mapRange ss b.size addr width with
      | none => simp
      | some p =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        · simp
        · rename_i live
          exact fun h => .next m (Nat.le_of_not_gt live) (ih h)
  · intro path
    induction path with
    | here m => exact m
    | next m live _ ih => simp [auxAt,m,Nat.not_lt_of_le live,ih]

/-- Each entry at ordinal j in the definition's name list has its own
linked Verdaux. The first entry defines the node, all others give parents. -/
def IsDefinition (b : ByteArray) (ss : List Segment) (strs : Table) (a : Alias) (p : Nat) : Prop :=
  let names := a.name :: a.parents
  number b (p+4) 2 = a.index ∧ number b (p+8) 4 = hash a.name ∧
  number b (p+2) 2 = (if a.weak then 2 else 0) ∧ number b (p+6) 2 = names.length ∧
  (names.indexed.all fun (j,name) =>
    (auxAt b ss 8 (a.addr + number b (p+12) 4) j).any fun q =>
      decide (Named b strs (number b q 4) name ∧
        (number b (q+4) 4 = 0 ↔ j+1 = names.length))) = true

/-- The provider belongs to the Verneed header. The alias, hidden
bit, flags, hash and version name all come from one linked Vernaux. -/
def IsRequirement (b : ByteArray) (ss : List Segment) (strs : Table)
    (a : Alias) (name : NameBytes) (p : Nat) : Prop :=
  Named b strs (number b (p+4) 4) name ∧
  a.ordinal < number b (p+2) 2 ∧
  ((auxAt b ss 16 (a.addr + number b (p+8) 4) a.ordinal).any fun q =>
    decide (number b (q+6) 2 = a.index + (if a.requestHidden then 0x8000 else 0) ∧
      number b q 4 = hash a.name ∧ number b (q+4) 2 = (if a.weak then 2 else 0) ∧
      Named b strs (number b (q+8) 4) a.name ∧
      (number b (q+12) 4 = 0 ↔ a.ordinal+1 = number b (p+2) 2))) = true

instance (b : ByteArray) (ss : List Segment) (strs : Table) (a : Alias) (p : Nat) :
    Decidable (IsDefinition b ss strs a p) := by unfold IsDefinition; dsimp only; infer_instance

instance (b : ByteArray) (ss : List Segment) (strs : Table) (a : Alias) (n : NameBytes) (p : Nat) :
    Decidable (IsRequirement b ss strs a n p) := by unfold IsRequirement; infer_instance

theorem vernaux {b : ByteArray} {ss : List Segment} {strs : Table} {a : Alias}
    {name : NameBytes} {p : Nat} (ok : IsRequirement b ss strs a name p) :
    ∃ q, AuxPath b ss 16 (a.addr + number b (p+8) 4) a.ordinal q ∧
      number b (q+6) 2 = a.index + (if a.requestHidden then 0x8000 else 0) ∧
      number b q 4 = hash a.name ∧ number b (q+4) 2 = (if a.weak then 2 else 0) ∧
      Named b strs (number b (q+8) 4) a.name ∧
      (number b (q+12) 4 = 0 ↔ a.ordinal+1 = number b (p+2) 2) := by
  have h := ok.2.2
  cases m : auxAt b ss 16 (a.addr + number b (p+8) 4) a.ordinal with
  | none => simp [m] at h
  | some q =>
    rw [m] at h
    exact ⟨q,aux_exact.mp m,of_decide_eq_true h⟩

private theorem verdaux_slot {b : ByteArray} {ss : List Segment} {strs : Table} {a : Alias}
    {p i : Nat} {name : NameBytes} (ok : IsDefinition b ss strs a p)
    (slot : (i,name) ∈ (a.name :: a.parents).indexed) :
    ∃ q, AuxPath b ss 8 (a.addr + number b (p+12) 4) i q ∧
      Named b strs (number b q 4) name ∧
      (number b (q+4) 4 = 0 ↔ i+1 = (a.name :: a.parents).length) := by
  have h := List.all_eq_true.mp ok.2.2.2.2 (i,name) slot
  dsimp only at h
  cases m : auxAt b ss 8 (a.addr + number b (p+12) 4) i with
  | none => simp [m] at h
  | some q =>
    rw [m] at h
    exact ⟨q,aux_exact.mp m,of_decide_eq_true h⟩

theorem verdaux {b : ByteArray} {ss : List Segment} {strs : Table} {a : Alias}
    {p i : Nat} (ok : IsDefinition b ss strs a p) (inside : i < number b (p+6) 2) :
    ∃ name q, (a.name :: a.parents)[i]? = some name ∧
      AuxPath b ss 8 (a.addr + number b (p+12) 4) i q ∧
      Named b strs (number b q 4) name ∧
      (number b (q+4) 4 = 0 ↔ i+1 = number b (p+6) 2) := by
  rw [ok.2.2.2.1] at inside ⊢
  have h := List.getElem?_eq_getElem inside
  obtain ⟨q,path⟩ := verdaux_slot ok (List.mk_mem_indexed_iff_getElem?.mpr h)
  exact ⟨_,q,h,path⟩

def Origin (b : ByteArray) (ss : List Segment) (ts : Tags) (strs : Table) (a : Alias) : Prop :=
  match a.provider with
  | none => Linked b ss ts 0x6ffffffc 20 a.addr ∧
      ∃ p, mapRange ss b.size a.addr 20 = some p ∧ IsDefinition b ss strs a p
  | some n => Linked b ss ts 0x6ffffffe 16 a.addr ∧
      ∃ p, mapRange ss b.size a.addr 16 = some p ∧ IsRequirement b ss strs a n p

private def origins (b : ByteArray) (ss : List Segment) (ts : Tags) (strs : Table)
    (aliases : List Alias) : Bool :=
  let ds := anchors b ss ts 0x6ffffffc 20
  let rs := anchors b ss ts 0x6ffffffe 16
  aliases.all fun a =>
    match a.provider with
    | none => decide (a.addr ∈ ds) &&
        (mapRange ss b.size a.addr 20).any (fun p => decide (IsDefinition b ss strs a p))
    | some n => decide (a.addr ∈ rs) &&
        (mapRange ss b.size a.addr 16).any
          (fun p => decide (IsRequirement b ss strs a n p))

private theorem origin_sound {b : ByteArray} {ss : List Segment} {ts : Tags} {strs : Table}
    {as : List Alias} (ok : origins b ss ts strs as) :
    ∀ a ∈ as, Origin b ss ts strs a := by
  intro a ha
  have h := List.all_eq_true.mp ok a ha
  unfold Origin
  cases e : a.provider with
  | none =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨connected h.1,?_⟩
    cases m : mapRange ss b.size a.addr 20 <;> simp [m] at h ⊢
    exact h.2
  | some n =>
    simp only [e,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨connected h.1,?_⟩
    cases m : mapRange ss b.size a.addr 16 <;> simp [m] at h ⊢
    exact h.2

/-- Conversely, every mapped nonbase definition and every required
version under a reachable header occurs in the decoded pool. -/
structure Covers (b : ByteArray) (ss : List Segment) (ts : Tags) (as : List Alias) : Prop where
  definitions : ∀ addr p, Linked b ss ts 0x6ffffffc 20 addr →
    mapRange ss b.size addr 20 = some p → number b (p+2) 2 % 2 = 0 →
    ∃ a ∈ as, a.addr = addr ∧ a.provider = none
  requirements : ∀ addr p, Linked b ss ts 0x6ffffffe 16 addr →
    mapRange ss b.size addr 16 = some p → ∀ i < number b (p+2) 2,
      ∃ a ∈ as, a.addr = addr ∧ a.ordinal = i ∧ a.provider ≠ none

private theorem visited {b : ByteArray} {ss : List Segment} {ts : Tags}
    {key stride addr p : Nat} (link : Linked b ss ts key stride addr)
    (mapped : mapRange ss b.size addr stride = some p) :
    addr ∈ anchors b ss ts key stride := by
  obtain ⟨first,count,start,n,path⟩ := link
  simp only [anchors,start,n]
  clear start n
  induction path with
  | here => rw [walk,mapped]; dsimp only; split <;> simp
  | next map live _ ih =>
    rw [walk,map]
    dsimp only
    rw [ite_eq_right (by simpa using live)]
    exact List.mem_cons_of_mem _ (ih mapped)

private def complete (b : ByteArray) (ss : List Segment) (ts : Tags) (as : List Alias) : Bool :=
  (anchors b ss ts 0x6ffffffc 20).all (fun addr =>
    (mapRange ss b.size addr 20).any fun p =>
      number b (p+2) 2 % 2 != 0 ||
        as.any (fun a => a.addr == addr && a.provider.isNone)) &&
  (anchors b ss ts 0x6ffffffe 16).all (fun addr =>
    (mapRange ss b.size addr 16).any fun p =>
      (List.range (number b (p+2) 2)).all fun i =>
        as.any (fun a => a.addr == addr && a.ordinal == i && a.provider.isSome))

private theorem complete_sound {b : ByteArray} {ss : List Segment} {ts : Tags}
    {as : List Alias} (ok : complete b ss ts as) : Covers b ss ts as := by
  obtain ⟨defs,reqs⟩ := Bool.and_eq_true _ _ |>.mp ok
  constructor
  · intro addr p path mapped nonbase
    have h := List.all_eq_true.mp defs addr (visited path mapped)
    simpa [mapped,nonbase,List.any_eq_true] using h
  · intro addr p path mapped i hi
    have h := List.all_eq_true.mp reqs addr (visited path mapped)
    simp only [mapped,Option.any] at h
    have got := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simpa [List.any_eq_true,and_assoc,← Option.ne_none_iff_isSome] using got

structure Pool where
  aliases : List Alias
  offset : Option Nat

def pool (b : ByteArray) (ss : List Segment) (ts : Tags) (strs : Table) (count : Nat) :
    Except String Pool := do
  let keys := [0x6ffffff0,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff]
  need (keys.all (fun k => (ts.map Prod.fst).count k ≤ 1)) "duplicate version tag"
  need (count > 0 && count ≤ b.size / 24 && strs.offset + strs.size ≤ b.size)
    "invalid symbol or string bounds"
  let (ds,dspan) ← definitions b ss ts strs
  let (rs,rspan) ← requirements b ss ts strs
  match ts.lookup 0x6ffffff0 with
  | none =>
    need (ds.isEmpty && rs.isEmpty && (ts.lookup 0x6ffffffc).isNone) "missing DT_VERSYM"
    return ⟨[],none⟩
  | some addr =>
    let off ← mappedAt b ss addr (count*2)
    need (number b off 2 == 0) "nonlocal null symbol"
    let spans := (off,count*2) :: (dspan ++ rspan)
    need (disjoint (spans.mergeSort (fun x y => decide (x.1 ≤ y.1)))) "overlapping version records"
    return ⟨ds ++ rs,some off⟩

def raw (b : ByteArray) (t : Pool) (i : Nat) : Nat :=
  match t.offset with
  | some o => number b (o + 2*i) 2
  | none => if i == 0 then 0 else 1

def binding (as : List Alias) (word : Nat) : Option Version :=
  (as.find? (fun a => a.index == word % 0x8000)).map fun a =>
    ⟨a.name,if a.provider.isSome then a.requestHidden else word ≥ 0x8000,a.provider⟩

def allowed (as : List Alias) (word : Nat) : Bool :=
  word ≤ 1 || word == 0x8001 || (binding as word).isSome

private def ancestry (as : List Alias) : Bool :=
  let order := hierarchy as
  as.all (fun a => a.provider.isSome || (order.contains a.name &&
    a.parents.all fun parent =>
      as.any fun d => d.provider.isNone && d.name == parent &&
        order.idxOf d.name < order.idxOf a.name))

/-- A rank strictly decreases along each inheritance edge, ruling out
cycles without requiring physical order to be topological. -/
def Inheritance (as : List Alias) : Prop :=
  ∃ rank : NameBytes → Nat, ∀ a ∈ as, a.provider = none →
    ∀ parent ∈ a.parents, ∃ d ∈ as, d.provider = none ∧ d.name = parent ∧
      rank d.name < rank a.name

private theorem inheritance {as : List Alias} (ok : ancestry as) : Inheritance as := by
  refine ⟨fun n => (hierarchy as).idxOf n,?_⟩
  intro a ha defn parent hp
  have h := List.all_eq_true.mp ok a ha
  simp only [defn,Option.isSome_none,Bool.false_or,Bool.and_eq_true] at h
  have d := List.all_eq_true.mp h.2 parent hp
  simpa [List.any_eq_true,and_assoc] using d

def valid (as : List Alias) : Bool :=
  decide (as.map Alias.index).Nodup &&
  decide (as.map (fun a => (a.provider,a.name))).Nodup &&
  (as.all (fun a => 2 ≤ a.index && a.index < 0x8000)) &&
  ancestry as

def needs (as : List Alias) (weak : Bool) :=
  as.filterMap fun a =>
    if a.weak == weak then a.provider.map (fun p => (p,a.name)) else none

def render (b : ByteArray) (t : Pool) (count : Nat) : Versions :=
  let is := List.range count
  ⟨is.map (fun i => binding t.aliases (raw b t i)),
    t.aliases.filterMap (fun a => if a.provider.isNone then some a.name else none),
    needs t.aliases false, is.filter (fun i => raw b t i == 0), needs t.aliases true,
    is.filter (fun i => raw b t i % 0x8000 == 2),is.filter (fun i => raw b t i == 0x8001)⟩

end VersionTable

open VersionTable

def versions (b : ByteArray) (ss : List Segment) (ts : Tags) (strs : Table) (count : Nat) :
    Except String Versions := do
  let t ← pool b ss ts strs count
  need (valid t.aliases) "duplicate or reserved version alias"
  need ((List.range count).all (fun i => allowed t.aliases (raw b t i))) "invalid symbol version"
  need (origins b ss ts strs t.aliases && complete b ss ts t.aliases) "version source mismatch"
  return render b t count

namespace VersionTable

/-- Index 1 names the base object in Verdef but never a named symbol
version. An index ≥ 2 identifies exactly one definition or requirement.
Definitions read the high bit from VERSYM. Requirements read it from Vernaux. -/
def Slot (as : List Alias) (word : Nat) : Option Version → Prop
  | none => word = 0 ∨ word = 1 ∨ word = 0x8001
  | some v => ∃ a ∈ as, a.index = word % 0x8000 ∧
      (∀ c ∈ as, c.index = a.index → c = a) ∧ v.name = a.name ∧
      v.provider = a.provider ∧ v.hidden =
        (if a.provider.isSome then a.requestHidden else decide (0x8000 ≤ word))

structure Sound (b : ByteArray) (t : Pool) (count : Nat) (v : Versions) : Prop where
  inheritance : Inheritance t.aliases
  length : v.entries.length = count
  indices : (t.aliases.map Alias.index).Nodup
  names : (t.aliases.map (fun a => (a.provider,a.name))).Nodup
  localIndex : ∀ i, i ∈ v.locals ↔ i < count ∧ raw b t i = 0
  hiddenGlobal : ∀ i, i ∈ v.hiddenGlobals ↔ i < count ∧ raw b t i = 0x8001
  legacyIndex : ∀ i, i ∈ v.legacy ↔ i < count ∧ raw b t i % 0x8000 = 2
  slot : ∀ i, i < count → ∃ entry, v.entries[i]? = some entry ∧ Slot t.aliases (raw b t i) entry
  defined : ∀ n, n ∈ v.definitions ↔ ∃ a ∈ t.aliases, a.provider = none ∧ a.name = n
  required : ∀ weak p n, (p,n) ∈ (if weak then v.weakRequirements else v.requirements) ↔
    ∃ a ∈ t.aliases, a.weak = weak ∧ a.provider = some p ∧ a.name = n

private theorem unique {as : List Alias} {a c : Alias}
    (distinct : (as.map Alias.index).Nodup) (ha : a ∈ as) (hc : c ∈ as)
    (same : c.index = a.index) : c = a := by
  induction as with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp ha with rfl | mema <;> rcases List.mem_cons.mp hc with rfl | memc
    · rfl
    · exact (miss (List.mem_map.mpr ⟨c,memc,same⟩)).elim
    · exact (miss (List.mem_map.mpr ⟨a,mema,same.symm⟩)).elim
    · exact ih tail mema memc

private theorem slot_ok {as : List Alias} {word : Nat} (ok : valid as)
    (live : allowed as word) : Slot as word (binding as word) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  unfold allowed binding at live
  unfold binding
  cases h : as.find? (fun a => a.index == word % 0x8000) with
  | none =>
    simp [h] at live
    change word = 0 ∨ word = 1 ∨ word = 0x8001
    omega
  | some a =>
    have ha := List.mem_of_find?_eq_some h
    have index := List.find?_some h
    simp only [beq_iff_eq] at index
    exact ⟨a,ha,index,fun c hc eq => unique ok.1.1.1 ha hc eq,rfl,rfl,rfl⟩

private theorem render_sound {b : ByteArray} {t : Pool} {count : Nat}
    (ok : valid t.aliases)
    (all : (List.range count).all (fun i => allowed t.aliases (raw b t i))) :
    Sound b t count (render b t count) := by
  have layout := ok
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at layout
  refine ⟨inheritance layout.2,by simp [render],layout.1.1.1,layout.1.1.2,?_,?_,?_,?_,?_,?_⟩
  · simp [render]
  · simp [render]
  · simp [render]
  · intro i hi
    refine ⟨_,?_,slot_ok ok (List.all_eq_true.mp all i (List.mem_range.mpr hi))⟩
    simp only [render,List.getElem?_map,List.getElem?_range hi,Option.map]
  · intro n
    simp [render,List.mem_filterMap]
  · intro weak p n
    have req (a : Alias) (w : Bool) :
        (if a.weak == w then a.provider.map (fun p => (p,a.name)) else none) = some (p,n) ↔
        a.weak = w ∧ a.provider = some p ∧ a.name = n := by
      cases h : a.provider <;> by_cases hw : a.weak = w <;> simp [hw]
    cases weak <;> simp only [render,needs,List.mem_filterMap,req, Bool.false_eq_true, ite_false, ite_true]

end VersionTable

/-- Every successful read produces exactly one slot per dynamic symbol
and accounts for all named aliases, even those with no symbol uses. -/
theorem versions_origin {b : ByteArray} {ss : List Segment} {ts : Tags}
    {strs : Table} {count : Nat} {v : Versions}
    (ok : versions b ss ts strs count = .ok v) :
    ∃ t, pool b ss ts strs count = .ok t ∧ Sound b t count v ∧
      (∀ a ∈ t.aliases, Origin b ss ts strs a) ∧ Covers b ss ts t.aliases := by
  unfold versions at ok
  cases h : pool b ss ts strs count with
  | error e => rw [h] at ok; cases ok
  | ok t =>
    rw [h] at ok
    cases a : valid t.aliases <;>
      cases c : (List.range count).all (fun i => allowed t.aliases (raw b t i)) <;>
      cases d : (origins b ss ts strs t.aliases && complete b ss ts t.aliases) <;>
      simp only [need,a,c,d,Bool.false_eq_true,ite_false,ite_true,bind,Except.bind,pure,
        Except.pure] at ok <;> cases ok
    obtain ⟨src,all⟩ := Bool.and_eq_true _ _ |>.mp d
    exact ⟨t,rfl,render_sound a c,origin_sound src,complete_sound all⟩

theorem versions_sound {b : ByteArray} {ss : List Segment} {ts : Tags}
    {strs : Table} {count : Nat} {v : Versions}
    (ok : versions b ss ts strs count = .ok v) :
    ∃ t, pool b ss ts strs count = .ok t ∧ Sound b t count v := by
  obtain ⟨t,read,cert,_⟩ := versions_origin ok
  exact ⟨t,read,cert⟩

private theorem bound {α β : Type} {p : Except String α}
    {k : α → Except String β} {y : β}
    (h : (p >>= k) = .ok y) : ∃ a, p = .ok a ∧ k a = .ok y := by
  cases p with
  | error => cases h
  | ok a => exact ⟨a,rfl,h⟩

def VersionTable.Mapped (b : ByteArray) (ss : List Segment) (ts : Tags) (count : Nat)
    (t : Pool) : Prop :=
  match ts.lookup 0x6ffffff0 with
  | none => t.aliases = [] ∧ ∀ i, raw b t i = if i == 0 then 0 else 1
  | some addr => raw b t 0 = 0 ∧
      ∀ i < count, word b 2 ss (addr+2*i) = some (raw b t i)

def VersionTable.Physical (b : ByteArray) (ss : List Segment) (ts : Tags) (strs : Table)
    (count : Nat) (v : Versions) : Prop :=
  ∃ t, Sound b t count v ∧ Mapped b ss ts count t ∧
    (∀ a ∈ t.aliases, Origin b ss ts strs a) ∧ Covers b ss ts t.aliases

private theorem raw_mapped {b : ByteArray} {ss : List Segment} {ts : Tags}
    {strs : Table} {count : Nat} {t : Pool}
    (layout : layoutOk ss b.size) (read : pool b ss ts strs count = .ok t) :
    Mapped b ss ts count t := by
  unfold Mapped
  unfold pool at read
  obtain ⟨⟨⟩,_,read⟩ := bound read
  obtain ⟨⟨⟩,_,read⟩ := bound read
  obtain ⟨⟨ds,dspan⟩,_,read⟩ := bound read
  obtain ⟨⟨rs,rspan⟩,_,read⟩ := bound read
  cases start : ts.lookup 0x6ffffff0 with
  | none =>
    rw [start] at read
    obtain ⟨⟨⟩,_,read⟩ := bound read
    cases read
    exact ⟨rfl,fun _ => rfl⟩
  | some addr =>
    rw [start] at read
    obtain ⟨off,found,read⟩ := bound read
    obtain ⟨⟨⟩,zero,read⟩ := bound read
    obtain ⟨⟨⟩,_,read⟩ := bound read
    cases read
    unfold mappedAt at found
    cases h : mapRange ss b.size addr (count*2) with
    | none => simp [h] at found
    | some j =>
      simp [h] at found
      cases found
      constructor
      · unfold need at zero
        split at zero
        · simpa [raw] using eq_of_beq (by assumption : (number b off 2 == 0) = true)
        · cases zero
      · intro i hi
        have sub := mapRange_subrange layout h (2*i) 2 (by omega) (by omega)
        simp [word,sub,raw]

/-- One physical version table underlies all three properties. -/
theorem versions_physical {b : ByteArray} {ss : List Segment} {ts : Tags}
    {strs : Table} {count : Nat} {v : Versions}
    (layout : layoutOk ss b.size) (ok : versions b ss ts strs count = .ok v) :
    Physical b ss ts strs count v := by
  obtain ⟨t,read,cert,src⟩ := versions_origin ok
  exact ⟨t,cert,raw_mapped layout read,src⟩

/-- Read every symbol's version from the physical address selected by
the dynamic tag. Without that tag, there are no named aliases. -/
theorem versions_mapped {b : ByteArray} {ss : List Segment} {ts : Tags}
    {strs : Table} {count : Nat} {v : Versions}
    (layout : layoutOk ss b.size) (ok : versions b ss ts strs count = .ok v) :
    ∃ t, Sound b t count v ∧
      match ts.lookup 0x6ffffff0 with
      | none => t.aliases = [] ∧ ∀ i, raw b t i = if i == 0 then 0 else 1
      | some addr => raw b t 0 = 0 ∧
          ∀ i < count, word b 2 ss (addr+2*i) = some (raw b t i) := by
  obtain ⟨t,cert,m,_⟩ := versions_physical layout ok
  exact ⟨t,cert,m⟩

end Relr.Dynamic

namespace Relr.Dynamic.VersionTable.Test

-- A single image defines A and B (inheriting A), and also requires
-- version R from Q. Single-character ELF hashes equal the character.
private def image : ByteArray :=
  let h := octets 2
  let u := octets 4
  let defn := fun flags idx cnt hash next name =>
    h 1 ++ h flags ++ h idx ++ h cnt ++ u hash ++ u 20 ++ u next ++
    u name ++ u (if cnt == 2 then 8 else 0)
  let vs := h 0 ++ h 0x8002 ++ h 3 ++ h 4 ++ h 1
  let vd := defn 1 1 1 80 28 1 ++ defn 0 2 1 65 28 3 ++
    defn 0 3 2 66 0 5 ++ u 3 ++ u 0
  let vn := h 1 ++ h 1 ++ u 7 ++ u 16 ++ u 0 ++ u 82 ++ h 2 ++ h 4 ++ u 9 ++ u 0
  let strings := [0,80,0,65,0,66,0,81,0,82,0]
  ((vs ++ vd ++ vn ++ strings).map Nat.toUInt8).toByteArray

private def tags : Elf.Tags :=
  [(0x6ffffff0,0),(0x6ffffffc,10),(0x6ffffffd,3),(0x6ffffffe,102),(0x6fffffff,1)]

private def parse (b : ByteArray) (ts : Elf.Tags) :=
  (versions b [⟨1,0,0,b.size,b.size⟩] ts ⟨134,134,11⟩ 5).toOption

#guard parse image tags == some (Versions.mk
  [none, some ⟨[65],true,none⟩, some ⟨[66],false,none⟩, some ⟨[82],false,some [81]⟩, none]
  [[65],[66]] [] [0] [([81],[82])] [1] [])
#guard (parse (image.set! 122 0) tags).map (·.requirements) == some [([81],[82])]
#guard (parse image tags.tail).isNone && (parse image tags.reverse.tail.reverse).isNone
#guard (parse image (tags ++ tags)).isNone

#guard (parse (image.set! 3 128 |>.set! 2 1) tags).map (·.hiddenGlobals) == some [1]
#guard parse (image.set! 7 128) tags == parse image tags
#guard (parse (image.set! 125 128) tags).bind (fun v => v.entries[3]?.join) ==
  some (Version.mk [82] true (some [81]))

-- VERSYM, Verdef, Verdaux, Verneed, Vernaux, and the final name terminator.
private def faults : List (Nat × UInt8) := [
  (0,1),(2,0),(4,5),(7,1),
  (10,2),(12,0),(26,0),(42,1),(46,1),(50,16),(54,0),(70,2),
  (90,0),(94,9),(98,8),
  (102,2),(104,0),(106,11),(110,8),(114,16),
  (118,1),(122,1),(124,3),(126,11),(130,16),(144,1)]
#guard faults.all (fun f => (parse (image.set! f.1 f.2) tags).isNone)

-- An omitted unused requirement still changes loader admission.
private def omissions : Bool :=
  let image := image.set! 6 1
  let ss : List Mapping.Segment := [⟨1,0,0,image.size,image.size⟩]
  match pool image ss tags ⟨134,134,11⟩ 5 with
  | .error _ => false
  | .ok t => complete image ss tags t.aliases &&
      !(complete image ss tags t.aliases.tail) &&
      !(complete image ss tags t.aliases.dropLast)

#guard omissions

-- All auxiliary lists occupy a separate mapping. Their virtual addresses
-- differ from file offsets by 1000. B names a parent A declared later.
-- Both header lists and both auxiliary lists have gaps.
private def sparse : ByteArray :=
  let h := octets 2
  let u := octets 4
  let pad := fun n => List.replicate n 0
  let defn := fun flags idx cnt hash first delta =>
    h 1 ++ h flags ++ h idx ++ h cnt ++ u hash ++ u first ++ u delta ++ pad 8
  let req := fun count file first delta =>
    h 1 ++ h count ++ u file ++ u first ++ u delta ++ pad 8
  let vs := h 0 ++ h 0x8002 ++ h 3 ++ h 0x8004 ++ h 5 ++ h 6
  let vd := defn 3 1 1 80 (1160-12) 28 ++ defn 0 3 2 66 (1176-40) 28 ++
    defn 2 2 1 65 (1208-68) 0
  let vn := req 2 7 (1224-96) 24 ++ req 1 1 (1272-120) 0 ++ pad 16
  let da := u 1 ++ u 0 ++ pad 8 ++ u 5 ++ u 16 ++ pad 8 ++
    u 3 ++ u 0 ++ pad 8 ++ u 3 ++ u 0 ++ pad 8
  let na := u 82 ++ h 0 ++ h 4 ++ u 9 ++ u 24 ++ pad 8 ++
    u 83 ++ h 2 ++ h 0x8005 ++ u 11 ++ u 0 ++ pad 8 ++ u 82 ++ h 0 ++ h 6 ++ u 9 ++ u 0
  let strings := [0,80,0,65,0,66,0,81,0,82,0,83,0]
  ((vs ++ vd ++ vn ++ da ++ na ++ strings).map Nat.toUInt8).toByteArray

private def parseSparse (b : ByteArray) :=
  let tags := [(0x6ffffff0,0),(0x6ffffffc,12),(0x6ffffffd,3),(0x6ffffffe,96),(0x6fffffff,2)]
  let ss := [Mapping.Segment.mk 1 0 0 160 160, ⟨1,160,1160,141,141⟩]
  (versions b ss tags ⟨1288,288,13⟩ 6).toOption

#guard parseSparse sparse == some (Versions.mk
  [none,some ⟨[65],true,none⟩,some ⟨[66],false,none⟩,some ⟨[82],false,some [81]⟩,
    some ⟨[83],true,some [81]⟩,some ⟨[82],false,some [80]⟩]
  [[66],[65]] [([81],[82]),([80],[82])] [0] [([81],[83])] [1] [])

-- Cyclic inheritance, short/absent links, dangling parents, mislocated
-- Vernaux rows and a nonterminal final link all invalidate the image.
#guard [(192,5),(180,4),(192,7),(236,0),(236,16),(284,16)].all
  (fun f => (parseSparse (sparse.set! f.1 f.2)).isNone)

end Relr.Dynamic.VersionTable.Test
