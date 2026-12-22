import DynScriptFill
import LinkArrayOrder
import LinkHistory

/-! Contributions retain their identities inside an output section.
All rounding works on virtual addresses, including above the image base. -/
namespace LinkReference
open LinkObjects

def page := 4096
def origin := 0x400000
def up (n : Nat) := (n + 4095) / 4096 * 4096

theorem up_spec (n : Nat) : n ≤ up n ∧ up n < n + page ∧ up n % page = 0 := by
  unfold up page
  omega

def isExceptionTable (name : List Nat) :=
  name == ".gcc_except_table".toList.map Char.toNat ||
    (".gcc_except_table.".toList.map Char.toNat).isPrefixOf name

def partPermissions (p : Part) : Nat :=
  4 + (if p.flags &&& 4 == 4 then 1 else 0) +
    (if p.flags &&& 1 == 1 then 2 else 0)

def fileSize (p : Part) := if p.zeroFill then 0 else p.size

namespace Packing

def roundTo (a n : Nat) := a * ((n + a - 1) / a)

theorem rounded {a : Nat} (positive : 0 < a) (n : Nat) :
    n ≤ roundTo a n ∧ roundTo a n % a = 0 ∧ roundTo a n < n + a := by
  have qr := Nat.div_add_mod (n+a-1) a
  have rem := Nat.mod_lt (n+a-1) positive
  unfold roundTo
  exact ⟨by omega,Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩,by omega⟩

structure Piece where
  part : Part
  addr : Nat

def Piece.stop (x : Piece) := x.addr + x.part.size

def start (p : Part) (n : Nat) := roundTo (max 1 p.alignment) n

theorem slot_start (p : Part) (n : Nat) :
    n ≤ start p n ∧ start p n % max 1 p.alignment = 0 ∧
    start p n < n + max 1 p.alignment := rounded (by omega) _

/-- Each script advance precedes the corresponding input's alignment.
A final advance extends the section past its last contribution.
Ordinary placement has no advances. -/
def place : Nat → List Part → List Nat → List Piece
  | _, [], _ => []
  | n, p::ps, ds =>
    let a := start p (n + ds.headD 0)
    ⟨p,a⟩ :: place (a+p.size) ps ds.tail

def finish : Nat → List Part → List Nat → Nat
  | n, [], ds => n + ds.headD 0
  | n, p::ps, ds => finish (start p (n + ds.headD 0)+p.size) ps ds.tail

theorem preserved (n : Nat) (ps : List Part) (ds : List Nat) :
    (place n ps ds).map Piece.part = ps := by
  induction ps generalizing n ds with
  | nil => rfl
  | cons p ps ih => simp [place,ih]

theorem advances (n : Nat) (ps : List Part) (ds : List Nat) : n ≤ finish n ps ds := by
  induction ps generalizing n ds with
  | nil => exact Nat.le_add_right ..
  | cons p ps ih =>
    exact Nat.le_trans (Nat.le_add_right ..)
      (Nat.le_trans (slot_start p _).1 (Nat.le_trans (Nat.le_add_right ..) (ih _ _)))

theorem aligned {n : Nat} {ps : List Part} {ds : List Nat} {x : Piece} (m : x ∈ place n ps ds) :
    n ≤ x.addr ∧ x.stop ≤ finish n ps ds ∧ x.addr % max 1 x.part.alignment = 0 := by
  induction ps generalizing n ds with
  | nil => contradiction
  | cons p ps ih =>
    rw [place,List.mem_cons] at m
    have le := Nat.le_trans (Nat.le_add_right n (ds.headD 0)) (slot_start p _).1
    rcases m with rfl | tail
    · exact ⟨le,advances ..,(slot_start ..).2.1⟩
    obtain ⟨lo,hi,a⟩ := ih tail
    exact ⟨Nat.le_trans le (Nat.le_trans (Nat.le_add_right ..) lo),hi,a⟩

theorem disjoint (n : Nat) (ps : List Part) (ds : List Nat) :
    (place n ps ds).Pairwise (fun x y => x.stop ≤ y.addr) := by
  induction ps generalizing n ds with
  | nil => exact .nil
  | cons p ps ih =>
    rw [place,List.pairwise_cons]
    exact ⟨fun _ m => (aligned m).1,ih _ _⟩

/-- An output description is nonempty. A script can rename it and
request an address. No permission union or NOBITS conversion is allowed. -/
def alike (p q : Part) : Bool :=
  p.flags &&& outputMask == q.flags &&& outputMask && (p.zeroFill == q.zeroFill && p.note == q.note)

structure Group where
  first : Part
  rest : List Part
  compatible : ∀ p ∈ rest, alike first p
  rename : Option (List Nat) := none
  clean : ∀ n ∈ rename, 0 ∉ n := by simp
  requested : Option Nat := none
  padding : List Nat := []
  load : Option Nat := none
  exponent : Nat := 0
  fills : List Relr.Dynamic.Script.Fill.Span := []

/-- The translation within a PT_LOAD is constant, including for a
ROM image below the virtual address of its writable data. -/
def Group.delta (g : Group) : Int :=
  match g.requested with
  | none => 0
  | some v => (g.load.getD v : Int) - v

def Group.loadAt (g : Group) (a : Nat) :=
  if g.requested.isSome then g.load.getD a else a

theorem Group.translated {g : Group} {a : Nat} (atAddr : ∀ x ∈ g.requested, a = x) :
    (g.loadAt a : Int) - a = g.delta := by
  cases h : g.requested with
  | none => simp [loadAt,delta,h]
  | some v =>
    have eq := atAddr v h
    simp [loadAt,delta,h,eq]

def Group.parts (g : Group) := g.first :: g.rest
def Group.name (g : Group) := g.rename.getD g.first.name
def Group.zero (g : Group) := g.first.zeroFill
def Group.perm (g : Group) := partPermissions g.first
def Group.natural (g : Group) := g.parts.foldr (fun p a => max p.alignment a) 1
def Group.align (g : Group) := max (2^g.exponent) g.natural

theorem Group.minimum (g : Group) : 2^g.exponent ≤ g.align := Nat.le_max_left ..

theorem Group.positive (g : Group) : 0 < g.align :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) g.minimum

theorem Group.alignment {g : Group} {p : Part} (mem : p ∈ g.parts) :
    max 1 p.alignment ≤ g.align := by
  have pos := g.positive
  suffices p.alignment ≤ g.align by omega
  apply Nat.le_trans _ (Nat.le_max_right ..)
  unfold Group.natural
  generalize g.parts = xs at mem ⊢
  induction xs with
  | nil => contradiction
  | cons q qs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

theorem Group.note_eq {g : Group} {p : Part} (m : p ∈ g.parts) : g.first.note = p.note := by
  rcases List.mem_cons.mp m with rfl | tail
  · rfl
  have h := g.compatible p tail
  simp only [alike,Bool.and_eq_true,beq_iff_eq] at h
  exact h.2.2

theorem Group.attributes {g : Group} {p : Part} (m : p ∈ g.parts) :
    g.first.flags &&& outputMask = p.flags &&& outputMask ∧ g.zero = p.zeroFill ∧ g.perm = partPermissions p := by
  rcases List.mem_cons.mp m with rfl | tail
  · exact ⟨rfl,rfl,rfl⟩
  have h := g.compatible p tail
  simp only [alike,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1,h.2.1,?_⟩
  have eq (k : Nat) (hk : outputMask &&& k = k) : g.first.flags &&& k = p.flags &&& k := by
    simpa only [Nat.and_assoc,hk] using congrArg (· &&& k) h.1
  unfold Group.perm partPermissions
  rw [eq 4 (by decide),eq 1 (by decide)]

/-- Cap each implicit file alignment gap at less than 64 KiB. Beyond
this, a fresh LOAD can advance memory without writing the hole. -/
def fileAlignment := 16 * page

/-- Frame headers serve as individual audit anchors. NOBITS alignment
never consumes file space. -/
def packable (p : Part) := !p.block.unwind && (p.zeroFill || p.alignment ≤ fileAlignment)

/-- Leave ordinary siblings together even if a wide contribution with
the same name occurs between them. -/
def abovePage (p : Part) := decide (page < p.alignment)

def joins (p q : Part) :=
  alike p q && LinkArrays.canonical p.name == LinkArrays.canonical q.name &&
    packable p && (packable q && abovePage p == abovePage q)

def gather : List Part → List Group
  | [] => []
  | p::ps =>
    { first := p, rest := ps.filter (joins p), rename := LinkArrays.rename p.name,
      clean := LinkArrays.clean p.name, compatible := by
        intro q m
        have h := (List.mem_filter.mp m).2
        simp only [joins,Bool.and_eq_true] at h
        exact h.1.1.1 } :: gather (ps.filter fun q => !joins p q)
termination_by ps => ps.length
decreasing_by
  simp_wf
  apply Nat.lt_succ_of_le
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

theorem gathered (ps : List Part) : ((gather ps).flatMap Group.parts).Perm ps := by
  match ps with
  | [] => rw [gather]; exact .refl _
  | p::ps =>
    rw [gather,List.flatMap_cons,Group.parts,List.cons_append]
    exact .cons p (((gathered _).append_left _).trans (List.filter_append_perm (joins p) ps))
termination_by ps.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Read-only reservations need anonymous pages. Linux cannot clear a
partial page after mapping read-only file bytes. A separate load also
avoids file padding for over-aligned writable reservations. -/
def Group.separateZero (g : Group) := g.zero && (g.perm == 4 || page < g.align)
def Group.loadRank (g : Group) := 2*g.perm + g.separateZero.toNat
def rank (g : Group) := 2*g.loadRank + g.zero.toNat

def isOrderedPart (p : Part) := p.flags &&& 0x80 != 0

/-- The relative output order of these sections is independent of the
records that refer to them. -/
def plainParts (ps : List Part) := (prioritize ps).filter fun p => !isOrderedPart p

def positions (ps : List Part) :=
  let groups := (gather ps).mergeSort fun a b => rank a ≤ rank b
  (groups.flatMap Group.parts).map fun p => p.block.id

/-- A record without an owner follows all the others, as in LLD. -/
def ownerKey (ids : List Nat) (p : Part) := ids.idxOf (p.block.linkOrder.getD 0)

/-- If a record has another record as its owner, place the owners first
and repeat until no record moves. -/
def refine (plain records : List Part) : Nat → List Nat → List Nat
  | 0,ids => ids
  | n+1,ids =>
    let next := positions (plain ++ records.mergeSort fun a b => ownerKey ids a ≤ ownerKey ids b)
    if next == ids then ids else refine plain records n next

def ownerOrder (ps : List Part) :=
  let plain := plainParts ps
  let records := (prioritize ps).filter isOrderedPart
  let ids := records.map (·.block.id)
  let chained := (records.filter fun p => p.block.linkOrder.any ids.contains).length
  refine plain records (if chained == 0 then 0 else chained+2) (positions plain)

/-- Check the finished order, given anything placed before the groups.
Every table follows its owners, and a record without an owner is last. -/
def validOrder (before : List Nat) (gs : List Group) : Bool :=
  if !gs.any (fun g => isOrderedPart g.first) then true else
    let ids := before ++ (gs.flatMap Group.parts).map (·.block.id)
    gs.all fun g =>
      let keys := g.parts.map (ownerKey ids)
      !isOrderedPart g.first || (keys.zip keys.tail).all (fun pair => pair.1 ≤ pair.2)

def linkedParts (ps : List Part) :=
  let xs := (prioritize ps).filter isOrderedPart
  if xs.isEmpty then [] else
    let ids := ownerOrder ps
    xs.mergeSort (fun a b => ownerKey ids a ≤ ownerKey ids b)

def arrangedInputs (ps : List Part) := plainParts ps ++ linkedParts ps

theorem linked_perm (ps : List Part) : (linkedParts ps).Perm ((prioritize ps).filter isOrderedPart) := by
  unfold linkedParts
  dsimp only
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
  exact List.mergeSort_perm _ _

theorem arranged_perm (ps : List Part) : (arrangedInputs ps).Perm ps := by
  have h := List.filter_append_perm isOrderedPart (prioritize ps)
  exact ((List.Perm.append_left _ (linked_perm ps)).trans
    (List.perm_append_comm.trans h)).trans (List.mergeSort_perm _ _)

def ordinary (ps : List Part) := (gather (arrangedInputs ps)).mergeSort (fun a b => rank a ≤ rank b)

theorem ordinary_perm (ps : List Part) : ((ordinary ps).flatMap Group.parts).Perm ps :=
  ((List.mergeSort_perm _ _).flatMap_right Group.parts).trans
    ((gathered (arrangedInputs ps)).trans (arranged_perm ps))

end Packing
end LinkReference
