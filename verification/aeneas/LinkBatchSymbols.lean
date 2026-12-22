import LinkBatchRoutes
import LinkLocalFind
import LinkDispatchInput

/-! Project the selected definitions once per input object. Both replays
use the input symbol number to read the same table. Unused symbols need
not resolve. A missing definition at an active site is never a zero. -/
open Aeneas Aeneas.Std Result Relr.Elf Relr.Elf.Objects
open Relr.Extracted.Reader LinkLayout LinkObjects LinkPlan LinkReference.Extracted
namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open bald_resolve_binding.bald_resolve_types

structure Symbols where
  firstGlobal : Std.Usize
  rows : List (Option Destination)
  fits : rows.length ≤ Std.Usize.max
  redirect : Std.U32 → Std.U32
  /-- Global ID to the representative slot in this normalized defining file. -/
  owners : Slice Std.U32
  preserves : ∀ {n : Std.U32} {o}, rows[n.val]? = some o → firstGlobal.val ≤ n.val →
    ∃ m, owners.val[(redirect n).val]? = some m ∧ rows[m.val]? = some o

/-- The input slots and their observations are fixed. Global numbering
and the representative chosen for a global may vary between views. -/
structure SameRows (a b : Symbols) : Prop where
  boundary : a.firstGlobal = b.firstGlobal
  rows : a.rows = b.rows

private def identityOwners (f : FileInfo) : Slice Std.U32 :=
  .from ((List.range (count f)).map (scalar (ty := .U32))) (by simp [count])

theorem scalar_id (n : Std.U32) : (scalar n.val : Std.U32) = n := by
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat 32 n.val).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]

private theorem selfOwner {f : FileInfo} {n : Std.U32} (inside : n.val < count f) :
    (identityOwners f).val[n.val]? = some n := by
  simp [identityOwners,inside,scalar_id]

def decision (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (q : Option Nat × Bool) : Option Destination :=
  match (select j l g q.1 q.2).match with
  | .ok (.resolved t) => some t
  | _ => none

private def choose (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (b : ByteArray) (f : FileInfo) (n : Nat) : Option Destination :=
  if n ≠ 0 ∧ n < firstNonlocal f then
    match (LocalValue.find j l idx b f n).match with
    | .ok t => some t
    | _ => none
  else decision select j l g (symbolAt idx f n)

def collect (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (b : ByteArray) (f : FileInfo) : Symbols :=
  ⟨scalar (firstNonlocal f),
    (List.range (count f)).map (choose select j l g idx b f),
    by simp [count],representative idx f,identityOwners f,by
    intro n o hit _
    have inside := (List.getElem?_eq_some_iff.mp hit).choose
    simp only [List.length_map,List.length_range] at inside
    by_cases gl : n.val < firstNonlocal f
    · exact ⟨n,by rw [representative,ite_eq_left gl]; exact selfOwner inside,hit⟩
    obtain ⟨lo,hi,key⟩ := route idx inside (Nat.le_of_not_gt gl)
    refine ⟨_,selfOwner hi,?_⟩
    simpa [inside,hi,choose,gl,Nat.not_lt_of_ge lo,key] using hit⟩

variable {select : SelectorFn} {j : Job} {l : Layout} {g : Global}
  {idx : Nat} {f : FileInfo} {x : Action} {t : Destination}

/-- The global row in the translated lookup starts exactly at sh_info. -/
theorem boundary {b : ByteArray} (read : readInfoAs 8 1 b = .ok f)
    (size : b.size ≤ Std.Usize.max) (partition : Partitioned f)
    (select : SelectorFn) (j : Job) (l : Layout) (g : Global) (idx : Nat) :
    let first := (collect select j l g idx b f).firstGlobal.val
    first = number b (number b 40 8 + f.table*64 + 44) 4 ∧
      ∀ {i sym}, f.symbols[i]? = some sym → (i < first ↔ sym.binding = 0) := by
  have extent := (tables read).symbol_bytes
  have small : firstNonlocal f ≤ Std.Usize.max := by have := partition.bound; omega
  have eq : (collect select j l g idx b f).firstGlobal.val = firstNonlocal f :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by scalar_tac))
  dsimp only
  rw [eq]
  exact ⟨firstNonlocal_input read,fun h => partition.local_iff h⟩

/-- Route ordinary input locals to the planner and other references to
the binding selector. The null row takes the anonymous-target path. -/
theorem collected {r : Request} {ms : List ByteArray} {out b : ByteArray} {a : Site}
    (ready : prepare r = .ok j) (image : Implements j l out) (pick : correct select j l)
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (size : b.size ≤ Std.Usize.max)
    (partition : Partitioned f) (live : a ∈ sites j.source (oracle j.source.input)) (den : x.denotes a)
    (indexed : x.indexed idx f) (g : Global) :
    ∃ t, (collect select j l g idx b f).rows[x.row.sym.val]? = some (some t) ∧
      Addressed t a.kind (place l (oracle j.source.input) a).target := by
  obtain ⟨_,_,_,_,_,sym,weak⟩ := den
  have key := indexed.2
  rw [sym,weak] at key
  by_cases here : x.row.sym.val ≠ 0 ∧ x.row.sym.val < firstNonlocal f
  · have ix := Nat.lt_of_lt_of_le here.2 partition.bound
    have slot := Array.getElem?_eq_getElem ix
    have binding := (partition.local_iff slot).mp here.2
    simp only [symbolAt,ite_eq_right here.1,slot,markerRef,ite_eq_left binding,Prod.mk.injEq] at key
    obtain ⟨t,run,target⟩ := LocalValue.found ready image archive member read size
      (n := x.row.sym) indexed.1 slot binding live key.1.symm key.2.symm
    exact ⟨t,by simp [collect,indexed.1,choose,here,run],target⟩
  · obtain ⟨t,run,target⟩ := pick live g
    exact ⟨t,by simp [collect,indexed.1,choose,here,key,decision,run],target⟩

theorem local_decision (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (b : ByteArray) (f : FileInfo) {n : Nat} {t : Destination}
    (anonymous : select j l g none false = ok (.resolved Binding.nullTarget))
    (before : n < firstNonlocal f) (inside : n < count f)
    (found : LocalValue.find j l idx b f n = ok t)
    (zero : n = 0 → t.address = 0#u64) :
    ((collect select j l g idx b f).rows[n]?.join.getD Binding.nullTarget).address = t.address := by
  by_cases z : n = 0
  · rw [zero z]
    subst n
    simp [collect,inside,choose,decision,symbolAt,anonymous,Binding.nullTarget]
  · simp [collect,inside,choose,z,before,found]

theorem global_decision (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (b : ByteArray) (f : FileInfo) {n : Nat}
    (gl : firstNonlocal f ≤ n) (inside : n < count f) :
    (collect select j l g idx b f).rows[n]? = some (decision select j l g (symbolAt idx f n)) := by
  simp [collect,choose,inside,Nat.not_lt_of_ge gl]

theorem same_query (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (b : ByteArray) (f : FileInfo)
    {n m : Nat} (ng : firstNonlocal f ≤ n) (mg : firstNonlocal f ≤ m)
    (ni : n < count f) (mi : m < count f) (eq : symbolAt idx f n = symbolAt idx f m) :
    (collect select j l g idx b f).rows[n]? = (collect select j l g idx b f).rows[m]? := by
  simp [collect,choose,ni,mi,Nat.not_lt_of_ge ng,Nat.not_lt_of_ge mg,eq]

namespace Symbols

def ids (s : Symbols) := (List.range s.rows.length).map (scalar (ty := .U32))

def row (s : Symbols) : Slice Std.U32 :=
  .from ((s.ids.drop s.firstGlobal.val).map s.redirect) (by simp [ids]; have := s.fits; omega)

def flag (t : Destination) : Std.U8 := if t.weak_undefined then 64#u8 else 0#u8

def slice {α : Type} (s : Symbols) (p : Destination → α) : Slice α :=
  .from (s.rows.map fun o => p (o.getD Binding.nullTarget)) (by simpa using s.fits)

variable {s : Symbols} {n : Std.U32}

theorem idAt {o : Option Destination} (hit : s.rows[n.val]? = some o) :
    s.ids[n.val]? = some n := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  simp [ids,lt,scalar_id]

def byGlobal {α : Type} (s : Symbols) (p : Std.U32 → α) : Slice α :=
  .from (s.owners.val.map p) (by simp)

theorem globalId {o : Option Destination} (hit : s.rows[n.val]? = some o) (gl : s.firstGlobal.val ≤ n.val) :
    s.row.val[n.val - s.firstGlobal.val]? = some (s.redirect n) := by
  simp [row,List.getElem?_drop,Nat.add_sub_of_le gl,idAt hit]

theorem entry {α : Type} (p : Destination → α) (hit : s.rows[n.val]? = some (some t)) :
    (s.slice p).val[n.val]? = some (p t) := by
  simp [slice,hit]

end Symbols

/-- The same global query at different ELF indices shares a single
resolution slot, even before the first relocation is decoded. -/
theorem repeated {n m : Std.U32} (inside : n.val < count f) (other : m.val < count f)
    (gl : firstNonlocal f ≤ n.val) (gm : firstNonlocal f ≤ m.val)
    (same : symbolAt idx f n.val = symbolAt idx f m.val)
    (select : SelectorFn) (j : Job) (l : Layout) (g : Global) (b : ByteArray) :
    let s := collect select j l g idx b f
    ∃ id, s.row.val[n.val - s.firstGlobal.val]? = some id ∧
      s.row.val[m.val - s.firstGlobal.val]? = some id := by
  intro s
  have first : s.firstGlobal.val ≤ firstNonlocal f := by
    change (BitVec.ofNat _ _).toNat ≤ _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_le ..
  have length : s.rows.length = count f := by simp [s,collect]
  have a : n.val < s.rows.length := length.symm ▸ inside
  have b : m.val < s.rows.length := length.symm ▸ other
  have eq : s.redirect n = s.redirect m := coalesce inside gl gm same
  exact ⟨_,Symbols.globalId (List.getElem?_eq_getElem a) (first.trans gl),
    eq.symm ▸ Symbols.globalId (List.getElem?_eq_getElem b) (first.trans gm)⟩

end LinkReference.Batch
