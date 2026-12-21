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

private def localAt (f : FileInfo) (n : Nat) : Option Objects.Symbol :=
  if n = 0 then none else f.symbols[n]?.filter fun s => s.binding == 0

private def choose (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (b : ByteArray) (f : FileInfo) (n : Nat) : Option Destination :=
  match localAt f n with
  | some _ =>
    match (LocalValue.find l idx b f n).match with
    | .ok t => some t
    | _ => none
  | none =>
    let key := symbolAt idx f n
    match (select j l g key.1 key.2).match with
    | .ok (.resolved t) => some t
    | _ => none

def collect (select : SelectorFn) (j : Job) (l : Layout) (g : Global)
    (idx : Nat) (b : ByteArray) (f : FileInfo) : Symbols :=
  ⟨scalar ((f.sections[f.table]?).map (·.info) |>.getD f.symbols.size),
    (List.range (count f)).map (choose select j l g idx b f),
    by simp [count]⟩

variable {select : SelectorFn} {j : Job} {l : Layout} {g : Global}
  {idx : Nat} {f : FileInfo} {x : Action} {t : Destination}

/-- Route ordinary input locals to the planner and other references to
the binding selector. The null row takes the anonymous-target path. -/
theorem collected {r : Request} {ms : List ByteArray} {out b : ByteArray} {a : Site}
    (ready : prepare r = .ok j) (image : Implements j l out) (pick : correct select j l)
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (size : b.size ≤ Std.Usize.max)
    (live : a ∈ sites j.source (oracle j.source.input)) (den : x.denotes a)
    (indexed : x.indexed idx f) (g : Global) :
    ∃ t, (collect select j l g idx b f).rows[x.row.sym.val]? = some (some t) ∧
      Addressed t a.kind (place l (oracle j.source.input) a).target := by
  obtain ⟨_,_,_,_,_,sym,weak⟩ := den
  have key := indexed.2
  rw [sym,weak] at key
  cases here : localAt f x.row.sym.val with
  | none =>
    obtain ⟨t,run,target⟩ := pick live g
    exact ⟨t,by simp [collect,indexed.1,choose,here,key,run],target⟩
  | some row =>
    have raw := here
    unfold localAt at here
    split at here
    · contradiction
    rename_i nz
    obtain ⟨slot,loc⟩ := Option.filter_eq_some_iff.mp here
    have binding := beq_iff_eq.mp loc
    simp only [symbolAt,ite_eq_right nz,slot,markerRef,ite_eq_left binding,Prod.mk.injEq] at key
    obtain ⟨t,run,target⟩ := LocalValue.found ready image archive member read size
      (n := x.row.sym) indexed.1 slot binding live key.1.symm key.2.symm
    exact ⟨t,by simp [collect,indexed.1,choose,raw,run],target⟩

namespace Symbols

def ids (s : Symbols) := (List.range s.rows.length).map (scalar (ty := .U32))

def row (s : Symbols) : Slice Std.U32 :=
  .from (s.ids.drop s.firstGlobal.val) (by simp [ids]; have := s.fits; omega)

def flag (t : Destination) : Std.U8 := if t.weak_undefined then 64#u8 else 0#u8

def slice {α : Type} (s : Symbols) (p : Destination → α) : Slice α :=
  .from (s.rows.map fun o => p (o.getD Binding.nullTarget)) (by simpa using s.fits)

variable {s : Symbols} {n : Std.U32}

theorem idAt (hit : s.rows[n.val]? = some (some t)) :
    s.ids[n.val]? = some n := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have same : (scalar n.val : Std.U32) = n := by
    apply UScalar.eq_of_val_eq
    change (BitVec.ofNat 32 n.val).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]
  simp [ids,lt,same]

theorem globalId (hit : s.rows[n.val]? = some (some t)) (gl : s.firstGlobal.val ≤ n.val) :
    s.row.val[n.val - s.firstGlobal.val]? = some n := by
  simpa [row,List.getElem?_drop,Nat.add_sub_of_le gl] using idAt hit

theorem entry {α : Type} (p : Destination → α) (hit : s.rows[n.val]? = some (some t)) :
    (s.slice p).val[n.val]? = some (p t) := by
  simp [slice,hit]

end Symbols
end LinkReference.Batch
