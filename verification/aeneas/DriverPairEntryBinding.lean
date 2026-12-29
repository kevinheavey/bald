import DriverPairEntryStores
import DriverImageEnters
import DriverWinnerGate
import DriverCallerProviders

/-! The stripped pair's ordinary ELF64 section path. Keep the native
global numbering through bind and diagnosis. A section value reads the
winning symbol, not the first use of its spelling or the SystemLink key. -/
namespace DriverPairEntry
open LinkReference.Equivalence DriverPositiveExample DriverWinnerGate
open DriverImageEnters DriverProductionObserve
open DriverCallerProviders (Decoded buffers)
open Relr.Elf.Objects (FileInfo)
open LinkRoutes (Types Calls)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The output section address and the input contribution's offset
are the operands of the ordinary branch of section_sym_value. -/
structure Piece where
  address : UInt64
  offset : UInt64

abbrev Layout := Nat → Nat → Option Piece

/-- Non-merged, non-TLS, non-IFUNC, no deletions. The partial projection
has no value for a missing symbol or placement. -/
def assign (infos : Nat → FileInfo) (layout : Layout) (pos : Position) : Option UInt64 := do
  let sym ← (infos pos.1).symbols[pos.2]?
  guard (sym.sect ≠ 0 ∧ sym.sect < 0xff00 ∧ sym.kind ≠ 10)
  let p ← layout pos.1 sym.sect
  return p.address + p.offset + sym.value.toUInt64

/-- Local observations of the unswept, stripped resolve_general calls.
No assumption on the order in which the workers return, the initial
contents, or the value obtained by any particular lookup. -/
structure Writes (cs : Index) (infos : Nat → FileInfo) (layout : Layout)
    (old : List UInt64) (trace : List (Nat × UInt64)) : Prop where
  room : cs.length ≤ old.length
  visit : ∀ i < cs.length, ∃ w, (i,w) ∈ trace
  step : ∀ i w, (i,w) ∈ trace →
    ((cs[i]?.bind Cell.winner).bind (assign infos layout)) = some w

def resolve (cs : Index) (h : String → UInt64) (values : List UInt64) : Resolution :=
  ⟨find cs h,fun i => cs[i]?.bind Cell.winner,fun i => values[i]?⟩

variable {infos : Nat → FileInfo} {route : String → Nat} {h : String → UInt64}
  {old values : List UInt64} {trace : List (Nat × UInt64)}
  {cs : Index} {layout : Layout} {piece : Piece}

/-- Agreement with the strict ordinary provider walk, including when
the first global belongs to the callee. -/
theorem bound (rows : Decoded buffers infos)
    (left : route "_start" < 16) (right : route "f" < 16)
    (table : cs = published route h) (placed : layout 0 1 = some piece)
    (writes : Writes cs infos layout old trace) (result : values = stores old trace) :
    Bound (resolve cs h values) route h (piece.address + piece.offset) ∧
    ∃ i, (resolve cs h values).lookup "_start" = some i ∧
      idAt cs (0,1) = some i ∧
      (resolve cs h values).origin i =
        (DriverBindOrdinary.binding DriverBindOrdinary.Pair.chosen.files).winners["_start"]? := by
  subst cs
  obtain ⟨found,win⟩ := winner h left right
  refine ⟨⟨left,right,rfl,fun _ => rfl,?_⟩,_,found,?_,win.trans rows.entry.lookup.symm⟩
  · intro i hit
    have row : (infos 0).symbols[1]? = some DriverCallerProviders.start := by
      rw [← Array.getElem?_toList,(rows.rows (a := 0) (by rw [DriverCallerProviders.size]; decide)).2.2]
      rfl
    have value : assign infos layout (0,1) = some (piece.address + piece.offset) := by
      simp [assign,row,DriverCallerProviders.start,Relr.Elf.Objects.Symbol.kind,guard,placed]
    change (published route h)[i]?.bind Cell.winner = some (0,1) at hit
    have lt : i < (published route h).length := by
      obtain ⟨_,here,_⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp here
      exact lt
    have same (w) (mem : (i,w) ∈ trace) : w = piece.address + piece.offset := by
      have step := writes.step _ _ mem
      rw [hit,Option.bind_some,value] at step
      exact (Option.some.inj step).symm
    obtain ⟨w,mem⟩ := writes.visit i lt
    rw [same w mem] at mem
    subst values
    exact stored (Nat.lt_of_lt_of_le lt writes.room) mem same
  · rw [published_eq h left right]
    exact (exactResult _ _ _).2.2.1

variable {T : Types} {W ε G P R D L : Type}
  {a : DriverShardPrep.Gathering T W} {v : View T} {t : Calls T}
  {r : Native T ε G P R D L} {g : G} {pop : P}

/-- Retain the keys as well as the slot numbers from resolve_mid.
Exact alone would permit an index with the right slots and wrong keys. -/
theorem publication (site : Site a v t r g pop) {z d}
    (globals : r.globals pop = .ok z) (mask : r.comdat pop = .ok d)
    (live : t.kept d = fun _ _ => true)
    (files : (r.objects pop).map v.symbols = [PC.a.symbols,SystemExample.b.symbols])
    (slices : ∀ s, s < 16 → a.rows z s = DriverShardPrep.expected route s) :
    v.inspect (r.winners pop) = published route (v.confirm (r.settings g)) := by
  let hash := v.confirm (r.settings g)
  let xs := pairRows (route "_start") (route "f") hash
  have read : ∀ s, s < 16 →
      inputs a v t (r.settings g) (r.objects pop) d z s = some (xs s) := by
    intro s lt
    unfold inputs
    rw [live,files,slices s lt]
    exact decoded route hash s
  rw [native site globals mask read,v.copy]
  simp only [published,decoded,Option.getD_some]
  rfl

#print axioms bound
#print axioms publication
end DriverPairEntry
