import ImportPlanned
import PeLinkImported

/-! The planner's imports in the words of the claim about PE links: what Bald writes is what `ImportNeed.Grants` asks for. -/
open Aeneas Aeneas.Std Result bald_pe_import
open MapLooks (look)
open ImportSizes ImportGroups ImportPlaces ImportArranged ImportPlanned
open PeBytes (raw)
open PeParts
open PeLink.Meaning (ImportNeed)
namespace ImportGranted

/-- A row of the planner in plain types. -/
def need (n : Needed) : ImportNeed := ⟨spelled n.dll.bytes.val,spelled n.symbol.bytes.val,called n⟩

/-- Where a symbol has its slot. The address tables start at `from_`. -/
def slot (needed : List Needed) (t : Idata) (from_ : Nat) (symbol_ : String) : Option Nat :=
  (needed.find? fun n => spelled n.symbol.bytes.val == symbol_).bind fun n => (look t.iat_slots n.symbol).map fun v => from_+v.val

private theorem slot_eq {needed : List Needed} {t : Idata} {from_ : Nat} {n : Needed} (mem : n ∈ needed) :
    slot needed t from_ (need n).symbol = (look t.iat_slots n.symbol).map fun v => from_+v.val := by
  unfold slot
  cases e : needed.find? fun m => spelled m.symbol.bytes.val == (need n).symbol with
  | none => simpa [need] using List.find?_eq_none.mp e n mem
  | some m =>
    have same_ : m.symbol = n.symbol := same_name.mpr (SpelledOrder.spelled_inj (by simpa [need] using List.find?_some e))
    rw [Option.bind_some,same_]

/-- What the loader finds is what the claim wants for these needs. -/
theorem grants {libraries : List PeLink.Import} {needed : List Needed} {w from_ : Nat} {t : Idata} (h : Given w libraries needed from_ t) :
    ImportNeed.Grants libraries (needed.map need) (slot needed t from_) false := by
  constructor
  · intro n mem
    obtain ⟨n',mem',rfl⟩ := List.mem_map.mp mem
    obtain ⟨v,at_,l,hl,lib,entry⟩ := h.every n' mem'
    exact ⟨_,by rw [slot_eq mem',at_]; rfl,l,hl,lib,by rw [PeLink.Meaning.shown_now]; exact entry⟩
  · intro l hl
    obtain ⟨soon,full,each⟩ := h.nothing_else l hl
    refine ⟨soon,full,fun s hs => ?_⟩
    obtain ⟨n,mem,v,at_,lib,rfl⟩ := each s hs
    exact ⟨_,List.mem_map_of_mem mem,by rw [slot_eq mem,at_]; rfl,lib,(PeLink.Meaning.shown_now _).symm⟩

/-- Slots come one after another, so each has its own. -/
theorem slots_apart {dir size ilt iat w : Nat} {gs : List Library} {t : Idata} (h : Arranged dir size ilt iat w gs t) (pos : 0 < w) {n m : Needed}
    (hn : n ∈ all gs) (hm : m ∈ all gs) {v : Std.U64} (one : look t.iat_slots n.symbol = some v) (two : look t.iat_slots m.symbol = some v) : n = m := by
  obtain ⟨g,hg,hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨g',hg',hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp hg
  obtain ⟨j',at_'⟩ := List.mem_iff_getElem?.mp hg'
  obtain ⟨k,nth⟩ := List.mem_iff_getElem?.mp hn
  obtain ⟨k',nth'⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨_,e,p⟩ := h.slots j g k n at_ nth
  cases one.symm.trans e
  obtain ⟨_,e,p'⟩ := h.slots j' g' k' m at_' nth'
  cases two.symm.trans e
  have ends {j k : Nat} {g : Library} {n : Needed} (at_ : gs[j]? = some g) (nth : g.2.val[k]? = some n) {j' : Nat} (less : j < j') :
      room w (gs.take j)+k*w < room w (gs.take j') := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    have small := (List.getElem?_eq_some_iff.mp nth).1
    have whole : gs.take j' = gs.take (j+1) ++ (gs.take j').drop (j+1) := by
      have := List.take_append_drop (j+1) (gs.take j')
      rw [List.take_take,Nat.min_eq_left (by omega)] at this
      exact this.symm
    rw [whole,room_append,List.take_succ_eq_append_getElem lt,room_append,is]
    have : k*w < (g.2.val.length+1)*w := Nat.mul_lt_mul_of_pos_right (by omega) pos
    simp only [room,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  rcases Nat.lt_trichotomy j j' with less | rfl | less
  · have := ends at_ nth less; omega
  · cases at_.symm.trans at_'
    have : k*w = k'*w := by omega
    cases Nat.eq_of_mul_eq_mul_right pos this
    exact Option.some.inj (nth.symm.trans nth')
  · have := ends at_' nth' less; omega

theorem apart {needed : List Needed} {t : Idata} {w from_ : Nat} (h : Planned w needed t) (pos : 0 < w) :
    ImportNeed.Apart (needed.map need) (slot needed t from_) := by
  obtain ⟨_,_,_,gs,_,_,perm,_,_,_,arranged⟩ := h
  refine ⟨fun n hn m hm a one two => ?_⟩
  obtain ⟨n,inside,rfl⟩ := List.mem_map.mp hn
  obtain ⟨m,inside',rfl⟩ := List.mem_map.mp hm
  rw [slot_eq inside] at one
  rw [slot_eq inside'] at two
  obtain ⟨v,p,p'⟩ := Option.map_eq_some_iff.mp one
  obtain ⟨u,q,q'⟩ := Option.map_eq_some_iff.mp two
  have : v = u := by scalar_tac
  subst this
  rw [slots_apart arranged pos (perm.mem_iff.mpr inside) (perm.mem_iff.mpr inside') p q]

/-- **Bald's import table is what the claim asks for.** Wherever it is mapped, the loader finds the needs and nothing else, each at the address that
the rest of the link uses for its slot. -/
theorem planned_grants {needed : List Needed} {t : Idata} {machine : PeLink.Machine} {rva : Std.U64} (fit : ImportTables.Fits machine t)
    (plan_ : Planned machine.width needed t) (good : Good needed) (above : 0 < rva.val) (below : rva.val+t.size.val < 2^31) :
    ImportNeed.Apart (needed.map need) (slot needed t (rva.val+t.iat_off.val)) ∧ ∃ buf, write_inner t rva = ok (.Ok buf) ∧ buf.val.length = t.size.val ∧
      ∀ m : PeLink.Tables.Memory, m.Holds rva.val (raw buf.val) → ∃ libraries, m.imports machine rva.val = .ok libraries ∧
        ImportNeed.Grants libraries (needed.map need) (slot needed t (rva.val+t.iat_off.val)) false := by
  refine ⟨apart plan_ (by rcases fit with ⟨h,_⟩ | ⟨h,_⟩ <;> omega),?_⟩
  obtain ⟨buf,run,len,each⟩ := loads fit plan_ good above below
  refine ⟨buf,run,len,fun m holds => ?_⟩
  obtain ⟨libraries,read,given_,_⟩ := each m holds
  exact ⟨libraries,read,grants given_⟩

#print axioms planned_grants
end ImportGranted
