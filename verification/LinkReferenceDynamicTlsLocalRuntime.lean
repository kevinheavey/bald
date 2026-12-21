import LinkReferenceDynamicTlsLocalProofs
import LinkReferenceDynamicTlsRuntimeProofs

/-! Read the TLSLD displacement, the module tuple and the signed
DTPOFF32 result in a single relocated image. Neither ordinary resolver
updates nor writes to descriptors can overwrite those fields. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Store
open Relr.Dynamic.PltX86 (rip)
open Relr.Dynamic.Tls (Block gd dtpmod template)
open Relr.Dynamic.Runtime (Record Config word Call)
open TlsUse.Runtime (Trace)

variable {x : TlsUse.Image} {b : ByteArray} {cfg : Config} {c : TlsUse.Certificate x b}

theorem tupleLoaded (t : Trace c cfg) (enabled : x.localSites.isEmpty = false)
    (calls : List Call) :
    peek 8 (t.mem calls) (tuple x) = t.own ∧ peek 8 (t.mem calls) (tuple x+8) = 0 ∧
    t.own ∉ x.modules.map (·.id) := by
  obtain ⟨_,lt,fresh⟩ := t.privateId enabled
  obtain ⟨_,_,_,_,_,_,zero,untouched,_⟩ := c.privateTls enabled
  have read : peek 8 (t.mem calls) (tuple x+8) = number b (tuple x+8) 8 :=
    congrArg Relr.value (TlsUse.unchanged c t.schedule calls untouched)
  refine ⟨?_,read.trans zero,fresh⟩
  obtain ⟨cell,hc,eq⟩ := LinkObjects.read_all t.compiled _ (moduleRow enabled)
  change Except.ok (ε := String)
    (Relr.Dynamic.Runtime.Cell.mk (tuple x) (.data (word t.own))) = .ok cell at eq
  cases eq
  have stored := Relr.Dynamic.Runtime.effect t.safe (TlsUse.initial c) calls _ hc
  change Relr.Store.read (t.mem calls) (tuple x) (word t.own).length = word t.own at stored
  rw [Relr.Dynamic.Runtime.width] at stored
  exact TlsUse.Runtime.fetched stored lt

def execute (ld off : Access) (m : Map) (mem : File) (bias : Nat)
    (bs : List Block) (tp : Nat) : Option Nat :=
  let p := addr m ".text"+ld.field
  let loc := rip (bias+(p+4)) (peek 4 mem p) - bias
  let addend := peek 4 mem (addr m ".text"+off.field)
  (gd bs tp (peek 8 mem loc) (peek 8 mem (loc+8))).map (·+addend)

/-- Any local module lookup can serve any of this module's offset
uses. The combined sequence reaches the original byte of the current
thread, including a zero-fill byte. -/
theorem delivered (t : Trace c cfg) (calls : List Call) (bias : Nat)
    {ld off : Access} (hl : ld ∈ x.localSites) (look : ld.lookup = true)
    (ho : off ∈ x.localSites) (offset : off.lookup = false)
    {bs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs)
    (own : t.own = w.id) (init : w.init = template b (segment c.obj)) :
    let p := w.base + off.offset x.layout.spots
    execute ld off x.layout.spots (t.mem calls) bias bs w.tp = some p ∧
    Libc.Isolated bs w p ∧
    ∀ f : File, Relr.Dynamic.Tls.initialMemory f bs p = off.initial := by
  obtain ⟨disp,zero,_⟩ := resolver c hl look bias
  obtain ⟨modnum,second,_⟩ := tupleLoaded t (active hl) calls
  obtain ⟨field,byte,reach⟩ := address c ho offset ok live init
  have code (a : Access) (ha : a ∈ x.localSites) :
      peek 4 (t.mem calls) (addr x.layout.spots ".text"+a.field) =
      number b (addr x.layout.spots ".text"+a.field) 4 :=
    congrArg Relr.value (TlsUse.unchanged c t.schedule calls (installed c ha).1)
  rw [field] at byte
  have lt := (List.getElem?_eq_some_iff.mp byte).1
  refine ⟨?_,Libc.isolated_at ok live lt,?_⟩
  · have module : t.own = dtpmod w := by
      unfold dtpmod
      rw [← own,Nat.mod_eq_of_lt (t.privateId (active hl)).2.1]
    dsimp only [execute]
    rw [code ld hl,disp,Nat.add_sub_cancel_left,modnum,module,second,code off ho]
    rw [zero] at reach
    exact reach
  · intro f
    rw [← Relr.Dynamic.Tls.initialized ok live f] at byte
    obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp byte
    rw [Relr.Store.read_at] at value
    exact value

end LinkReference.Dynamic.TlsLocal
