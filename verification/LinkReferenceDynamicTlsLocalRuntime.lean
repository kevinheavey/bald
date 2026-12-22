import LinkReferenceDynamicTlsLocalProofs
import LinkReferenceDynamicTlsRuntimeProofs

/-! Read private GD and LD accesses from relocated code and tuples.
The displacement, DTPOFF32 field and fixed second words survive
resolver updates and writes to descriptors. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Store
open Relr.Dynamic.PltX86 (rip)
open Relr.Dynamic.Tls (Block gd dtpmod template)
open Relr.Dynamic.Runtime (Record Config word Call)
open TlsUse.Runtime (Trace)

variable {x : TlsUse.Image} {b : ByteArray} {cfg : Config} {c : TlsUse.Certificate x b}

theorem tupleLoaded (t : Trace c cfg) {u : Access} (hu : u ∈ x.localSites) (lookup : u.lookup = true)
    (calls : List Call) :
    peek 8 (t.mem calls) (tuple x u) = t.own ∧ peek 8 (t.mem calls) (tuple x u+8) = u.value x.layout.spots ∧
    t.own ∉ x.modules.map (·.id) := by
  obtain ⟨_,lt,fresh⟩ := t.privateId (active hu)
  have h := (installed c hu).2
  simp only [lookup,ite_true] at h
  obtain ⟨_,_,_,value,untouched,_⟩ := h
  have read : peek 8 (t.mem calls) (tuple x u+8) = number b (tuple x u+8) 8 :=
    congrArg Relr.value (TlsUse.unchanged c t.schedule calls untouched)
  refine ⟨?_,read.trans value,fresh⟩
  obtain ⟨cell,hc,eq⟩ := LinkObjects.read_all t.compiled _ (moduleRow hu)
  change Except.ok (ε := String)
    (Relr.Dynamic.Runtime.Cell.mk (tuple x u) (.data (word t.own))) = .ok cell at eq
  cases eq
  have stored := Relr.Dynamic.Runtime.effect t.safe (TlsUse.initial c) calls _ hc
  change Relr.Store.read (t.mem calls) (tuple x u) (word t.own).length = word t.own at stored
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
    {ld off : Access} (hl : ld ∈ x.localSites) (look : ld.lookup = true) (base : ld.gd = false)
    (ho : off ∈ x.localSites) (offset : off.lookup = false)
    {bs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs)
    (own : t.own = w.id) (init : w.init = template b (segment c.obj)) :
    let p := w.base + off.offset x.layout.spots
    execute ld off x.layout.spots (t.mem calls) bias bs w.tp = some p ∧
    Libc.Isolated bs w p ∧
    ∀ f : File, Relr.Dynamic.Tls.initialMemory f bs p = off.initial := by
  obtain ⟨disp,_,_⟩ := resolver c hl look bias
  obtain ⟨modnum,second,_⟩ := tupleLoaded t hl look calls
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
    simp only [Access.value,TlsUse.privateSlot,base,Bool.false_eq_true,ite_false,TlsUse.privateValue]
    exact reach
  · intro f
    rw [← Relr.Dynamic.Tls.initialized ok live f] at byte
    obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp byte
    rw [Relr.Store.read_at] at value
    exact value

def executeGD (u : Access) (m : Map) (mem : File) (bias : Nat) (bs : List Block) (tp : Nat) :=
  let p := addr m ".text"+u.field
  let slot := rip (bias+(p+4)) (peek 4 mem p) - bias
  gd bs tp (peek 8 mem slot) (peek 8 mem (slot+8))

/-- Resolve a private global-dynamic access from the actual instruction,
the loaded module number and the unrelocated second word. -/
theorem deliveredGD (t : Trace c cfg) (calls : List Call) (bias : Nat)
    {u : Access} (hu : u ∈ x.localSites) (lookup : u.lookup = true) (global : u.gd = true)
    {bs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs)
    (own : t.own = w.id) (init : w.init = template b (segment c.obj)) :
    let p := w.base + u.offset x.layout.spots
    executeGD u x.layout.spots (t.mem calls) bias bs w.tp = some p ∧
    Libc.Isolated bs w p ∧
    ∀ f : File, Relr.Dynamic.Tls.initialMemory f bs p = u.initial := by
  obtain ⟨disp,_,_⟩ := resolver c hu lookup bias
  obtain ⟨modnum,second,_⟩ := tupleLoaded t hu lookup calls
  have module : t.own = dtpmod w := by
    unfold dtpmod
    rw [← own,Nat.mod_eq_of_lt (t.privateId (active hu)).2.1]
  have code : peek 4 (t.mem calls) (addr x.layout.spots ".text"+u.field) =
      number b (addr x.layout.spots ".text"+u.field) 4 :=
    congrArg Relr.value (TlsUse.unchanged c t.schedule calls (installed c hu).1)
  have h := (installed c hu).2
  simp only [lookup,global,ite_true] at h
  obtain ⟨small,initial⟩ := h.1.2.2
  have byte : w.init[u.offset x.layout.spots]? = some u.initial := by
    rw [init,Relr.Dynamic.Tls.template_exact b _ _ small,initial]
  have lt := (List.getElem?_eq_some_iff.mp byte).1
  refine ⟨?_,Libc.isolated_at ok live lt,?_⟩
  · dsimp only [executeGD]
    rw [code,disp,Nat.add_sub_cancel_left,modnum,module,second]
    have exactOff : Relr.Dynamic.Tls.dtpoff (u.offset x.layout.spots) 0 = u.offset x.layout.spots := by
      have valid := ok
      simp only [Relr.Dynamic.Tls.layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
      obtain ⟨_,_,tp,delta,len⟩ := (valid.2 w live).1
      unfold Relr.Dynamic.Tls.dtpoff
      rw [Nat.add_zero]
      exact Nat.mod_eq_of_lt (Nat.lt_trans lt (Nat.lt_of_le_of_lt (Nat.le_trans len delta) tp))
    have delivered := (Relr.Dynamic.Tls.addresses ok live 0 (u.offset x.layout.spots) 0
      (by rw [exactOff]; exact lt)).1
    rw [exactOff] at delivered
    simpa [Access.value,TlsUse.privateSlot,global,TlsUse.privateValue,Access.offset] using delivered
  · intro f
    rw [← Relr.Dynamic.Tls.initialized ok live f] at byte
    obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp byte
    rw [Relr.Store.read_at] at value
    exact value

end LinkReference.Dynamic.TlsLocal
