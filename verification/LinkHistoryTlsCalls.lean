import LinkHistoryTlsTemplate
import LinkReferenceDynamicTlsCompareProofs

/-! Two independently linked sets of providers, including different
file coordinates, dynamic symbol ordering and contents outside PT_TLS.
Inspect the consumer in the scope of its own providers on each side. -/
namespace LinkHistoryTls
open LinkReference.Dynamic LinkReference.Dynamic.TlsCompare Relr.Dynamic.Tls
open Relr.Dynamic.Runtime (Config Call)

abbrev Library := Relr.Dynamic.Tls.Module

def Supplied (x : TlsUse.Image) :=
  (x.modules.map (·.id)).Nodup ∧ ∀ m ∈ x.modules, TlsUse.Runtime.Supplied m

def Related (m n : Library) :=
  m.name = n.name ∧ m.align = n.align ∧ m.delta = n.delta ∧
  template m.file m.segment = template n.file n.segment

def Compatible (x y : TlsUse.Image) :=
  Supplied x ∧ Supplied y ∧ x.sites = y.sites ∧
  x.modules.map (·.name) = y.modules.map (·.name) ∧
  (∀ u ∈ x.sites, (lookup x.modules u.slot.name).isSome = true ∧
    lookup x.modules u.slot.name = lookup y.modules u.slot.name) ∧
  ∀ m ∈ x.modules, ∀ n ∈ y.modules, m.id = n.id → Related m n

instance (x y) : Decidable (Compatible x y) := by
  unfold Compatible Supplied Related
  infer_instance

structure Consumers (x y : TlsUse.Image) (ref file : ByteArray) where
  linked : TlsUse.link x = .ok ref
  left : Scan x ref
  right : Scan y file
  reference : Run left witness 2
  native : Run right witness 2
  same : Compatible x y

def compare (x y : TlsUse.Image) (ref file : ByteArray) (h : TlsUse.link x = .ok ref) :
    Except String (Consumers x y ref file) := do
  let l ← inspect x ref
  let r ← inspect y file
  if same : Compatible x y then
    return ⟨h,l,r,← run l witness 2,← run r witness 2,same⟩
  throw "different TLS bindings or provider templates"

variable {x y : TlsUse.Image} {b ref file : ByteArray} {u : TlsUse.Use}
  {s : Scan x b} {w : Binding} {m : Library}

def Winner (x : TlsUse.Image) (u : TlsUse.Use) (w : Binding) (m : Library) :=
  lookup x.modules u.slot.name = some w ∧ m ∈ x.modules ∧
  m.id = w.id ∧ m.delta = w.delta ∧
  (∃ d ∈ m.defs, d.name = u.slot.name ∧ d.value = w.value) ∧
  w.value < 2^64 ∧ w.value < (template m.file m.segment).length

theorem winner (ok : Supplied x) (found : lookup x.modules u.slot.name = some w) :
    ∃ m, Winner x u w m := by
  obtain ⟨m,mem,d,sym,name,id,delta,value⟩ := (selected found).2.2
  obtain ⟨_,fit,valid⟩ := ok.2 m mem
  have live := valid d sym
  have byte := template_exact m.file m.segment d.value live
  have lt := (List.getElem?_eq_some_iff.mp byte).choose
  exact ⟨m,found,mem,id,delta,⟨d,sym,name,value⟩,value ▸ Nat.lt_trans live fit,value ▸ lt⟩

/-- Interpret an actual operand through the installed runtime cells.
A linker may have lowered the requested GD or descriptor sequence to IE. -/
def Reaches (s : Scan x b) (u : TlsUse.Use) (m : Library) (off : Nat) :=
  ∃ a, (u,a) ∈ s.hits ∧ Caller x s.obj s.rows u a.pc = true ∧ a.Installed s.obj s.rows u ∧
    ∀ {cfg : Config} {helper : Nat} (t : Run s cfg helper) (history : List Call)
      (bias tp : Nat) (bs : List Block),
      layout bs → m.block tp ∈ bs →
      a.execute u (t.mem history) bias bs tp cfg.descriptor = some ((m.block tp).base+off)

theorem Winner.reaches (h : Winner x u w m) (scan : Scan x b) (live : u ∈ x.sites) :
    Reaches scan u m w.value := by
  obtain ⟨a,hit,body,access⟩ := caller scan live
  obtain ⟨found,_,id,delta,_,small,inside⟩ := h
  refine ⟨a,hit,body,access,?_⟩
  intro cfg helper t history bias tp bs ok member
  rw [delivered t access found]
  have off : dtpoff w.value 0 = w.value := Nat.mod_eq_of_lt small
  obtain ⟨gd,ie,desc⟩ := addresses ok member cfg.descriptor w.value 0 (by rwa [off])
  rw [off] at gd ie desc
  unfold TlsUse.address
  rw [← id,← delta]
  cases a.model u
  · simpa only [off,dtpmod,Module.block] using gd
  · exact congrArg some ie
  · exact desc

/-- The provider, its entire initial contents and the byte reached
within it agree at each use. The thread pointers, biases, resolver
addresses, loader writes and prior lazy calls may all differ. -/
theorem Consumers.access (c : Consumers x y ref file) (used : u ∈ x.sites) :
    ∃ w m n, Winner x u w m ∧ Winner y u w n ∧ Related m n ∧
      Reaches c.left u m w.value ∧ Reaches c.right u n w.value := by
  obtain ⟨l,r,sites,_,bindings,related⟩ := c.same
  obtain ⟨someW,same⟩ := bindings u used
  obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp someW
  obtain ⟨m,one⟩ := winner (u := u) l found
  obtain ⟨n,two⟩ := winner (u := u) r (same.symm.trans found)
  exact ⟨w,m,n,one,two,related m one.2.1 n two.2.1 (one.2.2.1.trans two.2.2.1.symm),
    one.reaches c.left used,two.reaches c.right (sites ▸ used)⟩

end LinkHistoryTls
