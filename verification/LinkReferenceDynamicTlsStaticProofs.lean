import LinkReferenceDynamicTlsRuntimeProofs

/-! Read a private IE word or the pair of words in a descriptor. Its
module is selected by ID, even if a preloaded object exports the same
name. DTP-relative operands remain in the caller's code. -/
namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record Config Call word)
open Relr.Dynamic.Tls (Block Module dtpoff tpoff layout)
open Relr.Store (File read)
open TlsUse (Image requests)
open TlsUse.Runtime (lower readAddress Trace fetched descriptor)

variable {x : Image} {b : ByteArray} {u : StaticAccess} {cfg : Config}
  {c : TlsUse.Certificate x b}

theorem staticInstalled (c : TlsUse.Certificate x b) (hu : u ∈ x.staticSites) :
    u.Installed x c.obj b :=
  (c.staticTls (List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hu))).2.2 u hu

theorem staticRow (hu : u ∈ x.staticSites) (slot : u.direct = false) :
    u.row x ∈ requests x := by
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  have member : u.key ∈ TlsUse.staticKeys x.staticSites :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp [slot]⟩,rfl⟩)
  simp only [TlsUse.staticRows,List.map_map,List.mem_map,Function.comp_apply]
  exact ⟨u.key,member,rfl⟩

private theorem found {ms : List Module} {m : Module}
    (unique : (ms.map (·.id)).Nodup) (live : m ∈ ms) :
    ms.find? (·.id == m.id) = some m := by
  induction ms with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp live with rfl | ht
    · simp
    have ne : (y.id == m.id) = false := beq_eq_false_iff_ne.mpr fun eq =>
      miss (List.mem_map.mpr ⟨m,ht,eq.symm⟩)
    simp only [List.find?_cons,ne]
    exact ih nd ht

def StaticKey.model (k : StaticKey) : TlsUse.Model :=
  if k.form == .ie then .ie else .desc

theorem staticWords {ms : List Module} {o : Relr.Dynamic.Mixed.Image} {rs : List Record}
    {cs : List Relr.Dynamic.Runtime.Cell} {other : Record → Relr.Dynamic.Runtime.Action}
    {m : Module} (compiled : rs.mapM (lower ms o cfg m.id other) = .ok cs)
    (safe : Relr.Dynamic.Runtime.valid cs) (src : File) (history : List Call)
    (unique : (ms.map (·.id)).Nodup) (member : m ∈ ms)
    {q v : Nat} {k : StaticKey} {plt : Bool} (row : Record.mk q k.kind 0 v plt ∈ rs)
    (bound : cfg.descriptor < 2^64) {bs : List Block} {w : Block}
    (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs) (delta : m.delta = w.delta) (inside : v < w.init.length) :
    readAddress k.model (Relr.Dynamic.Runtime.loaded src cs history) q bs w.tp cfg.descriptor =
      some (w.base+v) := by
  have fit : v < 2^64 := by
    simp only [Relr.Dynamic.Tls.layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨_,_,_,_,_⟩ := (ok.2 w live).1
    omega
  have off : dtpoff 0 v = v := by simp [dtpoff,Nat.mod_eq_of_lt fit]
  have ⟨_,ie,desc⟩ := Relr.Dynamic.Tls.addresses ok live cfg.descriptor 0 v (by rwa [off])
  rw [off] at ie desc
  obtain ⟨cell,hc,eq⟩ := LinkObjects.read_all compiled _ row
  let r := Record.mk q k.kind 0 v plt
  let data := Relr.Dynamic.Runtime.Group.encoding cfg w r 0
  have step : lower ms o cfg m.id other r = .ok ⟨q,.data data⟩ := by
    by_cases h : k.form == .ie <;>
      simp [lower,r,StaticKey.kind,h,found unique member,data,Relr.Dynamic.Runtime.Group.encoding,tpoff,delta] <;> rfl
  rw [step] at eq
  cases eq
  have stored := Relr.Dynamic.Runtime.effect safe src history _ hc
  change read (Relr.Dynamic.Runtime.loaded src cs history) q data.length = data at stored
  have small : tpoff w 0 v < 2^64 := Nat.mod_lt _ (by decide)
  by_cases h : k.form == .ie
  · simp [data,Relr.Dynamic.Runtime.Group.encoding,r,StaticKey.kind,h] at stored
    simp only [StaticKey.model,h,ite_true,readAddress,fetched stored small,ie]
  · simp [data,Relr.Dynamic.Runtime.Group.encoding,r,StaticKey.kind,h] at stored
    simp only [StaticKey.model,h,readAddress,descriptor stored bound small]
    exact desc

def StaticAccess.execute (u : StaticAccess) (mem : File) (pc bias : Nat)
    (bs : List Block) (tp resolver : Nat) (base : Option Nat := none) :=
  let v := peek 4 mem pc
  if u.direct then base.map (·+v)
  else readAddress u.key.model mem (rip (bias+(pc+4)) v - bias) bs tp resolver

theorem staticRead (t : Trace c cfg) (calls : List Call) (bias : Nat) (hu : u ∈ x.staticSites)
    {bs : List Block} {tp : Nat} (ok : Relr.Dynamic.Tls.layout bs)
    (live : (TlsUse.Public.self b c.obj t.own t.delta).block tp ∈ bs)
    (base : Option Nat) (ready : u.direct = true → base = some (tp-t.delta)) :
    u.execute (t.mem calls) (addr x.layout.spots ".text"+u.field) bias bs tp cfg.descriptor base =
      some (tp-t.delta+u.offset x.layout.spots) := by
  obtain ⟨inside,_,safe,op⟩ := staticInstalled c hu
  have field : peek 4 (t.mem calls) (addr x.layout.spots ".text"+u.field) =
      number b (addr x.layout.spots ".text"+u.field) 4 :=
    congrArg Relr.value (TlsUse.unchanged c t.schedule calls safe)
  cases mode : u.direct <;> simp only [StaticAccess.execute,mode,field,Bool.false_eq_true,↓reduceIte] at op ⊢
  · obtain ⟨_,_,_,fit,disp,_⟩ := op
    rw [disp,displacement fit bias,Nat.add_sub_cancel_left]
    have active := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hu)
    let m := TlsUse.Public.self b c.obj t.own t.delta
    have placed : m ∈ t.scope := by
      rw [t.ordered,TlsUse.Runtime.modules]
      simp [active,m]
    have length : (m.block tp).init.length = (segment c.obj).memsz := by
      have image := (c.staticTls active).1
      exact Relr.Dynamic.Tls.template_size image.2.2.2.2.2.2.2.1
    apply staticWords (m := m) t.compiled t.safe (TlsUse.initial c) calls t.verified.1 placed
      (staticRow hu mode) t.bound.2 ok live rfl
    rwa [length]
  · rw [ready mode,op.1]
    rfl

theorem staticByte (c : TlsUse.Certificate x b) (hu : u ∈ x.staticSites)
    (target : u.key.target.isSome) {bs : List Block} {w : Block}
    (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs)
    (init : w.init = Relr.Dynamic.Tls.template b (segment c.obj)) :
    let p := w.base+u.offset x.layout.spots
    Libc.Isolated bs w p ∧
      ∀ f : File, Relr.Dynamic.Tls.initialMemory f bs p = u.initial := by
  obtain ⟨inside,value,_⟩ := staticInstalled c hu
  rw [ite_eq_left target] at value
  have byte : w.init[u.offset x.layout.spots]? = some u.initial := by
    rw [init,Relr.Dynamic.Tls.template_exact b _ _ inside,value]
  refine ⟨Libc.isolated_at ok live (List.getElem?_eq_some_iff.mp byte).1,?_⟩
  intro f
  rw [← Relr.Dynamic.Tls.initialized ok live f] at byte
  obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp byte
  rw [Relr.Store.read_at] at value
  exact value

end LinkReference.Dynamic.TlsLocal
