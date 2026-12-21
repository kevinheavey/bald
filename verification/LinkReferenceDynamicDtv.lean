import LinkReferenceDynamicTlsConsumerProofs
import DynDtvRuntime

/-! Connect two instructions in a linked DSO to a dynamically allocated
thread block. The loader chooses the module ID, generation, resolver and
argument address independently of the linker's placement witness. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Dynamic Relr.Elf
open Relr.Dynamic.PltX86 (rip)

/-- The DTV decoder puts the GD pair and the dynamic descriptor for
one symbol in consecutive 16-byte slots. Check both input uses against
those slots, including the name and access model. -/
def Located (x : Image) (slot : Slot) (site : Nat) :=
  ∃ u ∈ x.sites, u.slot = slot ∧ target x.layout.spots x.sites u.slot (first x.job) = site

def Paired (x : Image) (g : Dtv.Group) :=
  g.addend = 0 ∧ Located x ⟨g.ref.name,.gd⟩ g.site ∧ Located x ⟨g.ref.name,.desc⟩ (g.site+16)

instance (x : Image) (g : Dtv.Group) : Decidable (Paired x g) := by
  unfold Paired Located
  infer_instance

def Reaches (x : Image) (b : ByteArray) (bias : Nat) (slot : Slot) (site : Nat) :=
  ∃ u ∈ x.sites, u.slot = slot ∧
    rip (bias+(field x.layout.spots u+4)) (number b (field x.layout.spots u) 4) = site

variable {x : Image} {b : ByteArray} {g : Dtv.Group}

private theorem reaches (c : Certificate x b) {slot : Slot} {site : Nat}
    (atSlot : Located x slot site) (bias : Nat) : Reaches x b bias slot (bias+site) := by
  obtain ⟨u,hu,rfl,rfl⟩ := atSlot
  exact ⟨u,hu,rfl,(access c hu bias).1⟩

/-- Either call reads the selected module's current generation. The
two physical RIP displacements reach the GD pair and the descriptor
whose runtime words service this demand. This covers a first allocation
and a hit on a previously populated DTV slot. -/
theorem dynamicAddress (c : Certificate x b)
    {m : Tls.Module} (only : x.modules = [m]) {pos : Nat}
    (decoded : Dtv.decode b c.obj.raw m.defs pos = some g) (paired : Paired x g)
    {bias id entry arg gen : Nat} {cs : List Runtime.Cell} {f : Relr.Store.File}
    {w v : Dtv.World} (safe : Runtime.valid cs)
    (included : (Dtv.RuntimePlan.lower g bias id entry arg gen).cells ⊆ cs)
    (fit : (Dtv.RuntimePlan.lower g bias id entry arg gen).bounded)
    (history : List Runtime.Call) (ok : Dtv.Reachable w)
    (live : w.live id = some ⟨gen,m.align,Relr.Dynamic.Tls.template m.file m.segment⟩)
    (e : Dtv.RuntimePlan.Demand) (width : e.tp < 2^64)
    (step : (Dtv.RuntimePlan.lower g bias id entry arg gen).service
      (Runtime.loaded f cs history) w e = some v) :
    let p := Dtv.RuntimePlan.lower g bias id entry arg gen
    let off := Tls.dtpoff g.sym.value 0
    p.Published (Runtime.loaded f cs history) ∧
    (∃ lib ∈ x.modules, g.sym ∈ lib.defs) ∧
    Reaches x b bias ⟨g.sym.name,.gd⟩ p.site ∧
    Reaches x b bias ⟨g.sym.name,.desc⟩ (p.site+16) ∧
    ∃ block, Dtv.visible v e.tp id = some block ∧ block.generation = gen ∧
      off < block.data.length ∧ Dtv.gd block off = block.base+off ∧
      Dtv.desc block e.tp off = block.base+off := by
  obtain ⟨mem,name,_⟩ := Dtv.decoded decoded
  obtain ⟨zero,gd,desc⟩ := paired
  refine ⟨Dtv.RuntimePlan.physical safe included fit f history,
    ⟨m,by rw [only]; exact List.mem_cons_self,mem⟩,?_,?_,?_⟩
  · rw [name]
    exact reaches c gd bias
  · rw [name]
    simpa only [Dtv.RuntimePlan.lower,Nat.add_assoc] using reaches c desc bias
  · have call := Dtv.RuntimePlan.resolved_call safe included fit history ok live rfl e width step
    simpa only [Dtv.RuntimePlan.lower,Dtv.Group.off,zero] using call

/-- A missing slot includes an unsynchronized slot from a prior
incarnation of this module ID. A valid first demand succeeds and
observes the byte in the current PT_TLS, even for a recycled address. -/
theorem firstDynamic (c : Certificate x b)
    {m : Tls.Module} (only : x.modules = [m]) {pos : Nat}
    (decoded : Dtv.decode b c.obj.raw m.defs pos = some g) (paired : Paired x g)
    (extent : m.segment.filesz ≤ m.segment.memsz)
    (defs : ∀ s ∈ m.defs, s.value < m.segment.memsz)
    {bias id entry arg gen : Nat} {cs : List Runtime.Cell} (f : Relr.Store.File)
    {w : Dtv.World} (safe : Runtime.valid cs)
    (included : (Dtv.RuntimePlan.lower g bias id entry arg gen).cells ⊆ cs)
    (fit : (Dtv.RuntimePlan.lower g bias id entry arg gen).bounded)
    (history : List Runtime.Call) (ok : Dtv.Reachable w)
    (live : w.live id = some ⟨gen,m.align,Relr.Dynamic.Tls.template m.file m.segment⟩)
    (e : Dtv.RuntimePlan.Demand) (width : e.tp < 2^64)
    (miss : Dtv.visible w e.tp id = none)
    (place : Dtv.fits ⟨gen,m.align,Relr.Dynamic.Tls.template m.file m.segment⟩ e.base) :
    let p := Dtv.RuntimePlan.lower g bias id entry arg gen
    let off := g.sym.value
    Reaches x b bias ⟨g.sym.name,.gd⟩ p.site ∧
    Reaches x b bias ⟨g.sym.name,.desc⟩ (p.site+16) ∧
    ∃ v block, p.service (Runtime.loaded f cs history) w e = some v ∧
      Dtv.visible v e.tp id = some block ∧
      Dtv.gd block off = e.base+off ∧ Dtv.desc block e.tp off = e.base+off ∧
      block.data[off]? = some (if off < m.segment.filesz then
        bytes m.file (m.segment.offset+off) else 0) := by
  let p := Dtv.RuntimePlan.lower g bias id entry arg gen
  have inside := defs g.sym (Dtv.decoded decoded).1
  have len := Tls.template_size (b := m.file) extent
  have fits : g.sym.value < 2^64 := by
    have bound : e.base + (Relr.Dynamic.Tls.template m.file m.segment).length ≤ 2^64 := place.2.2.2
    omega
  have offset : p.offset = g.sym.value := by
    simp [p,Dtv.RuntimePlan.lower,Dtv.Group.off,paired.1,Tls.dtpoff,Nat.mod_eq_of_lt fits]
  have valid : p.offset < (Relr.Dynamic.Tls.template m.file m.segment).length := by rwa [offset,len]
  have empty : p.run (Runtime.loaded f cs history) w [] = some w := rfl
  obtain ⟨v,block,step,_,_,seen,data,gd,desc⟩ := Dtv.RuntimePlan.first_use
    safe included fit history ok live rfl empty e (by simp) miss width valid place
  obtain ⟨_,_,toGD,toDesc,_⟩ := dynamicAddress c only decoded paired safe included fit
    history ok live e width step
  refine ⟨toGD,toDesc,v,block,step,seen,?_,?_,?_⟩
  · rw [← offset]; exact gd
  · rw [← offset]; exact desc
  · rw [data]
    exact Tls.template_exact _ _ _ inside

end LinkReference.Dynamic.TlsUse
