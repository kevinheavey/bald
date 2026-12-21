import LinkReferenceDynamicTlsConsumerProofs

/-! Physical reads at untouched sites under any compatible mixture
of ordinary and TLS writes, including 16-byte descriptors. -/
namespace LinkReference.Dynamic
open Relr.Elf

namespace TlsUse

theorem source {x : Image} {b : ByteArray} (c : Certificate x b) :
    c.obj.src = x.job.root b := by
  have h := c.decoded
  unfold Relr.Dynamic.Mixed.image at h
  obtain ⟨_,_,h⟩ := LinkObjects.bind_read h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := LinkObjects.bind_read h
  repeat' first | contradiction | split at h
  all_goals exact congrArg Relr.Dynamic.Mixed.Image.src (Except.ok.inj h).symm

/-- The relocation schedule is object-relative. It can choose any
ordering of the physical sites and must respect their widths. -/
def Schedule (x : Image) (cs : List Relr.Dynamic.Runtime.Cell) :=
  (cs.map fun c => (c.site,c.size)).Perm
    ((requests x).map fun r => (r.offset,width r))

def initial {x : Image} {b : ByteArray} (c : Certificate x b) :=
  Relr.Dynamic.memory c.obj.src c.obj.dir

theorem unchanged {x : Image} {b : ByteArray} {cs : List Relr.Dynamic.Runtime.Cell}
    (c : Certificate x b) (plan : TlsUse.Schedule x cs)
    (calls : List Relr.Dynamic.Runtime.Call) {p n : Nat} (ok : Safe x c.obj b.size p n) :
    Relr.Store.read (Relr.Dynamic.Runtime.loaded (TlsUse.initial c) cs calls) p n =
      Relr.Store.read (bytes b) p n := by
  have src : c.obj.src.bytes = b := by rw [TlsUse.source c]; rfl
  have loads := (Relr.Dynamic.header_sound c.obj.directory).loads
  rw [src] at loads
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have byte := (Relr.Mapping.loaded_range loads ok.1 (bytes b) i lt).2
  rw [Relr.Dynamic.Runtime.preserved]
  · simp [TlsUse.initial,Relr.Dynamic.memory,src,byte]
  intro cell hc
  obtain ⟨r,hr,e⟩ := List.mem_map.mp (plan.mem_iff.mp (List.mem_map_of_mem hc))
  have away := ok.2 r hr
  simp only [Prod.mk.injEq] at e
  omega

end TlsUse
end LinkReference.Dynamic
