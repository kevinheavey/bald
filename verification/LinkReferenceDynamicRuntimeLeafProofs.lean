import LinkReferenceDynamicRuntimeLeaf
import LinkReferenceDynamicLibcTlsProofs

/-! No caller is needed to compare two storage modules. Reassign IDs
and static distances independently. Every exported object has the
same module offset, initial bytes and per-thread isolation. -/
namespace LinkReference.Dynamic.RuntimeCompare.Leaf
open Relr.Dynamic.Tls (Module Block lookup initialMemory)
open Relr.Dynamic.Mixed (Image)

variable {j : Job} {b : ByteArray} {e : Export} {m : Module} {o : Image}
  {k : Nat} {v : Template}

theorem reassign (h : Exported m o e k) (id delta : Nat) :
    lookup [{m with id,delta}] e.name = some ⟨e.name,id,delta,k⟩ := by
  have hit := h.1
  simp [lookup,Relr.Dynamic.Tls.exports,List.find?_map,Function.comp_def] at hit ⊢
  exact hit

def Observed (m : Module) (o : Image) (v : Template) (e : Export) (off : Nat) :=
  m.align = v.align ∧ Exported m o e off ∧
  ∀ (id delta tp : Nat) (xs : List Block),
    let w := ({m with id,delta} : Module).block tp
    Relr.Dynamic.Tls.layout xs → w ∈ xs →
    lookup [{m with id,delta}] e.name = some ⟨e.name,id,delta,off⟩ ∧
    ∀ i, i < e.size → Libc.Isolated xs w (w.base+(off+i)) ∧
      ∀ f, v.init[off+i]? = some (initialMemory f xs (w.base+(off+i)))

theorem observe (h : Exported m o e k) (extent : Extent m v) (bound : k+e.size ≤ v.size) :
    Observed m o v e k := by
  obtain ⟨files,size,align,data,len,fit⟩ := extent
  refine ⟨align,h,?_⟩
  intro id delta tp xs w layout live
  have init : w.init = v.init := by
    dsimp only [w,Module.block,Relr.Dynamic.Tls.template,Template.init]
    rw [data,files,size]
  have length : w.init.length = v.size := by
    rw [init,Template.init,List.length_append,List.length_replicate,← len]
    omega
  refine ⟨reassign h id delta,?_⟩
  intro i hi
  have lt : k+i < w.init.length := by omega
  refine ⟨Libc.isolated_at layout live lt,?_⟩
  intro f
  rw [← init,← Relr.Dynamic.Tls.initialized layout live f]
  simp [Relr.Store.read,lt]

theorem equivalent (p : Comparison j b) (member : e ∈ j.exports) :
    ∃ off, off+e.size ≤ p.block.size ∧
      Observed p.left.mod p.left.obj p.block e off ∧
      Observed p.right.mod p.right.obj p.block e off := by
  obtain ⟨_,_,d,_,_,bound,l,r⟩ := p.same e member
  exact ⟨d.value,bound,observe l p.first bound,observe r p.second bound⟩

end LinkReference.Dynamic.RuntimeCompare.Leaf
