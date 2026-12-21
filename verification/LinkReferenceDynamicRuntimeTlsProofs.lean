import LinkReferenceDynamicRuntimeTls
import LinkReferenceDynamicRuntimeOffsetProofs

/-! Relate the independently decoded sites, first in coordinates
relative to TP and then in the actual per-thread storage. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Dynamic.Tls (Block initialMemory)
open Relr.Dynamic.Runtime (Call)
open ExecTls (Use)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {v : Template} {ref : Bool}

theorem imageBytes (h : v.Installed s.obj s.rows) (nonempty : 0 < v.size) :
    Relr.Dynamic.Tls.template b (TlsLocal.segment s.obj) = v.init ∧
    (TlsLocal.segment s.obj).memsz = v.size ∧
    (TlsLocal.segment s.obj).filesz = v.filesz ∧
    number b (TlsUse.Public.header b s.obj+48) 8 = v.align := by
  have file : s.obj.src.bytes = b := by rw [source s]; rfl
  simp only [Template.Installed,show v.size ≠ 0 by omega,ite_false,file] at h
  obtain ⟨_,len,size,align,_,_,_,_,data⟩ := h
  exact ⟨by rw [Relr.Dynamic.Tls.template,data,len,size]; rfl,size,len,align⟩

/-- All initialized bytes and the entire zero-fill suffix agree. -/
theorem sameTemplate (p : LocalPair x b) (nonempty : 0 < p.block.value.size) :
    Relr.Dynamic.Tls.template p.reference (TlsLocal.segment p.left.obj) =
      Relr.Dynamic.Tls.template b (TlsLocal.segment p.right.obj) :=
  (imageBytes (s := p.left) p.block.reference nonempty).1.trans
    (imageBytes (s := p.right) p.block.other nonempty).1.symm

def Site.displacement (a : Site) (u : Use) (mem : Relr.Store.File) (bias shift : Nat) :=
  a.op.eval mem bias - if isDtp u then (shift : Int) else 0

theorem observed (c : Locals s v ref) (t : Load s v) (calls : List Call) (bias : Nat)
    {u : Use} {a : Site} (hit : (u,a) ∈ c.hits) (var : isModule u = false) :
    0 ≤ withinPart x u ∧ withinPart x u < v.size ∧
    a.displacement u (t.mem calls) bias c.shift = withinPart x u - v.delta := by
  obtain ⟨_,_,_,_,range,_⟩ := c.checked _ hit
  refine ⟨(range var).1,(range var).2,?_⟩
  rw [Site.displacement,(evaluated c t calls bias hit).2.2]
  simp [desired,var]

/-- The two histories, load biases, GOT locations, and LD sequences
can differ. The offset seen by the calling thread is the same. -/
theorem sameOffset (p : LocalPair x b) {u : Use} (mem : u ∈ x.tls)
    (var : isModule u = false) (l : Load p.left p.block.value) (r : Load p.right p.block.value)
    (lc rc : List Call) (lb rb : Nat) :
    ∃ a z, (u,a) ∈ p.first.hits ∧ (u,z) ∈ p.second.hits ∧
      a.displacement u (l.mem lc) lb p.first.shift = z.displacement u (r.mem rc) rb p.second.shift ∧
      z.displacement u (r.mem rc) rb p.second.shift = withinPart x u - p.block.value.delta := by
  obtain ⟨a,ha,_⟩ := access p.first mem
  obtain ⟨z,hz,_⟩ := access p.second mem
  have left := (observed p.first l lc lb ha var).2.2
  have right := (observed p.second r rc rb hz var).2.2
  exact ⟨a,z,ha,hz,left.trans right.symm,right⟩

theorem initialized (c : Locals s v ref) (h : v.Installed s.obj s.rows)
    (t : Load s v) (calls : List Call) (bias : Nat) {u : Use} {a : Site}
    (hit : (u,a) ∈ c.hits) (var : isModule u = false)
    {bs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs)
    (delta : w.delta = v.delta) (init : w.init = Relr.Dynamic.Tls.template b (TlsLocal.segment s.obj))
    (f : Relr.Store.File) :
    let k := (withinPart x u).toNat
    let addr := (w.tp : Int) + a.displacement u (t.mem calls) bias c.shift
    addr = (w.base+k : Nat) ∧ Libc.Isolated bs w addr.toNat ∧
      v.init[k]? = some (initialMemory f bs addr.toNat) := by
  obtain ⟨lo,hi,disp⟩ := observed c t calls bias hit var
  obtain ⟨data,size,len,_⟩ := imageBytes (s := s) h (by omega)
  have fit : (TlsLocal.segment s.obj).filesz ≤ (TlsLocal.segment s.obj).memsz := by
    simp only [Template.Installed,show v.size ≠ 0 by omega,ite_false] at h
    exact h.2.2.2.2.1
  have bound : (withinPart x u).toNat < w.init.length := by
    rw [init,Relr.Dynamic.Tls.template_size fit,size]
    omega
  have valid := ok
  simp only [Relr.Dynamic.Tls.layout,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  have tp := (valid.2 w live).1.2.2.2.1
  intro k addr
  have eq : addr = (w.base+k : Nat) := by
    unfold addr k Block.base
    rw [disp]
    omega
  rw [eq,Int.toNat_natCast]
  refine ⟨rfl,Libc.isolated_at ok live bound,?_⟩
  have values := init.trans data
  rw [← values,← Relr.Dynamic.Tls.initialized ok live f]
  simp [Relr.Store.read,show k < w.init.length from bound]

end LinkReference.Dynamic.RuntimeCompare
