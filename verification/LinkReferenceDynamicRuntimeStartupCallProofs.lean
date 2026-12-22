import LinkReferenceDynamicRuntimeFragmentProofs

/-! The logical request at an input field determines either a direct
local entry or the dynamic binding reached through the PLT. Locations
and symbol indices can change at each link and load. -/
namespace LinkReference.Dynamic.RuntimeCompare.Startup
open Relr.Elf Relr.Store
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {ref : Bool} {tag f i : Nat}

def Via (s : Scan x b) (m : File) (bias f i : Nat) :=
  ∃ slot, follow m bias f false = bias+slot ∧
    (Record.mk slot 7 i 0 true ∈ s.rows ∨ Record.mk slot 6 i 0 false ∈ s.rows)

def Delivery (s : Scan x b) (ref : Bool) (m : File) (bias f : Nat) : Request → Prop
  | .relative l =>
    ∃ q, q.label = l ∧ Caller s ref q ∧ rip (bias+(f+4)) (peek 4 m f) = bias+q.address
  | .imported a => ∃ i, Imported s.obj i a ∧ Via s m bias f i
  | .symbolic l e =>
    ∃ q, q.label = l ∧ Caller s ref q ∧
      ∃ i, Exported s.obj e q.address i ∧ Via s m bias f i

def Invokes (s : Scan x b) (ref : Bool) (f : Nat) (a : Request) :=
  ∀ (t : Schedule s) (calls : List Call) (bias : Nat),
    (t.mem calls) (f-1) = 0xe8 ∧ Delivery s ref (t.mem calls) bias f a

theorem invokes {a : Request} (ok : Crt.Checked (Crt.view s) tag)
    (mem : f ∈ fields s tag) (transfer : Transfer s ref f a) : Invokes s ref f a := by
  obtain ⟨p,_,_,ends,_,_,code,_,_,_,each⟩ := Crt.fromTag ok mem
  obtain ⟨lo,hi,op⟩ := each f mem
  have start : p < f := by
    unfold Crt.first Crt.skip at lo
    split at lo <;> omega
  have stable := code.2.2.2.2
  intro t calls bias
  constructor
  · have kept := preserved t calls stable (q := f-1) (k := 1) (by omega) (by omega)
    exact (List.cons.inj (show [t.mem calls (f-1)] = [initial s.obj (f-1)] from kept)).1.trans op
  cases a with
  | relative l =>
    obtain ⟨q,_,label,caller,target⟩ := transfer
    exact ⟨q,label,caller,relative t calls bias stable (Nat.le_of_lt start) (by omega) target⟩
  | imported a =>
    obtain ⟨r,_,_,imp,link⟩ := transfer
    exact ⟨r.index,imp,r.offset,branch t calls bias link⟩
  | symbolic l e =>
    obtain ⟨q,_,label,caller,r,_,_,exp,link⟩ := transfer
    exact ⟨q,label,caller,r.index,exp,r.offset,branch t calls bias link⟩

/-- There are no extra calls on either side. Each original field has
the same ordinal and the same local, imported or interposable request. -/
theorem sameCalls (a : Pair x b) (kind : tag = 12 ∨ tag = 13) :
    (fields a.left tag).length = (planned x tag).length ∧
    (fields a.right tag).length = (planned x tag).length ∧
    ∀ i f : Nat, (planned x tag)[i]? = some f → ∃ g r,
      (fields a.left tag)[i]? = some (x.text+f) ∧ (fields a.right tag)[i]? = some g ∧
      request x f = some r ∧ Invokes a.left true (x.text+f) r ∧ Invokes a.right false g r := by
  have ok : DirectCalls a.left a.right tag := by
    rcases kind with rfl | rfl
    · exact a.callbacks.1
    · exact a.callbacks.2.1
  obtain ⟨_,hl,hr,left,right,each⟩ := ok
  refine ⟨by rw [left,List.length_map],right,fun i f row => ?_⟩
  have pos : (fields a.left tag)[i]? = some (x.text+f) := by simp [left,row]
  obtain ⟨g,hg,r,req,l,t⟩ := each (i,f) (List.mk_mem_indexed_iff_getElem?.mpr row)
  exact ⟨g,r,pos,hg,req,invokes hl (List.mem_iff_getElem?.mpr ⟨i,pos⟩) l,
    invokes hr (List.mem_iff_getElem?.mpr ⟨i,hg⟩) t⟩

end LinkReference.Dynamic.RuntimeCompare.Startup
