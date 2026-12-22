import LinkReferenceDynamicRuntimeBindings

/-! The two hash searches select the same application definition.
For ordinary objects, every byte, including any zero-filled suffix,
survives the physical loader writes in its own provider. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application
open Relr.Elf Relr.Mapping Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Call Record)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {pair : Pair x b}
  {libs : List Image} {o : Image} {a n k i : Nat} {w : Row} {r : Request}

def Placed (o : Image) (cs : List Runtime.Cell) :=
  ∃ rs, Runtime.records o = .ok rs ∧
    (cs.map fun c => (c.site,c.size)).Perm (rs.map fun q => (q.offset,width o q))

theorem unchanged (h : Plain o a n k) {cs : List Runtime.Cell} (t : Placed o cs)
    (calls : List Call) (hi : i < n) :
    Runtime.loaded (initial o) cs calls (a+i) = initial o (a+i) := by
  obtain ⟨_,_,_,_,_,rs,found,stable⟩ := h
  obtain ⟨rows,decoded,perm⟩ := t
  simp [decoded,Except.toOption] at found
  subst rs
  apply Runtime.preserved
  intro c hc
  have site := List.mem_map_of_mem (f := fun c : Runtime.Cell => (c.site,c.size)) hc
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp (perm.mem_iff.mp site)
  have away := stable q hq
  simp only [Prod.mk.injEq] at eq
  omega

theorem zero (h : Plain o a n k) (hi : i < n) (tail : k ≤ i) : initial o (a+i) = 0 := by
  obtain ⟨_,_,layout,_,outside,_⟩ := h
  have miss : offsetOf o.dir.ss (a+i) = none := by
    apply offsetOf_none.mpr
    intro h hh inside
    simp only [hit,decide_eq_true_eq,Nat.lt_min] at inside
    have endFile := outside h hh inside.1
    omega
  rw [initial,memory,loaded_default layout,miss]
  rfl

theorem sameBytes {l m : Image} {p q : Nat} (h : SameData l m p q n)
    {cs ds : List Runtime.Cell} (t : Placed l cs) (u : Placed m ds) (xs ys : List Call) (hi : i < n) :
    Runtime.loaded (initial l) cs xs (p+i) = Runtime.loaded (initial m) ds ys (q+i) := by
  obtain ⟨_,left,right,eq⟩ := h
  rw [unchanged left t xs hi,unchanged right u ys hi]
  by_cases pre : i < max (backing l p n) (backing m q n)
  · simpa [Relr.Store.read,pre] using congrArg (·[i]?) eq
  · exact (zero left hi (by omega)).trans (zero right hi (by omega)).symm

def Chosen (s : Scan x b) (libs : List Image) (r : Request) (w : Row) :=
  let es := scope s.obj libs r
  w ∈ es ∧ Copies.key w = r.decl ∧
  ∃ d, Runtime.atIndex s.obj (index s.obj r.decl) = some d ∧
    Declared x s.obj s.rows r d ∧ Writes s.obj libs s.rows r d w ∧
    Selected (es.map Runtime.Entry.sym) d.sym w.sym

theorem chosen (hw : w ∈ scope s.obj libs r) (h : Bound s libs r w) : Chosen s libs r w := by
  obtain ⟨d,hd,decl,writes,hit,owner,_⟩ := h
  exact ⟨hw,owner,d,by simpa using hd,decl,writes,(selected_iff ..).mp hit⟩

theorem sameLookup (p : Agreement pair) (h : r ∈ requests x) :
    ∃ l t, Chosen pair.left p.left.libs r l ∧ Chosen pair.right p.right.libs r t ∧
      (r.decl.kind = 1 → Value p.left.libs p.right.libs l t) := by
  obtain ⟨l,hl,ok,t,ht,valid,data⟩ := p.same r h
  exact ⟨l,t,chosen hl ok,chosen ht valid,data⟩

def Copied (s : Scan x b) (libs : List Image) (c : CopySlot) (w : Row) :=
  let i := index s.obj c.source
  Chosen s libs ⟨c.source,some c⟩ w ∧ w.size = c.size ∧
  ∃ d, Runtime.atIndex s.obj i = some d ∧ d.size = c.size ∧
    Copies.Reservation s.obj d.sym.addr c.size ∧
    Record.mk d.sym.addr 5 i 0 false ∈ s.rows ∧
    Selected ((Runtime.entries (s.obj::libs)).map Runtime.Entry.sym) w.sym d.sym ∧
    ∃ lib ∈ libs, lib.dir.soname = w.sym.owner ∧ 0 < copyAlign lib w ∧
      d.sym.addr % copyAlign lib w = 0

theorem copied {c : CopySlot} (hw : w ∈ scope s.obj libs ⟨c.source,some c⟩)
    (h : Bound s libs ⟨c.source,some c⟩ w) : Copied s libs c w := by
  refine ⟨chosen hw h,?_⟩
  obtain ⟨d,hd,decl,_,sel⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,size,_,_,reserved,record⟩ := decl
  obtain ⟨_,_,_,_,_,extent,_,_,alignment,back,_⟩ := sel
  exact ⟨extent,d,by simpa using hd,size,reserved,record,(selected_iff ..).mp back,alignment⟩

theorem sameCopy (p : Agreement pair) {c : CopySlot} (h : c ∈ x.job.copies) :
    ∃ l t, Copied pair.left p.left.libs c l ∧ Copied pair.right p.right.libs c t ∧
      Value p.left.libs p.right.libs l t := by
  have req : Request.mk c.source (some c) ∈ requests x :=
    List.mem_append_right _ (List.mem_map_of_mem (f := fun c => Request.mk c.source (some c)) h)
  obtain ⟨l,hl,ok,t,ht,valid,data⟩ := p.same _ req
  have kind : c.source.kind = 1 := by
    obtain ⟨_,_,decl,_⟩ := ok
    exact decl.2.2.2.2.2.2.2.2.2.1
  exact ⟨l,t,copied hl ok,copied ht valid,data kind⟩

end LinkReference.Dynamic.RuntimeCompare.Application
