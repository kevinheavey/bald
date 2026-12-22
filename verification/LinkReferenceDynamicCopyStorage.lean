import LinkReferenceDynamicCopyProofs

/-! An old and a default version can have the same name with either
shared or separate storage. Compare the addresses of the selected
providers, then use reverse lookup and the runtime's disjoint writes. -/
namespace LinkReference.Dynamic.Copies
open Relr.Dynamic
open Relr.Dynamic.Runtime (Entry)

variable {j : Job} {main : Option Nat} {b : ByteArray} {answer : Ifunc.Returns}
  {c : Certificate j main b answer} {x y : CopySlot} {a d : Entry}

/-- Recover the provider row behind any name on a physical COPY.
The capacity can exceed the size of this particular alias. -/
structure Assignment (c : Certificate j main b answer) (x : CopySlot) (a : Entry) : Prop where
  slot : x ∈ j.copies
  row : a ∈ Runtime.entries c.group.libs
  named : key a ∈ x.source::x.aliases
  usable : eligible j.regularNames (Runtime.entries c.group.libs) a a
  extent : SourceRange c.group.libs a x.size
  fits : a.size ≤ x.size
  positive : 0 < x.size
  cell : Runtime.Cell.mk (dest j x) (.copy a.sym.addr x.size x.size) ∈ c.cells
  reverse : ∀ r ∈ Runtime.entries c.group.libs,
    eligible j.regularNames (Runtime.entries c.group.libs) a r → Included j r →
    ∃ t, search false ((Runtime.entries c.scope).map Entry.sym) r.sym = some t ∧ t.addr = dest j x

theorem assignment (c : Certificate j main b answer) (slot : x ∈ j.copies)
    {k : Import} (named : k ∈ x.source::x.aliases) :
    ∃ a, key a = k ∧ Assignment c x a := by
  obtain ⟨i,ix⟩ := List.mem_iff_getElem?.mp slot
  obtain ⟨_,_,pos,_,_,_,_,_,_,_,_,_,s,_,_,_,_,_,_,_,size,_,cell,span,all,each,bind⟩ :=
    c.slots (i,x) (List.mk_mem_indexed_iff_getElem?.mpr ix)
  obtain ⟨a,ha,rfl,ok⟩ := each k named
  have attrs := ok
  simp only [eligible,Bool.and_eq_true,beq_iff_eq] at attrs
  obtain ⟨⟨⟨⟨obj,owner⟩,addr⟩,_⟩,_⟩ := attrs
  have fits := (bind a ha named obj).1
  rw [size] at fits
  refine ⟨a,rfl,slot,ha,named,?_,?_,fits,pos,?_,?_⟩
  · simpa only [eligible,owner,addr] using ok
  · simpa only [SourceRange,owner,addr] using span
  · rw [addr]
    exact cell
  · intro r hr h inc
    have valid : eligible j.regularNames (Runtime.entries c.group.libs) s r := by
      simpa only [eligible,owner,addr] using h
    have mem := all r hr valid inc
    simp only [eligible,Bool.and_eq_true] at valid
    obtain ⟨_,t,_,_,_,_,_,_,p,_,back⟩ := bind r hr mem valid.1.1.1.1
    exact ⟨t.sym,back,p⟩

/-- An equal site forces one runtime COPY cell and one mapped provider.
Conversely the same source address requires a common reverse lookup. -/
theorem sameStorage (p : Assignment c x a) (q : Assignment c y d) :
    dest j x = dest j y ↔ a.sym.owner = d.sym.owner ∧ a.sym.addr = d.sym.addr := by
  constructor
  · intro eq
    have safe : Runtime.valid c.cells := c.group.safe
    have one := Runtime.uniqueCell (of_decide_eq_true ((Bool.and_eq_true _ _).mp safe).1) p.cell q.cell eq
    have addr : a.sym.addr = d.sym.addr := by
      simp only [Runtime.Cell.mk.injEq,Runtime.Action.copy.injEq] at one
      exact one.2.1
    obtain ⟨m,hm,ma,lo,hi⟩ := p.extent
    obtain ⟨n,hn,nd,l,h⟩ := q.extent
    have separate : Runtime.separate c.scope := c.group.separate
    simp only [Runtime.separate,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq] at separate
    have pair := (separate m (by
      simp only [Certificate.scope,Runtime.spans,List.flatMap_cons]
      exact List.mem_append_right _ hm)).2 n (by
      simp only [Certificate.scope,Runtime.spans,List.flatMap_cons]
      exact List.mem_append_right _ hn)
    have hx := p.positive
    have hy := q.positive
    have owner : m.1 = n.1 := by
      change (m.1 = n.1 ∨ m.2.2 ≤ n.2.1) ∨ n.2.2 ≤ m.2.1 at pair
      rcases pair with (e|gap)|gap
      · exact e
      · omega
      · omega
    exact ⟨ma.symm.trans (owner.trans nd),addr⟩
  · rintro ⟨same,addr⟩
    have ok : eligible j.regularNames (Runtime.entries c.group.libs) a d := by
      simpa only [eligible,same,addr] using q.usable
    have inc : Included j d := .inr ⟨y,q.slot,q.named⟩
    obtain ⟨s,hs,l⟩ := p.reverse d q.row ok inc
    obtain ⟨t,ht,r⟩ := q.reverse d q.row q.usable inc
    cases Option.some.inj (hs.symm.trans ht)
    exact l.symm.trans r

theorem disjointStorage (p : Assignment c x a) (q : Assignment c y d)
    (apart : ¬ (a.sym.owner = d.sym.owner ∧ a.sym.addr = d.sym.addr)) :
    dest j x + a.size ≤ dest j y ∨ dest j y + d.size ≤ dest j x := by
  have safe : Runtime.valid c.cells := c.group.safe
  simp only [Runtime.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    beq_iff_eq] at safe
  have gap := (safe.2 _ p.cell _ q.cell).resolve_left (mt (sameStorage p q).mp apart)
  simp only [Runtime.Cell.size,Nat.min_self] at gap
  exact gap.imp (fun h => Nat.le_trans (Nat.add_le_add_left p.fits _) h)
    (fun h => Nat.le_trans (Nat.add_le_add_left q.fits _) h)

end LinkReference.Dynamic.Copies
