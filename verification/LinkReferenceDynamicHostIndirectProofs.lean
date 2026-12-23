import LinkReferenceDynamicHostIndirect
import LinkReferenceDynamicResolverProofs

namespace LinkReference.Dynamic.Plugin

theorem linked {j : Job} {exe : Option ByteArray} {b : ByteArray} (ok : link j exe = .ok b) :
    (plan j).Present b ∧ ∃ c, audit j b exe = .ok c := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := Relr.Dynamic.Dir.bound ok
    cases ok
    exact ⟨built made,c,read⟩
  · contradiction

end LinkReference.Dynamic.Plugin

namespace LinkReference.Dynamic.Host.Indirect
open Relr.Dynamic Relr.Dynamic.Runtime

private theorem found {os : List Mixed.Image} {s x : Entry} (h : x ∈ (winner os s).toList) :
    choose false (entries os) s.sym = .ok (some x) := by
  unfold winner at h
  cases dec : choose false (entries os) s.sym with
  | error => simp [dec,Except.toOption] at h
  | ok out =>
    cases out <;> simp [dec,Except.toOption] at h
    rw [h]

namespace Scoped
variable {j : Asked} {link : Extended.Object} {root : Mixed.Image} {exe : ByteArray} {i : Import} {k : Nat} {answer : Ifunc.Returns}

/-- The startup scope and pending declarations survive replacement
of every trial answer, including answers to local IRELATIVE slots. -/
theorem forAnswers {h : Option ByteArray} (c : Scoped j link root h answer) (f : Ifunc.Returns) :
    ∃ d : Scoped j link root h f, d.hosts = c.hosts ∧ d.group.libs = c.group.libs := by
  obtain ⟨g,same⟩ := Extended.forAnswers c.group f
  have files : g.files = c.group.files := Except.ok.inj (g.read.symm.trans c.group.read)
  exact ⟨⟨c.hosts,g,by rw [files]; exact c.loaded,c.newRoot,
    by rw [same]; exact c.openable,
    by rw [same]; exact c.obligations⟩,rfl,same⟩

theorem pending (c : Scoped j link root none answer) (row : (k,i) ∈ j.rows) (req : required j i)
    (own : root.dir.soname = link.soname) (at_ : k ≠ 0 ∧ link.import_ k = some i) (left : link.required i = true) :
    i.version = none ∧ ∃ s, atIndex root k = some s ∧
      s.sym.name = i.name ∧ s.sym.defined = false ∧ s.sym.weak = false ∧
      s.sym.versionName = none ∧ ∃ r ∈ Resolver.Records root, r.index = k ∧
        Extended.application link none root r (context none c.hosts) = false := by
  obtain ⟨s,hs,n,d,needs,_⟩ := c.obligations _ row
  obtain ⟨v,ver,w,_,_,⟨r,hr,idx⟩,_⟩ := needs req
  refine ⟨v,s,by simpa using hs,n,d,w,ver,r,hr,idx,?_⟩
  simp [Extended.application,context,own,idx,at_.1,at_.2,left]

/-- Check the same physical target for an absolute pointer, a GOT
load or a lazy call in a plugin with arbitrary resolver returns. -/
theorem binding (c : Scoped j link root (some exe) answer)
    (row : (k,i) ∈ j.rows) (req : required j i) :
    let scope := c.hosts ++ root::c.group.libs
    ∃ s x, atIndex root k = some s ∧ s.sym.name = i.name ∧
      x ∈ entries scope ∧ Kind j k i (functionType x.raw) ∧
      (∃ h ∈ c.hosts, x.sym.owner = h.dir.soname) ∧
      Selected ((entries scope).map Entry.sym) s.sym x.sym ∧
      (∃ r ∈ Resolver.Records root, r.index = k) ∧
      ∀ r ∈ Resolver.Records root, r.index = k → PhysicalRecord root r ∧
        ∀ history, Relr.Store.read (Resolver.memoryAfter c.group history)
          (root.src.bias+r.offset) 8 =
            word (Runtime.result (Extended.config answer) root r x history) := by
  obtain ⟨s,hs,n,_,needs,supply⟩ := c.obligations _ row
  obtain ⟨_,_,_,vis,ext,use,rs⟩ := needs req
  obtain ⟨x,hx,_,ty,_,h,hh,owner,_⟩ := supply rfl (.inl req)
  have sym : atIndex root k = some s := by simpa using hs
  have chosenX := found hx
  refine ⟨s,x,sym,n,(chosen chosenX).1,ty,⟨h,hh,owner⟩,(chosen chosenX).2,use,fun r hr eq => ?_⟩
  obtain ⟨kind,active⟩ := rs r hr eq
  have ix : atIndex root r.index = some s := by rw [eq,sym]
  obtain ⟨raw,_,_,effect⟩ := Resolver.named c.group (List.mem_cons_self ..) hr (active rfl)
    kind ix ext vis chosenX
  exact ⟨raw,effect⟩

end Scoped

variable {j : Job} {b exe : ByteArray} {i : Import} {k : Nat} {answer : Ifunc.Returns}

private theorem row_mem (row : j.imports[k]? = some i) : (k+1,i) ∈ j.asked.rows :=
  List.mem_map.mpr ⟨(k,i),List.mk_mem_indexed_iff_getElem?.mpr row,rfl⟩

theorem forAnswers {h : Option ByteArray} (c : Certificate j b h answer) (f : Ifunc.Returns) :
    ∃ d : Certificate j b h f, d.root = c.root ∧ d.hosts = c.hosts ∧ d.group.libs = c.group.libs := by
  obtain ⟨d,hosts,libs⟩ := c.scope.forAnswers f
  exact ⟨⟨c.toChecked,d⟩,rfl,hosts,libs⟩

theorem pending (c : Certificate j b none answer) (row : j.imports[k]? = some i)
    (req : required j i) :
    i.version = none ∧ ∃ s, atIndex c.root (k+1) = some s ∧
      s.sym.name = i.name ∧ s.sym.defined = false ∧ s.sym.weak = false ∧
      s.sym.versionName = none ∧ ∃ r ∈ Resolver.Records c.root, r.index = k+1 ∧
        Extended.application j none c.root r (context none c.hosts) = false :=
  c.scope.pending (row_mem row) req c.publication.1 ⟨by omega,row⟩ req

theorem binding (c : Certificate j b (some exe) answer)
    (row : j.imports[k]? = some i) (req : required j i) :
    let scope := c.hosts ++ c.root::c.group.libs
    ∃ s x, atIndex c.root (k+1) = some s ∧ s.sym.name = i.name ∧
      x ∈ entries scope ∧ Kind j (k+1) i (functionType x.raw) ∧
      (∃ h ∈ c.hosts, x.sym.owner = h.dir.soname) ∧
      Selected ((entries scope).map Entry.sym) s.sym x.sym ∧
      (∃ r ∈ Resolver.Records c.root, r.index = k+1) ∧
      ∀ r ∈ Resolver.Records c.root, r.index = k+1 → PhysicalRecord c.root r ∧
        ∀ history, Relr.Store.read (Resolver.memoryAfter c.group history)
          (c.root.src.bias+r.offset) 8 =
            word (Runtime.result (Extended.config answer) c.root r x history) :=
  c.scope.binding (row_mem row) req

end LinkReference.Dynamic.Host.Indirect
