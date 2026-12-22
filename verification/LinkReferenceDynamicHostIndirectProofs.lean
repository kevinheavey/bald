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
variable {j : Job} {b exe : ByteArray} {i : Import} {k : Nat} {answer : Ifunc.Returns}

/-- The startup scope and pending declarations survive replacement
of every trial answer, including answers to local IRELATIVE slots. -/
theorem forAnswers {h : Option ByteArray} (c : Certificate j b h answer) (f : Ifunc.Returns) :
    ∃ d : Certificate j b h f, d.root = c.root ∧ d.hosts = c.hosts ∧ d.group.libs = c.group.libs := by
  obtain ⟨g,same⟩ := Extended.forAnswers c.group f
  have files : g.files = c.group.files := Except.ok.inj (g.read.symm.trans c.group.read)
  exact ⟨⟨c.toChecked,c.hosts,g,by rw [files]; exact c.loaded,c.newRoot,
    by rw [same]; exact c.openable,
    by rw [same]; exact c.obligations⟩,rfl,rfl,same⟩

theorem pending (c : Certificate j b none answer) (row : j.imports[k]? = some i)
    (req : required j i) :
    i.version = none ∧ ∃ s, atIndex c.root (k+1) = some s ∧
      s.sym.name = i.name ∧ s.sym.defined = false ∧ s.sym.weak = false ∧
      s.sym.versionName = none ∧ ∃ r ∈ Resolver.Records c.root, r.index = k+1 ∧
        Extended.application j none c.root r (context none c.hosts) = false := by
  obtain ⟨s,hs,n,d,needs,_⟩ := c.obligations _ (List.mk_mem_indexed_iff_getElem?.mpr row)
  obtain ⟨v,ver,w,_,_,⟨r,hr,idx⟩,_⟩ := needs req
  refine ⟨v,s,by simpa using hs,n,d,w,ver,r,hr,idx,?_⟩
  have own : c.root.dir.soname = j.soname := c.publication.1
  simp [Extended.application,context,own,idx,row,show Extended.deferred j i = true from req]

private theorem found {os : List Mixed.Image} {s x : Entry} (h : x ∈ (winner os s).toList) :
    choose false (entries os) s.sym = .ok (some x) := by
  unfold winner at h
  cases dec : choose false (entries os) s.sym with
  | error => simp [dec,Except.toOption] at h
  | ok out =>
    cases out <;> simp [dec,Except.toOption] at h
    rw [h]

/-- Check the same physical target for an absolute pointer, a GOT
load or a lazy call in a plugin with arbitrary resolver returns. -/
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
            word (Runtime.result (Extended.config answer) c.root r x history) := by
  obtain ⟨s,hs,n,_,needs,supply⟩ := c.obligations _ (List.mk_mem_indexed_iff_getElem?.mpr row)
  obtain ⟨_,_,_,vis,ext,use,rs⟩ := needs req
  obtain ⟨x,hx,_,ty,_,h,hh,owner,_⟩ := supply rfl (.inl req)
  have sym : atIndex c.root (k+1) = some s := by simpa using hs
  have chosenX := found hx
  refine ⟨s,x,sym,n,(chosen chosenX).1,ty,⟨h,hh,owner⟩,(chosen chosenX).2,use,fun r hr eq => ?_⟩
  obtain ⟨kind,active⟩ := rs r hr eq
  have ix : atIndex c.root r.index = some s := by rw [eq,sym]
  obtain ⟨raw,_,_,effect⟩ := Resolver.named c.group (List.mem_cons_self ..) hr (active rfl)
    kind ix ext vis chosenX
  exact ⟨raw,effect⟩

end LinkReference.Dynamic.Host.Indirect
