import LinkReferenceDynamicTlsConsumerProofs

namespace LinkReference.Dynamic.TlsUse.Dependencies
open Relr.Dynamic
open Relr.Dynamic.Runtime (Entry Record)

variable {x : TlsUse.Image} {b : ByteArray} {i : Nat}

theorem retained (c : Certificate x b) :
    x.direct.filter (names x).contains = x.modules.map (·.name) ∧
    discover ⟨x.job.soname,x.direct⟩ (c.scope.files.map (node x)) =
      .ok ((c.obj::c.scope.libs).map (·.dir.soname)) := by
  rw [c.scope.exactOrder]
  exact ⟨c.scope.inputs.2.1,c.scope.discovery⟩

/-- Index zero belongs to the null symbol. The named consumer slot
selects the declared provider and version in the combined scope. -/
theorem selected (c : Certificate x b) {imp : Import}
    (row : x.job.imports[i]? = some imp) (member : imp.provider ∈ x.direct) :
    let scope := Runtime.entries (c.obj::c.scope.libs)
    ∃ s w, Runtime.atIndex c.obj (i+1) = some s ∧ s.sym.name = imp.name ∧
      s.sym.versionName = imp.version ∧ s.sym.defined = false ∧ w ∈ scope ∧
      Selected (scope.map Entry.sym) s.sym w.sym ∧ w.sym.owner = imp.provider ∧
      w.sym.versionName = imp.version ∧ w.raw.info%16 = imp.kind := by
  have ix := List.mk_mem_indexed_iff_getElem?.mpr row
  obtain ⟨s,hs,name,v,und,w,hw,hit,owner,ver,kind⟩ := c.scope.bound _ ix member
  exact ⟨s,w,by simpa using hs,name,v,und,hw,(selected_iff ..).mp hit,owner,ver,kind⟩

/-- The physical application row is lowered using the combined scope.
Its bytes also survive any compatible schedule containing the separate
TLS and system-ABI writes. -/
theorem application (c : Certificate x b) {r : Record} (row : r ∈ requests x)
    (app : appRow x c.obj c.obj r) :
    ∃ cell ∈ c.scope.batches.flatten,
      Runtime.lowerCell (Extended.config fun _ _ => 0) (c.obj::c.scope.libs) [] c.obj r = .ok cell ∧
      ∀ cs, c.scope.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem cs calls) cell.site cell.size =
          Runtime.content (Runtime.relocated mem cs) calls cell := by
  obtain ⟨cs,hcs,ok⟩ := LinkObjects.read_all c.scope.lowered c.obj (by simp)
  have root : (names x).contains c.obj.dir.soname = false := by
    simp [c.published.1,c.scope.inputs.1]
  simp only [batch,root,Bool.false_eq_true,ite_false,c.relocated] at ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,decoded,ok⟩ := LinkObjects.bind_read ok
  cases decoded
  obtain ⟨out,hout,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  cases ok
  obtain ⟨cell,hcell,hr⟩ := LinkObjects.read_all hout r (List.mem_filter.mpr ⟨row,app⟩)
  have h := List.mem_flatten.mpr ⟨_,hcs,hcell⟩
  exact ⟨cell,h,hr,fun _ sub safe mem calls => Runtime.effect safe mem calls _ (sub h)⟩

theorem copyBytes (c : Certificate x b) {s : CopySlot} (row : x.job.copies[i]? = some s) :
    ∃ w ∈ Runtime.entries c.scope.libs, w.sym.owner = s.source.provider ∧ w.size = s.size ∧
      ∀ cs, c.scope.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem cs calls) (dest x s) s.size =
          Relr.Store.read (Runtime.relocated mem cs) w.sym.addr s.size := by
  have ix := List.mk_mem_indexed_iff_getElem?.mpr row
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w,hw,_,_,owner,_,_,_,size,_,cell,_⟩ := c.scope.copies _ ix
  refine ⟨w,hw,owner,size,fun cs sub safe mem calls => ?_⟩
  simpa only [Runtime.Cell.size,Runtime.content,Nat.min_self] using
    Runtime.effect safe mem calls _ (sub cell)

end LinkReference.Dynamic.TlsUse.Dependencies
