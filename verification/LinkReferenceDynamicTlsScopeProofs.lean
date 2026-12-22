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
theorem loweredAt (c : Certificate x b) {o : Object} (member : o ∈ c.obj::c.scope.libs)
    {rs : List Record} (decoded : Runtime.records o = .ok rs) {r : Record} (row : r ∈ rs)
    (app : appRow x c.obj o r) :
    ∃ cell ∈ c.scope.batches.flatten,
      Runtime.lowerCell (Extended.config fun _ _ => 0) (c.obj::c.scope.libs) [] o r = .ok cell ∧
      ∀ cs, c.scope.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem cs calls) cell.site cell.size =
          Runtime.content (Runtime.relocated mem cs) calls cell := by
  obtain ⟨cs,hcs,ok⟩ := LinkObjects.read_all c.scope.lowered o member
  simp only [batch,decoded] at ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,decoded,ok⟩ := LinkObjects.bind_read ok
  cases decoded
  obtain ⟨out,hout,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  cases ok
  obtain ⟨cell,hcell,hr⟩ := LinkObjects.read_all hout r (List.mem_filter.mpr ⟨row,app⟩)
  have h := List.mem_flatten.mpr ⟨_,hcs,hcell⟩
  exact ⟨cell,h,hr,fun _ sub safe mem calls => Runtime.effect safe mem calls _ (sub h)⟩

theorem application (c : Certificate x b) {r : Record} (row : r ∈ requests x)
    (app : appRow x c.obj c.obj r) :
    ∃ cell ∈ c.scope.batches.flatten,
      Runtime.lowerCell (Extended.config fun _ _ => 0) (c.obj::c.scope.libs) [] c.obj r = .ok cell ∧
      ∀ cs, c.scope.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem cs calls) cell.site cell.size =
          Runtime.content (Runtime.relocated mem cs) calls cell := by
  exact loweredAt c (by simp) c.relocated row app

/-- A code-bearing TLS provider can import a system service or an
ordinary definition from the application scope. Every undefined row
has an external ABI match, a checked optional CRT hook or a successful,
type-correct hash lookup. -/
theorem providerAbi (c : Certificate x b) {o : Object} (member : o ∈ c.scope.libs)
    (provider : o.dir.soname ∈ names x) {d : DynSym} (row : o.raw[i]? = some d)
    (nonzero : i ≠ 0) (undef : d.shndx = 0) :
    external x o i = true ∨ TlsCrt.hook o i d = true ∨
    ∃ ref winner, Runtime.atIndex o i = some ref ∧ winner ∈ Runtime.entries (c.obj::c.scope.libs) ∧
      SelectedWith false ((Runtime.entries (c.obj::c.scope.libs)).map Entry.sym) ref.sym winner.sym ∧
      winner.raw.info % 16 = ref.raw.info % 16 := by
  have valid := List.all_eq_true.mp c.scope.compatible o member
  have present := List.contains_iff_mem.mpr provider
  simp only [supported,present,Bool.not_true,
    Bool.false_or,Bool.and_eq_true] at valid
  have entry := List.all_eq_true.mp valid.2 (i,d) (List.mk_mem_indexed_iff_getElem?.mpr row)
  simp [nonzero,undef] at entry
  rcases entry with h | h
  · simp only [delegated,row,Option.any_some,present,Bool.true_and,Bool.and_eq_true,
      Bool.or_eq_true] at h
    exact h.2.imp_right Or.inl
  refine Or.inr (Or.inr ?_)
  cases here : Runtime.atIndex o i with
  | none => simp [resolved,here] at h
  | some ref =>
    simp only [resolved,here,Option.any_some] at h
    split at h
    · rename_i winner ok
      obtain ⟨mem,sel⟩ := Runtime.chosen ok
      exact ⟨ref,winner,rfl,mem,sel,by simpa using h⟩
    · contradiction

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
