import LinkReferenceDynamicTlsScope

/-! The combined search order of a program and its libraries, with and without thread-local storage.
The same results hold for a planned image, whose `SystemLink.Thread.program` is such a `Program`. -/
namespace LinkReference.Dynamic.TlsUse.Dependencies
open Relr.Dynamic
open Relr.Dynamic.Runtime (Entry Record)

variable {x : Program} {root : Object} {i : Nat}

/-- Excluding a library's relocation from application lookup requires
an actual undefined ABI row, including its type and provider version. -/
theorem external_row {y : Program} {o : Object} {i : Nat}
    (ok : external y o i) :
    ∃ s a, o.raw[i]? = some s ∧ s.shndx = 0 ∧ s.visibility = 0 ∧ s.value = 0 ∧ a ∈ y.abi ∧
      a.name = s.name ∧ s.info = 0x10+a.kind ∧ a.provider ∈ o.dir.needed ∧
      o.ver.entries[i]? = some (a.version.map fun v => ⟨v,false,some a.provider⟩) := by
  unfold external at ok
  cases h : o.raw[i]? with
  | none => simp [h] at ok
  | some s =>
    simp only [h,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
      List.contains_iff_mem] at ok
    obtain ⟨⟨⟨undef,vis⟩,val⟩,a,mem,⟨⟨name,ty⟩,dep⟩,ver⟩ := ok
    exact ⟨s,a,rfl,undef,vis,val,mem,name,ty,dep,ver⟩

theorem retained (c : Scope x root) :
    x.direct.filter (names x).contains = x.modules.map (·.name) ∧
    discover ⟨x.soname,x.direct⟩ (c.files.map (node x)) =
      .ok ((root::c.libs).map (·.dir.soname)) := by
  rw [c.exactOrder]
  exact ⟨c.inputs.2.1,c.discovery⟩

/-- Index zero belongs to the null symbol. The named consumer slot
selects the declared provider and version in the combined scope. -/
theorem selected (c : Scope x root) {imp : Import}
    (row : (i,imp) ∈ x.imports) (member : imp.provider ∈ x.direct) :
    let scope := Runtime.entries (root::c.libs)
    ∃ s w, Runtime.atIndex root i = some s ∧ s.sym.name = imp.name ∧
      s.sym.versionName = imp.version ∧ s.sym.defined = false ∧ w ∈ scope ∧
      Selected (scope.map Entry.sym) s.sym w.sym ∧ w.sym.owner = imp.provider ∧
      w.sym.versionName = imp.version ∧ w.raw.info%16 = imp.kind := by
  obtain ⟨s,hs,name,v,und,w,hw,hit,owner,ver,kind⟩ := c.bound _ row member
  exact ⟨s,w,by simpa using hs,name,v,und,hw,(selected_iff ..).mp hit,owner,ver,kind⟩

/-- The physical application row is lowered using the combined scope.
Its bytes also survive any compatible schedule containing the separate
TLS and system-ABI writes. -/
theorem loweredAt (c : Scope x root) {o : Object} (member : o ∈ root::c.libs)
    {rs : List Record} (decoded : Runtime.records o = .ok rs) {r : Record} (row : r ∈ rs)
    (app : appRow x root o r) :
    ∃ cell ∈ c.batches.flatten,
      Runtime.lowerCell (Extended.config fun _ _ => 0) (root::c.libs) [] o r = .ok cell ∧
      ∀ cs, c.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem cs calls) cell.site cell.size =
          Runtime.content (Runtime.relocated mem cs) calls cell := by
  obtain ⟨cs,hcs,ok⟩ := LinkObjects.read_all c.lowered o member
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

theorem application (c : Scope x root) {rs : List Record} (rows : Runtime.records root = .ok rs) {r : Record} (row : r ∈ rs)
    (app : appRow x root root r) :
    ∃ cell ∈ c.batches.flatten,
      Runtime.lowerCell (Extended.config fun _ _ => 0) (root::c.libs) [] root r = .ok cell ∧
      ∀ cs, c.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem cs calls) cell.site cell.size =
          Runtime.content (Runtime.relocated mem cs) calls cell := by
  exact loweredAt c (by simp) rows row app

/-- A code-bearing TLS provider can import a system service or an
ordinary definition from the application scope. Every undefined row
has an external ABI match, a checked optional CRT hook or a successful,
type-correct hash lookup. -/
theorem providerAbi (c : Scope x root) {o : Object} (member : o ∈ c.libs)
    (provider : o.dir.soname ∈ names x) {d : DynSym} (row : o.raw[i]? = some d)
    (nonzero : i ≠ 0) (undef : d.shndx = 0) :
    external x o i = true ∨ TlsCrt.hook o i d = true ∨
    ∃ ref winner, Runtime.atIndex o i = some ref ∧ winner ∈ Runtime.entries (root::c.libs) ∧
      SelectedWith false ((Runtime.entries (root::c.libs)).map Entry.sym) ref.sym winner.sym ∧
      winner.raw.info % 16 = ref.raw.info % 16 := by
  have valid := List.all_eq_true.mp c.compatible o member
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

/-- A variable that the program copies has the bytes of the first definition in its libraries, after the
relocations of that library. The two have to agree on the number of bytes, or the smaller one counts. -/
theorem copyBytes (c : Scope x root) {rs : List Record} (rows : Runtime.records root = .ok rs) {r : Record} (row : r ∈ rs)
    (kind : r.kind = 5) (app : appRow x root root r) :
    ∃ ref w, Runtime.atIndex root r.index = some ref ∧ w ∈ Runtime.entries c.libs ∧
      SelectedWith false ((Runtime.entries c.libs).map Entry.sym) ref.sym w.sym ∧
      ∀ cs, c.batches.flatten ⊆ cs → Runtime.valid cs → ∀ mem calls,
        Relr.Store.read (Runtime.loaded mem cs calls) (root.src.bias+r.offset) (min ref.size w.size) =
          Relr.Store.read (Runtime.relocated mem cs) w.sym.addr (min ref.size w.size) := by
  obtain ⟨cell,_,lowered,effect⟩ := loweredAt c (by simp) rows row app
  unfold Runtime.lowerCell Runtime.lower at lowered
  obtain ⟨a,action,made⟩ := LinkObjects.bind_read lowered
  cases made
  obtain ⟨p,recipe,made⟩ := LinkObjects.bind_read action
  cases made
  obtain ⟨offset,k,index,addend,plt⟩ := r
  simp only at kind
  subst kind
  unfold Runtime.recipe at recipe
  obtain ⟨_,_,recipe⟩ := LinkObjects.bind_read recipe
  simp only [show ((5 == 8 || 5 == 37) : Bool) = false from rfl,show ([16,17,18,36].contains 5) = false from rfl,Bool.and_false,
    Bool.false_eq_true,ite_false] at recipe
  split at recipe
  case h_2 => cases recipe
  rename_i ref here
  obtain ⟨_,_,recipe⟩ := LinkObjects.bind_read recipe
  simp only [beq_self_eq_true,ite_true] at recipe
  obtain ⟨_,_,recipe⟩ := LinkObjects.bind_read recipe
  obtain ⟨w,found,recipe⟩ := LinkObjects.bind_read recipe
  split at recipe
  case h_2 => cases recipe
  rename_i w
  obtain ⟨_,_,recipe⟩ := LinkObjects.bind_read recipe
  cases recipe
  obtain ⟨inside,selected⟩ := Runtime.chosen found
  exact ⟨ref,w,here,inside,selected,effect⟩

end LinkReference.Dynamic.TlsUse.Dependencies
