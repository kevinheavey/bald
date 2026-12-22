import LinkReferenceDynamicLibcDepsProofs

/-! Lift application bindings to a runtime lookup scope that may also
contain the loader, C library and language runtimes. -/
namespace Relr.Dynamic

private theorem namedPick (scope : List Symbol) (s : Symbol) (owner : NameBytes) :
    pick (scope.filter fun t => t.name == s.name) s owner = pick scope s owner := by
  have first : (fun t : Symbol => decide ((t.name == s.name) = true ∧
      immediate owner s t = true)) = immediate owner s := by
    funext t
    cases h : immediate owner s t with
    | false => simp
    | true => simp [((immediate_iff ..).mp h).2.1]
  have fallback : (fun t : Symbol => deferred owner s t && t.name == s.name) =
      deferred owner s := by
    funext t
    cases h : deferred owner s t with
    | false => simp
    | true => simp [((deferred_iff ..).mp h).2.1]
  unfold pick
  rw [List.find?_filter,first,List.filter_filter,fallback]

/-- Matching rows in their original order determine both immediate
and deferred matches. Rows of other names can be interleaved freely. -/
theorem searchByName {xs ys : List Symbol} {s : Symbol}
    (same : xs.filter (fun t => t.name == s.name) = ys.filter (fun t => t.name == s.name))
    (dw : Bool) : search dw xs s = search dw ys s := by
  have order : owners xs s = owners ys s := by unfold owners; rw [same]
  have hit : provider xs s = provider ys s := by
    funext owner
    unfold provider
    rw [← namedPick xs s owner,← namedPick ys s owner,same]
  simp only [search,candidates,order,hit]

theorem resolveByName {xs ys : List Symbol} {s : Symbol}
    (same : xs.filter (fun t => t.name == s.name) = ys.filter (fun t => t.name == s.name))
    (dw : Bool) : resolveWith dw xs s = resolveWith dw ys s := by
  simp only [resolveWith,searchByName (s := s) same dw]

end Relr.Dynamic

namespace LinkReference.Dynamic.Libc
open Relr.Dynamic Relr.Dynamic.PltX86

variable {x : Image} {b : ByteArray} {c : Certificate x b}
  {scope : List Relr.Dynamic.Symbol} {imp : Import} {i : Nat}

/-- A sufficient condition for absence of host interposition on one
name. This compares only that name's hash chain rows in lookup order. -/
def SameNameRows (c : Certificate x b) (scope : List Relr.Dynamic.Symbol) (name : Name) :=
  scope.filter (fun t => t.name == name) =
    (scopeOf (c.obj :: c.application.libraries)).filter (fun t => t.name == name)

structure ApplicationTarget (scope : List Relr.Dynamic.Symbol) (imp : Import)
    (s w : Relr.Dynamic.Symbol) : Prop where
  name : s.name = imp.name
  requested : s.versionName = imp.version
  selected : SelectedWith false scope s w
  owner : w.owner = imp.provider
  provided : w.versionName = imp.version
  resolved : Resolved scope s w.addr

theorem Binding.inScope {s : Relr.Dynamic.Symbol} (h : Binding c imp s)
    (same : SameNameRows c scope imp.name) :
    ∃ w, ApplicationTarget scope imp s w := by
  obtain ⟨name,version,w,win,owner,ver,addr⟩ := h
  rw [← name] at same
  refine ⟨w,name,version,?_,owner,ver,?_⟩
  · rw [← selected_iff,searchByName (s := s) same]
    exact (selected_iff ..).mpr win
  · rw [← resolve_iff,resolve,resolveByName (s := s) same]
    exact (resolve_iff ..).mpr addr

def afterCalls (o : Dso) (scope : List Relr.Dynamic.Symbol) (calls : List Relr.Dynamic.Request) :=
  calls.foldl (fun state call => (Lazy.invoke policy scope o state call).2)
    (Lazy.start policy scope o)

/-- Startup may depend on host functions. Once initial relocation
succeeds, any history of demands leads to the selected application
definition, whether through a cold resolver or a cached jump. -/
theorem applicationCall (c : Certificate x b) {k : Nat}
    (row : x.job.imports[i]? = some imp) (app : external x.rust imp = false)
    (jump : x.job.jumps[k]? = some (i+1)) (same : SameNameRows c scope imp.name)
    (ok : Lazy.ready policy scope c.obj) (calls : List Relr.Dynamic.Request) :
    let site := slot (bases x.layout.spots) k
    ∃ s w, c.obj.symbols[i+1]? = some s ∧ ApplicationTarget scope imp s w ∧
      (Lazy.invoke policy scope c.obj (afterCalls c.obj scope calls) ⟨site,.jump s⟩).1 =
        some (w.addr % 2^64) := by
  intro site
  obtain ⟨s,sym,req,hit⟩ := applicationSlot c row app jump
  obtain ⟨w,win⟩ := hit.inScope same
  have mem : Relr.Dynamic.Request.mk site (.jump s) ∈ c.obj.rs := List.mem_iff_getElem?.mpr ⟨_,req⟩
  have resolved : resolveWith policy.dynamicWeak scope s = some w.addr :=
    (resolve_iff ..).mpr win.resolved
  exact ⟨s,w,sym,win,by rw [afterCalls,Lazy.target (Lazy.history ok calls) mem,resolved]; rfl⟩

/-- The application address in a GLOB_DAT word survives every lazy
PLT update, including calls into the language runtime. -/
theorem applicationAddress (c : Certificate x b)
    (row : x.job.imports[i]? = some imp) (app : external x.rust imp = false)
    {r : Access} (use : r ∈ x.fixups.indirect) (index : r.sym = i+1)
    (same : SameNameRows c scope imp.name) (ok : Lazy.ready policy scope c.obj)
    (calls : List Relr.Dynamic.Request) :
    let site := x.fixups.target x.layout.spots r
    ∃ s w, c.obj.symbols[i+1]? = some s ∧ ApplicationTarget scope imp s w ∧
      Relr.Elf.peek 8 (afterCalls c.obj scope calls).mem site = w.addr % 2^64 := by
  intro site
  obtain ⟨s,sym,req,hit⟩ := applicationGot c row app use index
  obtain ⟨w,win⟩ := hit.inScope same
  have got := (Lazy.history ok calls).rows _ req
  simp only [Lazy.startup,Value,← resolveWith_iff] at got
  obtain ⟨v,resolved,word⟩ := got
  have address : resolveWith policy.dynamicWeak scope s = some w.addr :=
    (resolve_iff ..).mpr win.resolved
  rw [address] at resolved
  cases resolved
  exact ⟨s,w,sym,win,word⟩

/-- Data or function pointers in a C initializer use the same resolved
definition as the GOT. The original addend can point inside the object. -/
theorem applicationPointer (c : Certificate x b)
    (row : x.job.imports[i]? = some imp) (app : external x.rust imp = false)
    {k : Nat} {r : Reference} (use : x.job.pointers[k]? = some r) (index : r.sym = i+1)
    (same : SameNameRows c scope imp.name) (ok : Lazy.ready policy scope c.obj)
    (calls : List Relr.Dynamic.Request) :
    let site := addr x.layout.spots r.source+r.offset
    ∃ s w, c.obj.symbols[i+1]? = some s ∧ ApplicationTarget scope imp s w ∧
      c.obj.rs[(x.job.packedRows x.layout.spots).length+k]? = some ⟨site,.absolute s r.addend⟩ ∧
      Relr.Elf.peek 8 (afterCalls c.obj scope calls).mem site = (w.addr+r.addend) % 2^64 := by
  intro site
  obtain ⟨_,_,_,s,sym,hit⟩ := applicationImport c row app
  obtain ⟨w,win⟩ := hit.inScope same
  obtain ⟨t,ht,req⟩ := absoluteRequest c.published use
  rw [index,sym] at ht
  cases ht
  have got := (Lazy.history ok calls).rows _ (List.mem_of_getElem? req)
  simp only [Lazy.startup,Value,← resolveWith_iff] at got
  obtain ⟨v,resolved,word⟩ := got
  have address : resolveWith policy.dynamicWeak scope s = some w.addr :=
    (resolve_iff ..).mpr win.resolved
  rw [address] at resolved
  cases resolved
  exact ⟨s,w,sym,win,req,word⟩

/-- The same condition on a library's own import suffices for each
step through the transitive application dependencies. -/
theorem libraryCallInScope (c : Certificate x b)
    {d : Dso} (hd : d ∈ c.application.libraries)
    {site : Nat} {s : Relr.Dynamic.Symbol} (req : Relr.Dynamic.Request.mk site (.jump s) ∈ d.rs)
    (same : SameNameRows c scope s.name) (ok : Lazy.ready policy scope d)
    (calls : List Relr.Dynamic.Request) :
    ∃ v, Resolved (scopeOf (c.obj :: c.application.libraries)) s v ∧ Resolved scope s v ∧
      (Lazy.invoke policy scope d (afterCalls d scope calls) ⟨site,.jump s⟩).1 =
        some (v % 2^64) := by
  obtain ⟨v,win,_⟩ := libraryCall c hd req []
  have address : resolveWith policy.dynamicWeak scope s = some v := by
    rw [resolveByName (s := s) same]
    exact (resolve_iff ..).mpr win
  refine ⟨v,win,(resolve_iff ..).mp address,?_⟩
  rw [afterCalls,Lazy.target (Lazy.history ok calls) req,address]
  rfl

end LinkReference.Dynamic.Libc
