import LinkReferenceDynamicBinding
import LinkReferenceDynamicLibc

/-! Relate PLT and GOT imports in a glibc PIE to the definitions in its captured
application libraries. Host ABI calls remain external. -/
namespace LinkReference.Dynamic.Libc
open Relr.Dynamic Relr.Dynamic.PltX86

variable {x : Image} {b : ByteArray}

/-- The executable comes first. Its non-system needs and every reachable
application dependency determine the remaining breadth-first order. -/
theorem applicationOrder (c : Certificate x b) :
    Discovery (applicationNode x.rust c.obj) (c.application.files.map Dso.node)
      ((c.obj :: c.application.libraries).map (·.dir.soname)) := by
  unfold Application.libraries
  rw [c.application.exactOrder]
  exact discover_sound c.application.discovery

/-- This is the decoded symbol used by both PLT and GOT imports. -/
def Binding (c : Certificate x b) (imp : Import) (s : Relr.Dynamic.Symbol) :=
  let scope := scopeOf (c.obj :: c.application.libraries)
  s.name = imp.name ∧ s.versionName = imp.version ∧
    ∃ w, SelectedWith false scope s w ∧ w.owner = imp.provider ∧
      w.versionName = imp.version ∧ Resolved scope s w.addr

theorem applicationImport (c : Certificate x b) {i : Nat} {imp : Import}
    (row : x.job.imports[i]? = some imp) (app : external x.rust imp = false) :
    let ds := c.application.libraries
    (imp.kind = 1 ∨ imp.kind = 2) ∧ imp.provider ∈ c.obj.dir.needed ∧
    (∃ d ∈ ds, ∃ f ∈ offers d, f.toImport = imp) ∧
    ∃ s, c.obj.symbols[i+1]? = some s ∧ Binding c imp s := by
  intro ds
  have hit := List.all_eq_true.mp c.application.bound (i,imp)
    (List.mk_mem_indexed_iff_getElem?.mpr row)
  change matchesProvider x.rust c.obj ds (i,imp) = true at hit
  simp only [matchesProvider,app,Bool.false_eq_true,ite_false,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.contains_iff_mem,List.any_eq_true,
    Option.any_eq_true,and_assoc] at hit
  obtain ⟨kind,needed,provider,s,sym,_,localRow,vis,name,version,w,hw,owner,ver⟩ := hit
  have sel := (selected_iff ..).mp hw
  exact ⟨kind,(List.mem_filter.mp needed).1,provider,s,sym,name,version,w,sel,owner,ver,
    .inr ⟨localRow,vis,.inl ⟨w,sel,rfl⟩⟩⟩

/-- Count both ordinary pointers and language-runtime fixups before
the first PLT relocation. -/
theorem applicationSlot (c : Certificate x b) {i k : Nat} {imp : Import}
    (row : x.job.imports[i]? = some imp) (app : external x.rust imp = false)
    (jump : x.job.jumps[k]? = some (i+1)) :
    let extra := x.fixups.requests x.layout.spots c.obj x.job.output.packRelative
    let site := slot (bases x.layout.spots) k
    ∃ s, c.obj.symbols[i+1]? = some s ∧
      c.obj.rs[(x.job.packedRows x.layout.spots).length+(x.job.pointers.length+extra.length+k)]? = some ⟨site,.jump s⟩ ∧
      Binding c imp s := by
  obtain ⟨s,sym,request⟩ := publishedRequest c.published jump
  obtain ⟨_,_,_,t,ht,hit⟩ := applicationImport c row app
  rw [sym] at ht
  cases ht
  exact ⟨s,sym,request,hit⟩

theorem applicationGot (c : Certificate x b) {i : Nat} {imp : Import}
    (row : x.job.imports[i]? = some imp) (app : external x.rust imp = false)
    {r : Access} (use : r ∈ x.fixups.indirect) (index : r.sym = i+1) :
    let site := x.fixups.target x.layout.spots r
    ∃ s, c.obj.symbols[i+1]? = some s ∧ Relr.Dynamic.Request.mk site (.glob s) ∈ c.obj.rs ∧
      Binding c imp s := by
  obtain ⟨_,_,_,s,sym,hit⟩ := applicationImport c row app
  obtain ⟨_,_,_,t,ht,req⟩ := c.installed.1 r use
  simp [index,sym] at ht
  subst t
  exact ⟨s,sym,req,hit⟩

/-- The application DSOs remain callable through their own PLTs at every
point in a binding history, including through a transitive dependency. -/
theorem libraryCall (c : Certificate x b) {d : Dso} (hd : d ∈ c.application.libraries)
    {site : Nat} {s : Relr.Dynamic.Symbol} (r : Relr.Dynamic.Request.mk site (.jump s) ∈ d.rs)
    (calls : List Relr.Dynamic.Request) :
    let scope := scopeOf (c.obj::c.application.libraries)
    let st := calls.foldl (fun state call => (Lazy.invoke policy scope d state call).2)
      (Lazy.start policy scope d)
    ∃ v, Resolved scope s v ∧
      (Lazy.invoke policy scope d st ⟨site,.jump s⟩).1 = some (v % 2^64) := by
  intro scope st
  have ok := List.all_eq_true.mp c.application.ready d hd
  obtain ⟨lazy,now⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v,win,_⟩ := ((apply_sound now d.src.bias (List.Perm.refl _)).1 _ r).2
  have resolved : resolveWith policy.dynamicWeak scope s = some v := (resolve_iff ..).mpr win
  have ready : Lazy.ready policy scope d := (Bool.and_eq_true_iff.mp lazy).2
  have live := Lazy.target (Lazy.history ready calls) r
  rw [resolved] at live
  exact ⟨v,win,live⟩

end LinkReference.Dynamic.Libc
