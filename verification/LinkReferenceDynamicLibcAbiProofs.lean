import LinkReferenceDynamicVersionProofs
import LinkReferenceDynamicLibcScope
import LinkReferenceDynamicLibcProofs

/-! Link a function selected from the libc, C++ or Rust ABI to the version
request and the two forms of x86-64 call in the emitted executable. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86

variable {x : Image} {b : ByteArray} {i : Nat} {imp : Import}
  {scope : List Relr.Dynamic.Symbol}

structure AbiRoutine (c : Certificate x b) (i : Nat) (imp : Import)
    (s : Relr.Dynamic.Symbol) : Prop where
  raw : c.obj.raw[i+1]? = some ⟨imp.name,0x12,0,0,0⟩
  version : c.obj.vers.entries[i+1]? =
    some (imp.version.map fun v => Version.mk v false (some imp.provider))
  requires : ∀ v, imp.version = some v → (imp.provider,v) ∈ c.obj.vers.requirements
  symbol : c.obj.symbols[i+1]? = some s
  undef : s.defined = false
  name : s.name = imp.name
  requested : s.versionName = imp.version

theorem routine (c : Certificate x b) (row : x.job.imports[i]? = some imp)
    (fn : imp.kind = 2) (strong : x.job.weakImports.contains imp = false) :
    ∃ s, AbiRoutine c i imp s := by
  have raw := importRow c.published row
  obtain ⟨ver,s,sym,undef,name,requested⟩ := publishedVersion c.published row
  exact ⟨s,by rw [strong,fn] at raw; exact raw,ver,
    fun _ => publishedRequirement c.published (List.mem_of_getElem? row),sym,undef,name,requested⟩

/-- The pointer passed to the unwinder (e.g. a standard exception
destructor) or called indirectly is the resolved address throughout
the application, even after arbitrary lazy PLT updates. -/
theorem routinePointer (c : Certificate x b) (row : x.job.imports[i]? = some imp)
    (fn : imp.kind = 2) (strong : x.job.weakImports.contains imp = false)
    {a : Access} (use : a ∈ x.fixups.indirect) (index : a.sym = i+1)
    (bias : Nat) (ok : Lazy.ready policy scope c.obj) (calls : List Relr.Dynamic.Request) :
    let p := addr x.layout.spots ".text" + a.offset
    let dest := x.fixups.target x.layout.spots a
    a.operand.Intact b p ∧
    rip (bias+(p+a.operand.width)) (number b p 4) = bias+dest ∧
    ∃ s v, AbiRoutine c i imp s ∧ ResolvedWith false scope s v ∧
      peek 8 (afterCalls c.obj scope calls).mem dest = v % 2^64 := by
  obtain ⟨code,reach,s,sym,req,_⟩ := indirectAccess c use bias
  obtain ⟨w,verified⟩ := routine c row fn strong
  rw [index,verified.symbol] at sym
  have eq := Option.some.inj sym
  subst s
  have got := (Lazy.history ok calls).rows _ req
  simp only [Lazy.startup,Value] at got
  obtain ⟨v,win,word⟩ := got
  exact ⟨code,reach,w,v,verified,win,word⟩

/-- A direct call uses the slot for this function, with its requested
version. The result covers cold calls, cached targets and eager binding. -/
theorem routineCall (c : Certificate x b) (row : x.job.imports[i]? = some imp)
    (fn : imp.kind = 2) (strong : x.job.weakImports.contains imp = false)
    {r : Reference} (use : r ∈ x.job.calls) (index : r.sym = i+1)
    (bias : Nat) (ok : Lazy.ready policy scope c.obj) (calls : List Relr.Dynamic.Request) :
    let m := x.layout.spots
    let k := x.job.jumps.idxOf r.sym
    let site := slot (bases m) k
    rip (bias+nextPC m r) (number b (addr m ".text"+r.offset) 4) =
      bias+entryPC (bases m) k x.job.ibt ∧
    ∃ s, AbiRoutine c i imp s ∧ Relr.Dynamic.Request.mk site (.jump s) ∈ c.obj.rs ∧
      (Lazy.invoke policy scope c.obj (afterCalls c.obj scope calls) ⟨site,.jump s⟩).1 =
        (resolveWith policy.dynamicWeak scope s).map (· % 2^64) := by
  intro m k site
  have inside : r.sym ∈ x.job.jumps := List.mem_eraseDups.mpr (List.mem_map_of_mem use)
  have lt := List.idxOf_lt_length_iff.mpr inside
  have jump : x.job.jumps[k]? = some r.sym :=
    List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
  obtain ⟨reach,field⟩ := c.calls.2.2 r use
  obtain ⟨s,sym,req⟩ := publishedRequest c.published jump
  obtain ⟨w,verified⟩ := routine c row fn strong
  rw [index,verified.symbol] at sym
  have eq := Option.some.inj sym
  subst s
  have mem := List.mem_of_getElem? req
  refine ⟨?_,w,verified,mem,Lazy.target (Lazy.history ok calls) mem⟩
  rw [show number b (addr m ".text"+r.offset) 4 = _ from field]
  exact displacement reach bias

/-- When two translation units use different call conventions for the
same routine, an indirect call and a PLT call agree even after different
histories of demands. -/
theorem routineAgreement (c : Certificate x b) (row : x.job.imports[i]? = some imp)
    (fn : imp.kind = 2) (strong : x.job.weakImports.contains imp = false)
    {r : Reference} (use : r ∈ x.job.calls) (index : r.sym = i+1)
    {a : Access} (load : a ∈ x.fixups.indirect) (same : a.sym = r.sym)
    (ok : Lazy.ready policy scope c.obj) (before after : List Relr.Dynamic.Request) :
    let site := slot (bases x.layout.spots) (x.job.jumps.idxOf r.sym)
    let dest := x.fixups.target x.layout.spots a
    ∃ s, AbiRoutine c i imp s ∧
      (Lazy.invoke policy scope c.obj (afterCalls c.obj scope before) ⟨site,.jump s⟩).1 =
        some (peek 8 (afterCalls c.obj scope after).mem dest) := by
  obtain ⟨_,s,h,_,target⟩ := routineCall c row fn strong use index 0 ok before
  obtain ⟨_,_,t,v,g,win,word⟩ := routinePointer c row fn strong load (same.trans index) 0 ok after
  have eq := Option.some.inj (h.symbol.symm.trans g.symbol)
  subst t
  have resolved : resolveWith policy.dynamicWeak scope s = some v := (resolveWith_iff ..).mpr win
  exact ⟨s,h,by rw [target,resolved,word]; rfl⟩

end LinkReference.Dynamic.Libc
