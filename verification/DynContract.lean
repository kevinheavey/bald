import DynGroup

namespace Relr.Dynamic

open Elf
variable {root : Source} {libs : List Source}

/-- Start with a linked Verneed header and a physical Vernaux reached by
following the auxiliary links. Even a mandatory need with no live symbol
uses reaches a named provider. Compatibility mode admits the specific
exception where that provider has no definition table. -/
theorem version_compat {dw : Bool} (p : Program root libs dw) {o : Dso} (ho : o ∈ p.objects)
    {addr off i q : Nat}
    (header : VersionTable.Linked o.src.bytes o.dir.ss o.dir.ts 0x6ffffffe 16 addr)
    (mapped : Mapping.mapRange o.dir.ss o.src.bytes.size addr 16 = some off)
    (inside : i < number o.src.bytes (off+2) 2)
    (path : VersionTable.AuxPath o.src.bytes o.dir.ss 16
      (addr + number o.src.bytes (off+8) 4) i q)
    (mandatory : number o.src.bytes (q+4) 2 = 0) :
    ∃ dep ∈ o.node.needed, ∃ provider ∈ p.objects,
      provider.node.soname = canonical p.rewrites o dep ∧
      ∃ req : VersionTable.Alias,
        req.addr = addr ∧ req.ordinal = i ∧ req.provider = some dep ∧
        VersionTable.IsRequirement o.src.bytes o.dir.ss o.dir.strs req dep off ∧
        ((∃ defn : VersionTable.Alias, defn.name = req.name ∧ defn.provider = none ∧
            VersionTable.Origin provider.src.bytes provider.dir.ss provider.dir.ts provider.dir.strs defn) ∨
          (p.strict = false ∧ provider.dir.ts.lookup 0x6ffffffc = none)) := by
  have linked := (program_sound p).2.2 o ho
  obtain ⟨t,cert,_,origins,covers⟩ := linked.input.version
  obtain ⟨a,ha,atAddr,ordinal,hasName⟩ := covers.requirements addr off header mapped i inside
  have origin := origins a ha
  cases provider : a.provider with
  | none => contradiction
  | some n =>
    simp only [VersionTable.Origin, provider, atAddr, mapped, Option.some.injEq] at origin
    obtain ⟨_,pos,rfl,req⟩ := origin
    have strong : a.weak = false := by
      obtain ⟨aux,walk,_,_,flags,_⟩ := VersionTable.vernaux req
      rw [atAddr,ordinal] at walk
      have same := (VersionTable.aux_exact.mpr walk).symm.trans (VersionTable.aux_exact.mpr path)
      rw [Option.some.inj same,mandatory] at flags
      cases h : a.weak with
      | false => rfl
      | true => simp [h] at flags
    have need := (cert.required false n a.name).mpr ⟨a,ha,strong,provider,rfl⟩
    obtain ⟨dep,x,hx,owner,decision⟩ := linked.mandatory n a.name need
    refine ⟨n,dep,x,hx,owner,a,atAddr,ordinal,provider,req,?_⟩
    rcases decision with definition | omitted
    · obtain ⟨_,other,_,src,_⟩ := (indexed x).version
      obtain ⟨b,hb,localDef,name⟩ := (other.defined a.name).mp definition
      exact .inl ⟨b,name,localDef,src b hb⟩
    · exact .inr omitted

/-- In strict mode, every mandatory requirement matches an actual
same-name Verdef. The request and definition indices remain file-local. -/
theorem version_contract {dw : Bool} (p : Program root libs dw) (strict : p.strict = true)
    {o : Dso} (ho : o ∈ p.objects) {addr off i q : Nat}
    (header : VersionTable.Linked o.src.bytes o.dir.ss o.dir.ts 0x6ffffffe 16 addr)
    (mapped : Mapping.mapRange o.dir.ss o.src.bytes.size addr 16 = some off)
    (inside : i < number o.src.bytes (off+2) 2)
    (path : VersionTable.AuxPath o.src.bytes o.dir.ss 16
      (addr + number o.src.bytes (off+8) 4) i q)
    (mandatory : number o.src.bytes (q+4) 2 = 0) :
    ∃ dep ∈ o.node.needed, ∃ provider ∈ p.objects,
      provider.node.soname = canonical p.rewrites o dep ∧
      ∃ req defn : VersionTable.Alias,
        req.addr = addr ∧ req.ordinal = i ∧ req.provider = some dep ∧
        VersionTable.IsRequirement o.src.bytes o.dir.ss o.dir.strs req dep off ∧
        defn.name = req.name ∧ defn.provider = none ∧
        VersionTable.Origin provider.src.bytes provider.dir.ss provider.dir.ts provider.dir.strs defn := by
  obtain ⟨n,dep,x,hx,owner,a,atAddr,ordinal,provider,req,outcome⟩ :=
    version_compat p ho header mapped inside path mandatory
  obtain ⟨b,hb⟩ := outcome.resolve_right (by simp [strict])
  exact ⟨n,dep,x,hx,owner,a,b,atAddr,ordinal,provider,req,hb⟩

end Relr.Dynamic
