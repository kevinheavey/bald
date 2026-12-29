import DriverNoGrowPair
import DriverScopeJoin

/-! The stripped pair has no input parts for GCC's legacy lists. This is
a property of selection, even for zero-sized parts. It holds at every
address projection of the native writer and needs no room packing. -/
namespace LinkReference.Equivalence.DriverImageWalked
open SystemLink SystemLink.Meaning
open DriverPositiveExample DriverScopeJoin
open DriverNoGrowPair (allocated positions selection survives objects)
open DriverProductionObserve (Native Output)
open DriverFreshExits (argv)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def families := [".tm_clone_table",".ctors",".dtors",".jcr"]

/-- Inspect the input section headers at the surviving file and section
ordinals. Include zero-sized parts such as both BSS sections. -/
theorem names :
    (allocated #[PC.a,SystemExample.b]).map (fun s =>
      PC.program.link.source.files[s.1]!.sections[s.2]!.name) =
      [".text",".data",".bss",".text",".data",".bss"] := by
  rw [positions,objects]
  kernel_rfl

theorem absent {extra} (allowed : PC.program.allows extra = true) :
    ∀ a ∈ (PC.program.grown extra).atoms, a.data.name ∉ families := by
  rw [(selection.unique {} extra).mp allowed,selection.unchanged {} DriverNoGrowPair.plain]
  intro a mem
  have kept := (survives a.file a.data.index).mp
    (DriverNoGrowth.mem_sections.mpr ⟨a,mem,rfl⟩)
  have source := (selection.source a mem).2
  have listed : a.data.name ∈ (allocated #[PC.a,SystemExample.b]).map (fun s =>
      PC.program.link.source.files[s.1]!.sections[s.2]!.name) :=
    List.mem_map.mpr ⟨_,kept,source⟩
  rw [names] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h|h|h|h|h|h <;> rw [h] <;> decide

theorem ofAbsent {p : Selection} (none : ∀ a ∈ p.atoms, a.data.name ∉ families)
    (w : Meaning.Places) (f : File) : (Case.mk p w f).walked = true := by
  apply List.all_eq_true.mpr
  intro name mem
  have empty : (List.range p.atoms.size).filter (fun i => p.atoms[i]!.data.name == name) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have lt := List.mem_range.mp hi
    rw [getElem!_pos p.atoms i lt,beq_iff_eq]
    intro eq
    exact none _ (Array.getElem_mem lt) (eq.symm ▸ mem)
  dsimp only
  rw [empty]
  rfl

/-- Supply the sixth Layout field in Image.fields at its original Case. -/
theorem layout {extra} (allowed : PC.program.allows extra = true)
    (w : Meaning.Places) (f : File) :
    let c : Case := ⟨PC.program.grown extra,w,f⟩
    c.listed = true → c.apart = true → c.required = true → c.enters = true →
    c.ranges = true → c.headers = true → c.stepped = true → c.pages = true →
    DriverOwesJoin.Layout c :=
  fun listed apart required enters ranges headers stepped pages =>
    ⟨listed,apart,required,enters,ranges,ofAbsent (absent allowed) w f,headers,stepped,pages⟩

/-- The disk selects this program under ld.bfd. Read the very bytes
returned by the caller, with startup taken from its assigned addresses.
No agreement with a reference placement or output is required. -/
theorem production {T : LinkRoutes.Types} {ε G P R D L : Type}
    {r : Native T ε G P R D L} {u : Caller r} {front : DriverProductionRoot.Front T}
    {t : LinkRoutes.Calls T} {fs : CoreLink.Files} (e : Execution u front t fs)
    (reads : DriverScopeDisk.Reads fs .caller)
    {a d} (bound : r.bind e.pop = .ok a) (checked : r.diagnose e.pop a = .ok d)
    (o : Output r e.prep a d) (places : T.Addresses → Meaning.Places)
    {extra} (allowed : PC.program.allows extra = true)
    (headers : DriverOpenStatic.Headers o.jobs.image) {start : Nat}
    (empty : (places o.plan.addresses).startup = some (start,start)) :
    AsksSystemFor (.driver "ld.bfd") fs argv PC.program ∧
    u.run fs argv = .ok o.jobs.image ∧
    ∃ f, File.open o.jobs.image (places (r.addresses o.native)).startup = .ok f ∧
      f.bytes = o.jobs.image ∧
      (Case.mk (PC.program.grown extra) (places (r.addresses o.native)) f).walked = true := by
  obtain ⟨f,opened,bytes,_⟩ := headers.opened start
  rw [o.addresses,empty]
  exact ⟨(DriverScopeDisk.original .caller).asks reads PC.bfd.1,
    (e.image bound checked o).1,f,opened,bytes,ofAbsent (absent allowed) _ f⟩

#print axioms absent
#print axioms layout
#print axioms production
end LinkReference.Equivalence.DriverImageWalked
