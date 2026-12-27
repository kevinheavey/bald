import DriverSlotPair

/-! The x86-64 record_got_need flag, including split scans merged by OR.
This models the flag operations of SlotNeeds and ScanEnd. Matching the
observed chunks to the Rust scan remains a separate obligation. -/
namespace LinkReference.Equivalence.DriverSlotPair
open DriverPCNumber.Examples (chosen pc32 allRows)
open DriverRouteEvidence (noRelaxable noRelaxable_of_scans)
open DriverPositiveExample.PC (files)
open DriverRouteEvidence.Witness (args)

abbrev Row := Nat × Nat × Nat × SystemLink.Reloc

/-- The flag is set before checking whether the instruction can be rewritten. -/
def relaxable (row : Row) : Bool :=
  [9,41,42,43,46,49].contains row.2.2.2.code

/-- A file can be split into several chunks, including empty chunks. -/
def flags (work : List (List (List Row))) : List Bool :=
  work.map fun chunks => chunks.any fun rows => rows.any relaxable

/-- For this negative property a subset suffices, even for a scan that
filters out dead sections. Coverage of the live use is proved separately. -/
theorem clear {work : List (List (List Row))}
    (source : work.flatten.flatten ⊆ DriverPCNumber.numbered chosen) :
    ∀ b ∈ flags work, b = false := by
  intro b mem
  obtain ⟨chunks,h,rfl⟩ := List.mem_map.mp mem
  apply Bool.eq_false_iff.mpr
  intro set
  obtain ⟨rows,m,hit⟩ := List.any_eq_true.mp set
  obtain ⟨r,n,yes⟩ := List.any_eq_true.mp hit
  have row := source (List.mem_flatten.mpr ⟨rows,List.mem_flatten.mpr ⟨chunks,h,m⟩,n⟩)
  rw [allRows,List.mem_singleton] at row
  subst r
  contradiction

/-- No restriction on wide symbols or the relaxation option is needed. -/
theorem got {work : List (List (List Row))} {r : DriverLastHint.Report}
    (source : work.flatten.flatten ⊆ DriverPCNumber.numbered chosen)
    (collect : r.noRelaxableAddresses = noRelaxable (flags work)) :
    r.relax = true → r.noRelaxableAddresses = false → r.wideSymbols = false := by
  rw [collect,noRelaxable_of_scans (clear source)]
  intro _ impossible
  contradiction

/-- Feed first-round assignment straight into Ready. Only the undefined
gate and the other layout conditions remain after accounting for GOT. -/
theorem firstReady {i : Between} {c : LinkRoutes.Calls i.types} {p a sel extra kept}
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : m.invocation = .driver "ld.bfd")
    (choice : Chose m files args sel extra kept p)
    (defined : c.undefined p.settings p.files p.binding p.live = some ())
    (policy : DriverLastHint.Policy c p)
    (assigned : LinkRoutes.Stage.addresses c p c.first = some a)
    {work : List (List (List Row))}
    (source : work.flatten.flatten ⊆ DriverPCNumber.numbered chosen)
    (collect : (policy.report a).noRelaxableAddresses = noRelaxable (flags work))
    (exe : policy.setting.shared = false) (fixed : policy.setting.moves = false)
    (staticInfo : (policy.report a).dynamicInfo = false)
    (noGenerated : (policy.report a).generatedPltUnwind = false)
    (low : ∀ x ∈ (policy.report a).image.places, x.addr + x.size < DriverLastHint.limit)
    (fits : ∀ n, (policy.report a).rows = some n → n = (policy.report a).reserved) :
    ∃ t f, Ready (driven c) m files args sel extra kept p t (c.sections f,a) :=
  DriverLastHint.ready policy ⟨exe,fixed,staticInfo,noGenerated,low,got source collect,fits⟩
    assigned choice defined fun t _ => sound gnu choice t

#print axioms clear
#print axioms got
#print axioms firstReady
end LinkReference.Equivalence.DriverSlotPair
