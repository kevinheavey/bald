import DriverScopeDisk
import DriverUnifiedScopeBinding

/-! In the regular-offer Calls model both callers bind alike. This
comparison stops at binding, before any live relocation check. -/
namespace LinkReference.Equivalence.DriverScopeDisk
open CoreLink LinkRoutes DriverPositiveExample DriverGnuDomain
open DriverUnifiedScope (InputKind classify snapshot inhabited recognized)
open DriverRouteEvidence.Witness (args o1)
open DriverTwicePair DriverTwicePair.Model
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem Reads.objects {d k} (h : Reads d k) :
    Ideal.objects (stages o1.multiple) d args = some [objectA k,SystemExample.b] := by
  have raw : Ideal.raw (stages o1.multiple) d args =
      some [("a.o",first k),("b.o",LinkShared.second)] := by
    change (["a.o","b.o"] : List String).mapM (fun p => (d.read p).map (p,·)) = _
    simp only [List.mapM_cons,h.readA,h.readB]
    rfl
  unfold Ideal.objects
  rw [raw]
  change [("a.o",first k),("b.o",LinkShared.second)].mapM parse = _
  have a : SystemLink.ObjectFile.read "a.o" (first k) = .ok (objectA k) := by
    cases k
    · exact PC.read_a
    · exact Clash.read_a
    · exact MissingPair.read_a
  simp only [List.mapM_cons,parse,a,SystemExample.read_b]
  rfl

theorem bindingCases {d xs} (h : Scope d xs) :
    Ideal.binding (stages o1.multiple) d xs =
      if classify d = .repeated then none else some (walk o1.multiple (rows [PC.a,SystemExample.b])) := by
  obtain ⟨rfl,k,r⟩ := h
  have old := DriverUnifiedScope.bindingCases (inhabited k)
  rw [recognized] at old
  rw [show argv true ["a.o","b.o"] = args from rfl,r.kind,← old,
    checked r.objects,checked (original k).objects]

#print axioms Reads.objects
#print axioms bindingCases
end LinkReference.Equivalence.DriverScopeDisk
