import DriverUnifiedScope
import DriverTwicePairModel

/-! The regular-offer model can distinguish the duplicate at binding.
The two callers bind identically, even though one demands g instead of f.
This model has an inert suffix and makes no production execution claim. -/
namespace LinkReference.Equivalence.DriverUnifiedScope
open CoreLink LinkEvaluate DriverGnuDomain DriverPositiveExample
open DriverTwicePair DriverTwicePair.Model LinkRoutes
open DriverRouteEvidence.Witness (args o1)
open SystemExample (b read_b)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem renamedParsed : Ideal.objects (stages o1.multiple) MissingPair.files args =
    some [MissingPair.a,b] := by
  -- Identify the inputs before mapping parse, so conversion need not run the ELF reader.
  have raw : Ideal.raw (stages o1.multiple) MissingPair.files args =
      some [("a.o",MissingPair.first),("b.o",LinkShared.second)] := by rfl
  refine (congrArg (fun xs : Option (List (String × ByteArray)) =>
    xs >>= List.mapM parse) raw).trans ?_
  rw [Option.bind_eq_bind,Option.bind_some]
  simp only [List.mapM_cons,parse,MissingPair.read_a,read_b]
  rfl

evaluated renamedOffers : List (Offer SystemLink.Claim) := (MissingPair.a.summary {}).offers.toList

theorem sameOffers : rows [MissingPair.a,b] = rows [PC.a,b] := by
  rw [callerRows]
  simp only [rows,List.map_cons,List.map_nil,renamedOffers_is,pair_offers.2]
  rfl

theorem bindingCases {fs xs} (h : Scope fs xs) :
    Ideal.binding (stages o1.multiple) fs xs =
      if classify fs = .repeated then none else some (walk o1.multiple (rows [PC.a,b])) := by
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · rw [show classify PC.files = .caller from recognized .caller]
    exact controls.2.2.1
  · rw [show classify Clash.files = .repeated from recognized .repeated]
    exact rejected
  · rw [show classify MissingPair.files = .renamed from recognized .renamed,
      checked renamedParsed,sameOffers,← checked pc_parsed]
    exact controls.2.2.1

#print axioms sameOffers
#print axioms bindingCases
end LinkReference.Equivalence.DriverUnifiedScope
