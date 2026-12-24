import SystemLinkMeaningOwn
import SystemLinkCompare

/-! Where another linker put everything, for the check of `Meaning.Means`. The comparison searches, and nothing depends on how:
the check looks at every place itself. -/
namespace SystemLink.Meaning
open Std Relr.Elf

/-- The places in a file that agrees with a plan. -/
def ofAgreement {x : Image} {b : ByteArray} {f : Option Compare.Folding} (a : Compare.Agreement x b f) (p : Selection) : Places :=
  let count := Compare.count a.view b
  { base := a.report.sections.fold (fun m i base => m.insert (x.plan.atoms[i]!.file,x.plan.atoms[i]!.data.index) base) {}
    edge := a.report.edges, row := exportRows p a.view b count, count, startup := a.startup }

end SystemLink.Meaning
