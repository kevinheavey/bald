import LinkReferenceCommand
import SystemLinkCompareFold

/-! Another linker can fold more or fewer sections than we do. So a comparison
plans the link without folding, and allows what the command allows. -/
namespace LinkReference.Command

/-- For a comparison that also writes our own file. -/
def Job.separate (j : Job) : Job := {j with finish := {j.finish with icf := none}}

/-- It writes no file, so it does not have to remember debug information. -/
def Job.unfolded (j : Job) : Job := {j.separate with finish := {j.separate.finish with loadedOnly := true}}

def Job.folding (j : Job) : Option SystemLink.Compare.Folding :=
  j.finish.icf.map fun all => {all, keep := j.finish.keepUnique.map CoreLink.spell}

end LinkReference.Command
