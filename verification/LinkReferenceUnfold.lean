import LinkReferenceCommand
import SystemLinkCompareFold

/-! Another linker can fold more or fewer sections than we do. So a comparison
plans the link without folding, and allows what the command allows. -/
namespace LinkReference.Command

def Job.unfolded (j : Job) : Job := {j with finish := {j.finish with icf := none}}

def Job.folding (j : Job) : Option SystemLink.Compare.Folding :=
  j.finish.icf.map fun all => {all, keep := j.finish.keepUnique.map CoreLink.spell}

end LinkReference.Command
