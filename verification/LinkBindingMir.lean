-- Ordinary binding contract. LinkBindingRefines proves it against the Aeneas translation.
namespace LinkBinding.Mir

inductive Rank where
  | undef | weak | strong
  deriving DecidableEq, Repr

structure Update where
  incoming : Bool
  rank : Nat
  unique : Nat
  displaced : Bool
  queried : Bool
  collision : Option Bool
  deriving DecidableEq, Repr

def select (prior : Rank) (weak _lld allow _extracted earlier fileDemand : Bool) : Update :=
  match prior, weak with
  | .undef, false =>
    if fileDemand then
      ⟨true, 3, 0, true, false, none⟩
    else
      ⟨true, 3, 0, false, false, none⟩
  | .undef, true =>
    if fileDemand then
      ⟨true, 1, 0, true, false, none⟩
    else
      ⟨true, 1, 0, false, false, none⟩
  | .weak, false =>
    ⟨true, 3, 0, true, false, none⟩
  | .weak, true =>
    if earlier then
      ⟨true, 1, 0, true, true, none⟩
    else
      ⟨false, 1, 0, false, true, none⟩
  | .strong, false =>
    if allow then
      if earlier then
        ⟨true, 3, 0, false, true, none⟩
      else
        ⟨false, 3, 0, false, true, none⟩
    else
      ⟨false, 3, 0, false, false, some false⟩
  | .strong, true =>
    ⟨false, 3, 0, false, false, none⟩

end LinkBinding.Mir
