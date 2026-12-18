-- Movement contract checked by aeneas/control/Movement and aeneas/LinkAdoptionRefines.
namespace LinkAdoption.Mir

inductive Request where
  | rounds | promotion | required | lookup
  deriving DecidableEq, Repr

inductive Budget where
  | unreadable | objects | bytes | iterate
  deriving DecidableEq, Repr

inductive Loop where
  | again | error | done
  deriving DecidableEq, Repr

inductive Action where
  | skip | replace | error | append
  deriving DecidableEq, Repr

def objects (image : Nat) (rust : Bool) :=
  min 2048 (max 64 ((image / 2^20) / (if rust then 40 else 12)))

def bytes (image : Nat) (rust : Bool) :=
  max (image / (if rust then 64 else 48))
    (if rust then 5 * 2^20 else 1 * 2^20)

def request (rounds : Nat) (promote ordinary x86 pie dynamic seen complete direct required : Bool) : Request :=
  (if rounds == 3 then .rounds else (if promote then (if ordinary then (if !x86 then .promotion else (if pie then .promotion else (if dynamic then .promotion else (if seen then .promotion else (if complete then (if direct then (if required then .required else .lookup) else .promotion) else .promotion))))) else .promotion) else (if required then .required else .lookup)))

def finish (rounds : Nat) (failed : Bool) : Option Nat :=
  (if failed then none else some (rounds + 1))

def tooLarge (amount maximum : Nat) : Bool :=
  (if decide (amount > maximum) then true else false)

def budget (unreadable : Bool) (count amount image : Nat) (rust : Bool) : Budget :=
  let tooMany := decide (count > objects image rust)
  let tooLarge := tooLarge amount (bytes image rust)
  (if unreadable then .unreadable else (if tooMany then .objects else (if tooLarge then .bytes else .iterate)))

def loop (item failed : Bool) : Loop :=
  (if item then (if failed then .error else .again) else .done)

def action (whole rel held oldError parseError : Bool) (lengthAfterPush : Nat) : Action :=
  let over := decide (lengthAfterPush > 2048)
  (if whole then .skip else (if !rel then .skip else (if held then (if oldError then .error else .replace) else (if parseError then .error else (if oldError then .error else (if over then .error else .append))))))

end LinkAdoption.Mir
