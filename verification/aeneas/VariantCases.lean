import Variants

/-! These observations execute the Rust methods independently of the
specification. A failed Aeneas computation cannot count as a refusal. -/
open Aeneas Aeneas.Std Result variants
namespace Wasm.Offers

abbrev Event := Std.U32 × Bool × Bool × Bool

def offer (c : Std.U32) (weak : Bool) : Event := (c,false,true,weak)
def call (c : Std.U32) (weak : Bool) : Event := (c,true,false,weak)
def indirect (c : Std.U32) (weak : Bool) : Event := (c,false,false,weak)

def run (events : List Event) : Option (Bool × Nat × Nat) :=
  let trace := do
    let v ← new
    let w ← events.foldlM (fun v (c,direct,defn,weak) => submit v c direct defn weak) v
    let required ← demand w
    ok (required,w.primary.val,w.variants.val.length)
  match trace.match with
  | .ok result => some result
  | _ => none

def demandable := [offer 0#u32 false,call 1#u32 false]
def X62 := run (demandable ++ [offer 1#u32 true])
def X62.search := run [offer 7#u32 false,offer 8#u32 false]
def X62.merge := run [call 0#u32 true,call 1#u32 false]
def X62.rewrite := run (demandable ++ [offer 1#u32 false])
def X62.query := run [indirect 8#u32 false]

end Wasm.Offers
open Wasm.Offers
