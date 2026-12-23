import ResolveBinding

/-! A weak and then a strong reference to a name without one. -/
open Aeneas Aeneas.Std Result bald_resolve_binding
namespace ReferenceStateCases

instance : Foreign Unit where
  type0 := Unit
  function0 _ := ok ()

/-- The TLS record and the stored demand. -/
def twice : Nat × Nat :=
  match (do
    let g ← bald_resolve_types.Global.undefined (Slice.from [] (by simp))
    let types : bald_resolve_shard_state.undefined.UndefinedTypes := ⟨alloc.vec.Vec.new _⟩
    let (types,g,touched) ← observe_reference false types 0#u32 g ⟨4#u32,0#u8,true⟩ (alloc.vec.Vec.new _)
    let (_,g,_) ← observe_reference false types 0#u32 g ⟨5#u32,0#u8,false⟩ touched
    ok (g.tls.val,g.strong.val)).match with
  | .ok r => r
  | _ => (0,0)

def ReferencePlain := twice
def ReferenceFast := twice
def ReferenceWeak := twice

end ReferenceStateCases
