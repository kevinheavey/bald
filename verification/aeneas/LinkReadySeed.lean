import LinkReadyQuery

/-! The constructor and binding fold are in separate Rust
translations. Preserve every field when crossing that boundary.
The binding code keeps only the pointer identity. Its address is
arbitrary. No pointer dereference is made in this representation. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

abbrev NameAddress := Binding.Bytes → Std.Usize

def selectorInput (addr : NameAddress) (g : Globals.bald_resolve_types.Global) : Result Global :=
  match g.def, g.lost_copy with
  | .WeakUndef, .None => ok
    { name_start := ⟨addr g.name_start.bytes⟩
      name_len := g.name_len
      strong := g.strong
      «def» := .WeakUndef
      rank := g.rank
      undef_type := g.undef_type
      visibility := g.visibility
      tls := g.tls
      lost_copy := .None
      version_alias := g.version_alias
      variant_cc := g.variant_cc
      unique := g.unique }
  | _, _ => fail .panic

def initialInput (addr : NameAddress) (word : Binding.Bytes) : Global :=
  ⟨⟨addr word⟩,Keys.narrow word.val.length,0#u32,.WeakUndef,0#u8,0#u8,
    0#u8,0#u8,.None,false,false,0#u8⟩

theorem initial_fields (addr : NameAddress) (word : Binding.Bytes) :
    selectorInput addr (GlobalValue.initial word) = ok (initialInput addr word) := rfl

def byName (select : SelectorFn) (r : Request) (j : Job) (l : Layout)
    (addr : NameAddress) (word : Binding.Bytes) : Result (Option Destination) := do
  let init ← Globals.bald_resolve_types.Global.impl.undefined word
  let borrowed ← Globals.bald_resolve_types.Global.impl.name init
  let g ← selectorInput addr init
  ok (decision select j l g (nameQuery r j borrowed))

theorem by_name (select : SelectorFn) (r : Request) (j : Job) (l : Layout)
    (addr : NameAddress) {word : Binding.Bytes} (small : word.val.length < 2^32) :
    byName select r j l addr word =
      ok (decision select j l (initialInput addr word) (nameQuery r j word)) := by
  rw [byName,GlobalValue.undefined_global small,bind_ok,(GlobalValue.initialized_name small).2.1,
    bind_ok,initial_fields,bind_ok]

end LinkReference.Batch
