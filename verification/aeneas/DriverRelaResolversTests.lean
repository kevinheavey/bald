import DriverRelaResolversTable

/-! Exercise the translated table and iterator together. The section
global shares a resolver with a local key. The script is a separate row. -/
open Aeneas Aeneas.Std Result bald_iplt_table bald_got_key
namespace DriverRelaResolvers.Tests

local instance : SharedTypes.Foreign Unit := SharedTypes.units Unit

private def global (definition : SharedTypes.bald_resolve_types.Definition) :
    SharedTypes.bald_resolve_types.Global (σ := Unit) :=
  ⟨(),0#u32,definition,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private def sources : Sources Unit where
  globals := .from [global .LinkerDefined,global .WeakUndef,
    global (.Section ⟨4#u32,8#u32⟩)] (by simp; scalar_tac)
  sectionValue o := if o.file.val == 4 && o.sym.val == 8 then some 0xffffffffffffffff#u64 else none
  script _ := some 0x8000000000001234#u64

private def observe (keys : List GotTarget) : Option (List (List Nat)) := do
  let empty : IpltTable := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
  let .ok t := (keys.foldlM (fun t k => do let (_,u) ← IpltTable.try_add t k; ok u) empty).match | none
  let v ← finish sources t
  let .ok rows := (writer ⟨32#u64,8#u64⟩ (alloc.vec.Vec.deref v)).match | none
  some (rows.map DriverIpltRela.fields)

private def owner := GotTarget.Global 2#u32
private def script := GotTarget.Global 0#u32
private def aliasKey := GotTarget.Local 4#u32 8#u32

#guard observe [] == some []
#guard observe [owner,script,owner,aliasKey] == some
  [[32,37,0xffffffffffffffff],[40,37,0x8000000000001234],[48,37,0xffffffffffffffff]]
#guard observe [script,owner] != observe [owner,script]
#guard observe [owner,.Global 1#u32,script] == none
#guard observe [owner,.Global 3#u32] == none
#guard observe [.Local 4#u32 9#u32] == none

end DriverRelaResolvers.Tests
