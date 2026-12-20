module
public import ResolveTarget.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def core.option.Option.Insts.CoreCloneClone.clone {T : Type _} (inst : core.clone.Clone T)
    (x : Option T) : Result (Option T) := do
  match x with
  | none => ok none
  | some y =>
    let value ← inst.clone y
    ok (some value)

def core.option.Option.impl.or {T : Type _} (x y : Option T) : Result (Option T) :=
  ok (x.or y)

/-- The linker tests a fixed table of byte strings before calling the
data escape callback. No string conversion is performed on the input. -/
def bounds.data_bound (bytes : Slice Std.U8) : Result Bool :=
  let names := ["__data_start", "_edata", "edata", "__bss_start", "_end", "end",
    "__DATA_BEGIN__", "__SDATA_BEGIN__", "__BSS_END__"]
  ok (names.any fun s => s.toList.map Char.toNat == bytes.val.map (·.val))
