import Width

/-! Execute the extracted methods. Both an Aeneas failure and a Rust
error are distinct from either possible selection decision. -/
open Aeneas Aeneas.Std Result width
namespace Wasm.WidthCases

def run (target : Option Bool) (known : Bool) (id : Std.U8) (data : Slice Std.U8)
    (key : Str := toStr "linking") (body : Slice Std.U8 := toStr "\x02") :
    Option (Bool × Bool) :=
  let test := do
    let (.Ok (),scan) ← MemberWidth.section ⟨target,known⟩ id data | ok none
    let (.Ok (),state) ← scan.custom key body | ok none
    let yes ← state.matches
    ok (some (state.memory64,yes))
  match test.match with
  | .ok result => result
  | _ => none

def X120 := run (some false) false 5#u8 (toStr "\x01\x07")
def X120.defined := run (some false) false 5#u8 (toStr "\x01\x05\x01\x7f")
def X120.imports := run (some false) false 2#u8 (toStr "\x01\x01m\x01f\x02\x05")
def X120.clang := run (some false) false 2#u8 (toStr "\x01\x03env\x0f__linear_memory\x02\x05")
def X120.feature := run (some false) false 0#u8 (toStr "") (toStr "target_features")
  (toStr "\x01+\x08memory64")
def X120.linking := run (some false) true 0#u8 (toStr "\x07linking\x02")

end Wasm.WidthCases
open Wasm.WidthCases
