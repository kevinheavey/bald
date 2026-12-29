/-! rustc 1.100 control for the section branch of DriverImageEnters.finish.
Pass the MIR of layout-assign-finish, output-header-layout and
output-program-headers in that order. Check operands within the named
functions, not whole-function behavior, reachability or aliasing. -/
namespace DriverImageEnters.Mir

private def body (mir name : String) : Option String := do
  let [_,rest] := mir.splitOn ("\nfn " ++ name ++ "(") | none
  (rest.splitOn "\n}").head?

private def containsOnce (s : String) (parts : List String) : Bool :=
  parts.all fun p => (s.splitOn p).length == 2

def check (layout handoff headers : String) : Bool := Id.run do
  let some finish := body layout "finish" | return false
  let some callback := body layout "finish::{closure#3}" | return false
  let some defined := body layout "defined" | return false
  let some address := body layout "address" | return false
  let some of_ := body handoff "of" | return false
  let some elf := body headers "elf_header" | return false
  return containsOnce finish [
    "_6 = copy (_2.2: &bald_resolve_types::Resolution<'_>);",
    "_50 = copy ((*_315).2: &[u8]);", "_52 = copy ((*_317).3: bool);",
    "_105 = Resolution::<'_>::lookup_idx(copy _6, copy _50) -> [return: bb29,",
    "_107 = &(_7.2: bool);",
    "{ resolution: copy _6, opts__lld: move _107, dsos: copy _5 };",
    "_104 = Option::<GlobalId>::and_then::<u64,", ">(move _105, move _106) -> [return: bb30,",
    "_109 = discriminant(_104);\n        switchInt(move _109) -> [0: bb31, 1: bb32,",
    "bb32: {\n        _110 = copy ((_104 as Some).0: u64);\n        _108 = address(copy _110, copy _52)",
    "_298 = copy _108;", "entry_addr: move _298,", "image: move _294,"] &&
  containsOnce callback [
    "_4 = &((*_10).4: std::vec::Vec<bald_resolve_types::Global<'_>>);",
    "_5 = GlobalId::index(copy _2)", "as Index<usize>>::index(move _4, move _5)",
    "_7 = &((*_11).5: bald_resolve_types::GlobalValues);",
    "_6 = GlobalValues::get(move _7, copy _2)", "_0 = defined::<",
    ">(copy _3, move _6, move _8, move _9)"] &&
  containsOnce defined [
    "_5 = discriminant(((*_1).2: bald_resolve_types::Definition));",
    "switchInt(move _5) -> [0: bb2,",
    "bb2: {\n        _0 = bald_resolve_types::Global::<'_>::value(copy _1, copy _2)"] &&
  containsOnce address ["switchInt(copy _2) -> [0: bb2,", "bb2: {\n        _0 = copy _1;"] &&
  containsOnce of_ ["_13 = copy (((*_1).6: bald_layout_types::ImageLayout).8: u64);",
    "entry_addr: move _13,"] &&
  containsOnce elf ["_52 = copy ((*_1).8: u64);","e_entry: move _52,",
    "_0 = Result::<Ehdr, anyhow::Error>::Ok(move _47);"]

end DriverImageEnters.Mir

open DriverImageEnters.Mir in
def main (args : List String) : IO Unit := do
  let [l,h,e] := args | throw (IO.userError "expected finish, handoff and program headers MIR")
  let layout ← IO.FS.readFile l
  let handoff ← IO.FS.readFile h
  let headers ← IO.FS.readFile e
  unless check layout handoff headers do throw (IO.userError "entry path differs")
  for (src,dst) in [("lookup_idx(copy _6, copy _50)", "lookup_idx(copy _6, copy _51)"),
      ("get(move _7, copy _2)", "get(move _7, copy _5)"),
      ("address(copy _110, copy _52)", "address(copy _110, copy _51)"),
      ("_298 = copy _108;", "_298 = copy _28;"),
      ("ImageLayout).8: u64", "ImageLayout).2: u64"),
      ("e_entry: move _52,", "e_entry: move _53,")] do
    if check (layout.replace src dst) (handoff.replace src dst) (headers.replace src dst) then
      throw (IO.userError s!"mutation accepted at {src}")
  IO.println "Entry operands match, six mutations rejected"
