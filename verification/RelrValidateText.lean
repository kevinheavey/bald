import Lean
import RelrValidateEdit

/-!
Independent round trip for the standalone history proofs. Aeneas does
the translation. Here the kernel checks the existing block certificates
against the complete, unmodified lines printed by the workspace rustc.
Run from the directory containing fresh elf.mir and relr.mir.
-/
open Lean Elab Term Relr.Validate
set_option maxRecDepth 6000

-- Numeric projections in the certificates refer to this field order.
private def layout (source decl fields : String) : IO Unit := do
  let [_, rest] := source.splitOn ("\n" ++ decl ++ " {\n") | throw (IO.userError decl)
  let body :: _ :: _ := rest.splitOn "\n}" | throw (IO.userError decl)
  let actual := String.intercalate " " ((body.splitOn "\n").map (·.trimAscii.toString))
  unless actual == fields do throw (IO.userError s!"unexpected fields in {decl}")

run_cmd do
  let elf := include_str "../crates/bald-elf-replace-elf/src/lib.rs"
  let relr := include_str "../crates/bald-elf-replace-relr/src/lib.rs"
  let edit := include_str "../crates/bald-elf-replace-relr/src/edit.rs"
  layout elf "pub struct Rela" "pub offset: u64, pub sym: u32, pub kind: u32, pub addend: i64,"
  layout elf "pub struct Writes" "copies: Vec<ImageCopy>, pub bytes: Vec<(u64, Vec<u8>)>,"
  layout relr "enum Route<'a>" "Packed { at: u64, record: &'a Rela }, Unpacked(&'a Rela),"
  layout edit "struct EditPlan" "places: Vec<u64>, other: Vec<Rela>, tags: Tags,"

-- Allow changes to the line/column span of an impl, never its path.
private def matchesName (expected name : String) : Bool := Id.run do
  let [pre, post] := expected.splitOn "@@" | return expected == name
  if !(name.startsWith pre && name.endsWith post) then return false
  let coords := ((name.drop pre.length).dropEnd post.length |>.toString).splitOn ":"
  return coords.length == 4 && coords.all fun s => s.trimAscii.toString.toNat?.isSome

private def declaration (s : String) : Bool := Id.run do
  let x := s.trimAscii.toString
  if x == "}" then return true
  if x.startsWith "scope " && x.endsWith " {" then
    return ((x.drop 6).dropEnd 2 |>.toString).toNat?.isSome
  if x.startsWith "debug " && x.endsWith ";" then return (x.splitOn " => ").length == 2
  if !(x.startsWith "let " && x.endsWith ";") then return false
  let localName := ((x.drop (if x.startsWith "let mut " then 8 else 4)).toString.splitOn ": ").head!
  return localName.startsWith "_" && (localName.drop 1).toString.toNat?.isSome

private def readBody (file name signature : String) : IO (List String) := do
  let text ← IO.FS.readFile file
  let candidates := (text.splitOn "\nfn ").drop 1 |>.filter fun f =>
    matchesName name (f.splitOn "(").head!
  let [f] := candidates | throw (IO.userError s!"expected one definition of {name}")
  let body :: _ :: _ := f.splitOn "\n}" | throw (IO.userError s!"missing end of {name}")
  let lines := (body.splitOn "\n").filter (!·.isEmpty)
  let head :: rest := lines | throw (IO.userError name)
  unless head == (f.splitOn "(").head! ++ signature ++ " {" do
    throw (IO.userError s!"unexpected signature {head}")
  let locals := rest.takeWhile (· != "    bb0: {")
  unless locals.all declaration && locals.length < rest.length do
    throw (IO.userError s!"unexpected text before bb0 in {name}")
  return rest.drop locals.length

elab "rust_body " file:str fnName:str sig:str : term => do
  let lines ← readBody file.getString fnName.getString (sig.getString.replace "@predicate@" closureId)
  Meta.mkListLit (mkConst ``String) (lines.map mkStrLit)

def packText := rust_body "relr.mir" "packable" "(_1: &Rela, _2: u32) -> bool"
def keepText := rust_body "relr.mir" "retained" "(_1: u64, _2: &impl Fn(u64) -> bool) -> Option<u64>"
def routeText := rust_body "relr.mir" "route"
  "(_1: &Rela, _2: u32, _3: &impl Fn(u64) -> Option<u64>) -> Option<Route<'_>>"
def predicateText := rust_body "relr.mir" "without_table::{closure#0}"
  "(_1: &mut @predicate@, _2: &Rela) -> bool"
def absentText := rust_body "relr.mir" "without_table" "(_1: bool, _2: &[Rela], _3: u32) -> Option<&[Rela]>"
def putText := rust_body "elf.mir" "<impl at crates/bald-elf-replace-elf/src/lib.rs:@@>::put"
  "(_1: &mut Writes, _2: u64, _3: Vec<u8>) -> ()"
def pushText := rust_body "relr.mir" "edit::<impl at crates/bald-elf-replace-relr/src/edit.rs:@@>::push"
  "(_1: &mut EditPlan, _2: Route<'_>, _3: &mut Writes) -> ()"

theorem text_pack : render packCode = packText := by rfl
theorem text_keep : render keepCode = keepText := by rfl
theorem text_route : render routeCode = routeText := by rfl
theorem text_predicate : render predicateCode = predicateText := by rfl
theorem text_absent : render absentCode = absentText := by rfl
theorem text_put : render putCode = putText := by rfl
theorem text_push : render pushCode = pushText := by rfl

-- Each changed instruction or edge must invalidate its own certificate.
elab "changed " txt:ident before:str after:str : term => do
  let some e := (← getConstInfo txt.getId).value? | throwError "expected a definition"
  let some (ty, xs) := e.listLit? | throwError "expected a list of lines"
  let lines ← xs.mapM fun x => do
    let .lit (.strVal line) := x | throwError "expected a literal line"
    return line
  unless ((String.intercalate "\n" lines).splitOn before.getString).length == 2 do
    throwError "missing or ambiguous mutation"
  Meta.mkListLit ty (lines.map fun x => mkStrLit (x.replace before.getString after.getString))

example : render packCode ≠ changed packText "BitAnd(move _8, const 1_u64)" "BitAnd(move _8, const 2_u64)" := by
  rw [text_pack]
  decide
example : render keepCode ≠ changed keepText "Not(move _4)" "copy _4" := by rw [text_keep]; decide
example : render routeCode ≠ changed routeText "0: bb6, 1: bb7" "0: bb7, 1: bb6" := by rw [text_route]; decide
example : render predicateCode ≠ changed predicateText "move _3" "move _2" := by rw [text_predicate]; decide
example : render absentCode ≠ changed absentText "0: bb2, otherwise: bb1" "0: bb1, otherwise: bb2" := by
  rw [text_absent]
  decide
example : render putCode ≠ changed putText "copy _2, move _9" "const 0_u64, move _9" := by rw [text_put]; decide
example : render pushCode ≠ changed pushText "to_le_bytes" "to_be_bytes" := by rw [text_push]; decide
