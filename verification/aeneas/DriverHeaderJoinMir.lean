import DriverHeaderJoin

/-! Replay the constructor slice on rustc 1.100 development MIR.
Run from the root with a dedicated CARGO_TARGET_DIR and absolute LEAN_PATH
for the oleans. Repeat for checks=true and checks=false.

    CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$checks CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$checks \
      cargo rustc --locked --lib --no-default-features -p bald-layout-assign-finish -- --emit=mir=$LEAN_PATH/$checks.mir
    cd verification/aeneas
    lean -DwarningAsError=true -o "$LEAN_PATH/DriverHeaderJoin.olean" DriverHeaderJoin.lean
    lean -DwarningAsError=true --run DriverHeaderJoinMir.lean "$LEAN_PATH/$checks.mir"

The trust boundary here is the printed MIR and its projection. Require
unique definitions, including a unique Layout Ok, within finish itself.
Check the incoming operands of the three call boundaries separately.
No control-flow reachability or alias analysis is implied. -/

namespace DriverHeaderJoin.Mir

def one : List String → Option String
  | [s] => some s
  | _ => none

def rhs (body : List String) (n : Nat) : Option String := do
  let start := s!"_{n} = "
  let line ← one (body.filter fun l => l.startsWith start &&
    (n != 0 || l.contains "::Ok("))
  guard (line.endsWith ";")
  return ((line.drop start.length).dropEnd 1).toString

def number (s : String) : Option Nat := do
  guard (s.startsWith "_")
  (s.drop 1).toString.toNat?

/-- Parse only the copy/move places in this slice. Erase the type
annotation and the shared dereference of the two options references. -/
def operand (raw : String) : Option Place := do
  let tag ← one (["move ", "copy ", "no_retag copy "].filter fun t => raw.startsWith t)
  let s := (raw.drop tag.length).toString
  if s.startsWith "_" then return [← number s]
  guard (s.startsWith "(" && s.endsWith ")")
  let inner := ((s.drop 1).dropEnd 1).toString
  let [p,ty] := inner.splitOn ": " | none
  guard (!ty.contains ") as " && !ty.contains ").")
  if p.startsWith "(*" then
    let [x,i] := (p.drop 2).toString.splitOn ")." | none
    return [← number x, ← i.toNat?]
  let [x,i] := p.splitOn "." | none
  return [← number x, ← i.toNat?]

def source (s : String) : Option Place := do
  for (idx,ty) in [(7,"PreparedImage"),(8,"PreparedScript")] do
    let key := s!"(_10.{idx}: bald_layout_assign_state::{ty})"
    if s.contains key then
      let [10,i] ← operand (s.replace key "_10") | none
      return [10,idx,i]
  operand s

def aggregate (s : String) (key : String) : Option Place := do
  let [_head,tail] := s.splitOn (" " ++ key ++ ": ") | none
  let some arg := (tail.splitOn ", ").head? | none
  source ((arg.dropSuffix " }").toString)

def extract (body : List String) : Option (Moves × Records) := do
  let ok := "Result::<bald_layout_types::Layout<'_>, anyhow::Error>::Ok("
  let ms ← moves.mapM fun (dst,_) => do
    let r ← rhs body dst
    if dst == 0 then
      guard (r.startsWith ok && r.endsWith ")")
      return (dst,← operand ((r.drop ok.length).dropEnd 1).toString)
    return (dst,← source r)
  let rs ← records.mapM fun (dst,keys) => do
    let r ← rhs body dst
    guard (r.contains " { " && r.endsWith " }")
    return (dst,← keys.mapM fun (k,_) => do return (k,← aggregate r k))
  return (ms,rs)

def calls (body : List String) : Bool :=
  [(137,"&_30"), (136,"<Vec<(usize, usize, u64)> as Deref>::deref(move _137)"),
   (135,"core::slice::<impl [(usize, usize, u64)]>::iter(copy _136)"),
   (146,"&mut _35"), (145,"<Vec<Segment> as DerefMut>::deref_mut(copy _146)"),
   (147,"copy _141"), (144,"stated(copy _145, copy _29, copy _31, move _147, copy _49)"),
   (276,"Option::<DynInfo>::map::<Box<DynInfo>, fn(DynInfo) -> Box<DynInfo> {Box::<DynInfo>::new}>(move _277, Box::<DynInfo>::new)")].all
    (fun (n,s) => ((rhs body n).bind fun r => (r.splitOn " -> [return: ").head?) == some s) &&
  ((rhs body 134).any fun r => r.contains "as Iterator>::map::<NoteSegment," &&
    r.contains ">(move _135, move _138) -> [return: ") &&
  ((rhs body 133).any fun r => r.contains "as Iterator>::collect::<Vec<NoteSegment>>(move _134) -> [return: ")

/-- Verify the local None edges around the two potentially modifying
regions. The Some arms contain the outsecs and script PHDR borrows.
This does not check the path between these regions. -/
def guards (block : String) : Bool :=
  block.contains "bb6: {\n        _64 = &_27;\n        _63 = Option::<DynInfo>::as_ref(move _64) -> [return: bb7," &&
  block.contains "bb7: {\n        _62 = Option::<&DynInfo>::and_then::<&Box<State>," &&
  block.contains ">(move _63, const ZeroSized: {closure@" &&
  block.contains "}) -> [return: bb8," &&
  block.contains "bb8: {\n        _65 = discriminant(_62);\n        switchInt(move _65) -> [1: bb9, 0: bb16," &&
  block.contains "bb10: {\n        _73 = &mut (_21.1:" &&
  block.contains "bb16: {\n        _348 = const false;\n        _81 = move _12;" &&
  block.contains "bb60: {\n        _148 = &mut _45;\n        _149 = discriminant((*_148));\n        switchInt(move _149) -> [1: bb61, 0: bb73," &&
  block.contains "bb61: {\n        _150 = &mut (((*_148) as Some).0:" &&
  block.contains "bb73: {\n        _165 = &_49;"

def check (mir : String) : Bool := Id.run do
  let [_,rest] := mir.splitOn "\nfn finish(_1: &Par, _2: FinishInputs<'_, '_>)" | return false
  let some block := (rest.splitOn "\n}").head? | return false
  let body := (block.splitOn "\n").map fun l => l.trimAscii.toString
  return guards block && calls body && extract body == some (moves,records)

end DriverHeaderJoin.Mir

open DriverHeaderJoin.Mir in
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected finish MIR")
  let mir ← IO.FS.readFile file
  unless check mir do throw (IO.userError "finish MIR differs from the proved projection")
  for (old,new) in [("relro_addr: copy _37","relro_addr: copy _38"),
      ("order: move (_21.2:", "order: move (_21.1:"),
      ("_296 = move _35;", "_296 = move _30;"),
      ("stated(copy _145, copy _29", "stated(copy _145, copy _33"),
      ("1: bb9, 0: bb16", "1: bb16, 0: bb9"),
      ("1: bb61, 0: bb73", "1: bb73, 0: bb61"),
      ("::Ok(move _224)", "::Ok(move _225)")] do
    if check (mir.replace old new) then throw (IO.userError s!"mutation accepted at {old}")
  IO.println s!"{file} matches DriverHeaderJoin.constructor, seven mutations rejected"
