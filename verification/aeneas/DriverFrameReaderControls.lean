import DriverFrameReaderMir

/-! Run with the three crates' fresh MIR files in the order below,
once with both overflow checks and debug assertions on, once with both off. -/
open DriverFrameReader.ReaderMir

def main (args : List String) : IO Unit := do
  let [o,s,p] ← args.mapM (fun (path : String) => IO.FS.readFile path) |
    throw (IO.userError "expected input-types, input-name, layout-bin-names MIR")
  unless checked o s p == some 0 do throw (IO.userError "review reader MIR")
  let swapped := o.replace "_16 = copy ((*_2).0: u32);" "_16 = copy ((*_2).1: u32);"
  unless extract swapped s p == some 1 && (checked swapped s p).isNone do
    throw (IO.userError "field substitution")
  for (a,b) in [
      ("wrapping_sub(move _4, move _6)", "wrapping_sub(move _6, move _4)"),
      ("Div(copy _3, move _9)", "Rem(copy _3, move _9)"),
      ("is_multiple_of(copy _3, move _12)", "is_multiple_of(copy _3, move _9)"),
      ("Lt(copy _8, move _14)", "Le(copy _8, move _14)"),
      ("(*_26)[_8]", "(*_26)[_3]"),
      ("Eq(move _3, const 0_u32)", "Eq(move _3, const 1_u32)"),
      ("_6, const 1_u32", "_6, const 2_u32"),
      ("checked_add(copy _4, copy _7)", "checked_add(copy _4, copy _4)"),
      ("Le(copy _10, move _12)", "Lt(copy _10, move _12)"),
      ("start: copy _4, end: copy _10", "start: copy _4, end: copy _7"),
      ("c_str(copy _18, copy _2)", "c_str(copy _18, const 0_u32)"),
      ("c_str(copy _27, move _22)", "c_str(copy _27, const 0_u32)")] do
    unless (checked (o.replace a b) s p).isNone do throw (IO.userError a)
  for (a,b) in [("Ge(copy _3, move _5)", "Gt(copy _3, move _5)"),
      ("nul_len(copy _7)", "nul_len(copy _1)"),
      ("end: move _11", "end: move _3")] do
    unless (checked o (s.replace a b) p).isNone do throw (IO.userError a)
  for (a,b) in [("(*_49)[_3]", "(*_49)[_4]"),
      ("section_name(copy _2, copy _10)", "section_name(copy _2, copy _11)"),
      ("Some(copy _15)", "Some(copy _14)")] do
    unless (checked o s (p.replace a b)).isNone do throw (IO.userError a)
  IO.println "Section reader matched, 19 mutations rejected"
