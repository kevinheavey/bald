import CppDemangle

/-! The C++ spelling of each line of the input, or an empty line. For `cpp_demangle.py`. -/

partial def answer (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let name := line.trimAsciiEnd.toString
  output.putStrLn (((CppDemangle.spelling (name.toUTF8.toList.map UInt8.toNat)).bind fun s =>
    String.fromUTF8? ⟨(s.map UInt8.ofNat).toArray⟩).getD "")
  answer input output

def main : IO Unit := do answer (← IO.getStdin) (← IO.getStdout)
