import LinkPatchGroupedReceipt

/-! Keep the flat binary capture usable by all existing replays. A
second file records operation boundaries and equal-size reservations.
Both files are checked against the forecast. -/
namespace LinkPatch.Grouped

def Header.record (h : Header) : String :=
  let kind := if h.selective then "g" else "w"
  s!"{kind} {h.base} {h.last} {h.count}"

def Header.parse (s : String) : Except String Header := do
  let [tag,a,b,n] := s.splitOn " " | throw "malformed operation header"
  let selective ← match tag with
    | "g" => .ok true
    | "w" => .ok false
    | _ => throw "invalid operation tag"
  let some first := a.toNat? | throw "invalid output start"
  let some last := b.toNat? | throw "invalid output end"
  let some copies := n.toNat? | throw "invalid copy count"
  return ⟨selective,first,last,copies⟩

def load (headers data : System.FilePath) : IO Capture := do
  let hs ← IO.ofExcept ((← IO.FS.lines headers).toList.mapM Header.parse)
  return ⟨hs,← IO.FS.readBinFile data⟩

def save (headers data : System.FilePath) (c : Capture) : IO Unit := do
  IO.FS.writeFile headers (String.join (c.headers.map fun h => h.record ++ "\n"))
  IO.FS.writeBinFile data c.data

end LinkPatch.Grouped
