import SystemLinkInput

/-! The unwind table of 32-bit ARM. It has an entry with the address of each
function, and an unwinder takes the last one at or before a place in the code. -/
namespace SystemLink.Arm

/-- Code without unwind information must not seem to belong to the function in
front of it. Give it an entry that ends the search. -/
def close (file : ObjectFile) : ObjectFile := Id.run do
  let mut sections := file.sections
  let mut symbols := file.symbols
  let mut groups := file.groups
  let mut comdats := file.comdats
  let described := file.sections.foldl (init := ({} : Std.HashSet Nat)) fun s c =>
    if c.kind == 0x70000001 then s.insert c.link else s
  for c in file.sections do
    if !(c.code && c.alloc && c.size != 0 && c.kind != 8) || described.contains c.index then continue
    let n := sections.size
    -- The distance to the start of the code, then EXIDX_CANTUNWIND.
    sections := sections.push ⟨n,".ARM.exidx",0x70000001,0x82,4,8,0,c.index,⟨#[0,0,0,0,1,0,0,0]⟩,
      #[{offset := 0, code := 42, symbol := symbols.size, addend := 0}]⟩
    symbols := symbols.push ⟨"",0,3,0,.inside c.index,0,0,0⟩
    let join := fun (g : List Nat) => if g.contains c.index then n::g else g
    groups := groups.map join
    comdats := comdats.map fun g => {g with members := join g.members}
  return {file with sections, symbols, groups, comdats}

end SystemLink.Arm
