import WasmLinkReadObject

/-! Write a WebAssembly object file, which `readObject` can read. No theorem
here says so. A linker that writes one reads it back and checks that. -/
namespace WasmLink
open CoreLink Tables

private def num (n : Nat) : ByteArray := Codec.u32.put n
private def items (xs : List α) (put : α → Result ByteArray) : Result ByteArray := do
  return num xs.length ++ (← xs.mapM put).foldl (· ++ ·) .empty

/-- The index of an import among those of its kind. -/
def Module.importIndex (m : Module) (i : Nat) : Nat :=
  match m.imports[i]? with
  | some x => ((m.imports.extract 0 i).filter (·.item.space == x.item.space)).size
  | none => 0

/-- `sectionOf` gives the number of a custom section in the file. -/
def symbolBytes (m : Module) (sectionOf : Nat → Result Nat) (s : Symbol) : Result ByteArray := do
  let head (kind : UInt8) := single kind ++ num s.flags
  let name := Codec.name.put s.name
  let indexed (kind : UInt8) := do match s.definition, s.import_ with
    | .index n, _ => return head kind ++ num n ++ name
    | .undefined, some i =>
      return head kind ++ num (m.importIndex i) ++ if s.flags.testBit 6 then name else .empty
    | _, _ => throw s!"cannot write symbol {s.name}"
  match s.kind with
  | .func => indexed 0
  | .data => match s.definition with
    | .undefined => return head 1 ++ name
    | .data segment offset size => return head 1 ++ name ++ num segment ++ putUnsigned offset ++ putUnsigned size
    | .absolute address size => return head 1 ++ name ++ num 0 ++ putUnsigned address ++ putUnsigned size
    | _ => throw s!"cannot write symbol {s.name}"
  | .global => indexed 2
  | .section_ => match s.definition with
    | .custom c => return head 3 ++ num (← sectionOf c)
    | _ => throw s!"cannot write symbol {s.name}"
  | .tag => indexed 4
  | .table => indexed 5

def linkingBytes (o : ObjectFile) (sectionOf : Nat → Result Nat) : Result ByteArray := do
  let segments ← items o.segments.toList fun s => return Codec.name.put s.name ++ num s.align ++ num s.flags
  let inits ← items o.inits fun (priority, s) => return num priority ++ num s
  let comdats ← items o.comdats fun c => return Codec.name.put c.name ++ num 0 ++ (← items c.parts fun
    | .data i => return single 0 ++ num i
    | .func i => return single 1 ++ num i
    | .custom i => return single 5 ++ num (← sectionOf i))
  let symbols ← items o.symbols.toList (symbolBytes o.module sectionOf)
  -- LLVM checks the constructors against the symbols, so these come first.
  let parts : List (Bool × UInt8 × ByteArray) := [(o.symbols.isEmpty, 8, symbols), (o.segments.isEmpty, 5, segments),
    (o.inits.isEmpty, 6, inits), (o.comdats.isEmpty, 7, comdats)]
  return num 2 ++ frames.put ((parts.filter (!·.1)).map (·.2)).toArray

/-- One relocation of an item that starts at `start` in its section. -/
def relocBytes (start : Nat) (fx : Fixup) : Result ByteArray := do
  let some r := rule fx.kind | throw s!"unknown relocation type {fx.kind}"
  let target := match fx.target with | .symbol i | .type i => i
  return single fx.kind.toUInt8 ++ num (start+fx.offset) ++ num target ++
    if r.adds then putSigned fx.addend else .empty

/-- The whole file, with the custom sections `more` at the end. Relocations refer to
sections by number, so the rest of the module is laid out first. -/
def writeObject (o : ObjectFile) (more : Array Custom) : Result ByteArray := do
  let (_, sections) ← readLayout (← encode o.module)
  let customs := (sections.zipIdx.filter (·.1.id == 0)).map (·.2)
  let sectionOf (c : Nat) : Result Nat := match customs[c]? with
    | some n => .ok n
    | none => .error s!"no custom section {c}"
  let relocs (name : String) (section_ : Nat) (starts : Array Nat) (fixups : Array (Array Fixup)) : Result (Array Custom) := do
    let all := (starts.zip fixups).toList.flatMap fun (start, fixups) => fixups.toList.map (start, ·)
    if all.isEmpty then return #[]
    return #[⟨"reloc." ++ name, num section_ ++ (← items all fun (start, fx) => relocBytes start fx)⟩]
  let mut out := #[⟨"linking", ← linkingBytes o sectionOf⟩]
  for (s, n) in sections.zipIdx do
    if s.id == 10 then
      out := out ++ (← relocs "CODE" n
        (← itemStarts (ending Codec.blob.get id) s.contents (o.module.functions.map (·.body))) o.code)
    if s.id == 11 then
      out := out ++ (← relocs "DATA" n
        (← itemStarts (ending dataEntry.get (·.bytes)) s.contents (o.module.data.map (·.bytes))) o.data)
  for (c, i) in o.module.customs.zipIdx do
    out := out ++ (← relocs c.name (← sectionOf i) #[0] #[o.custom.getD i #[]])
  encode {o.module with customs := o.module.customs ++ out ++ more}

end WasmLink
