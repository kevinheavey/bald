import ShortSelect
import SystemLinkMeaning
import SystemLink

/-! Whether the Lean linker reads a command as the short rules do: the same objects and archives, and the same settings. This is a test for one command.
[ShortAgreeProofs](ShortAgreeProofs.lean) proves what follows if it holds. -/
namespace Short.Agree
open SystemLink (ObjectFile Input InputSymbol Contribution Options)

/-- Both have the same row for a symbol. The first row of a table is empty. -/
def symbol (s : Symbol) (y : InputSymbol) : Bool :=
  SystemLink.letters y.name == s.name && y.binding == s.bind && y.kind == s.kind && s.same.isNone && y.value == s.value && y.size == s.size &&
    match y.location with
    | .undefined => s.place == 0 && !s.common && !s.absolute
    | .common => s.place != 0 && s.common && !s.absolute
    | .absolute => s.place != 0 && !s.common && s.absolute
    | .inside n => n == s.place && s.place != 0 && !s.common && !s.absolute

def section_ (b : ByteArray) (i : Nat) (s : Section) (c : Contribution) (rs : List Reloc) : Bool :=
  c.index == i && SystemLink.letters c.name == s.name && c.kind == s.kind && c.size == s.size && c.link == s.link && c.stride == s.entry && c.align == max 1 s.align &&
    c.alloc == s.loaded && (!s.loaded || c.flags == s.flags && rs == c.relocs.toList.map (fun r => ⟨s.source r.offset,r.code,r.symbol,r.addend⟩) &&
      (s.kind == 8 || c.data == b.extract s.offset (s.offset+s.size) && (s.kind == 0 || s.offset+s.size ≤ b.size)))

/-- Both have the same object. It has no symbol versions, and defines nothing in a section with SHF_EXCLUDE. -/
def object (o : Object) (f : ObjectFile) : Bool :=
  f.symbols.size == o.symbols.size && (o.symbols[0]?).all (fun s => s.bind == 0 && s.same.isNone && s.place == 0) && f.machine == .x86 &&
    (List.range o.symbols.size).all (fun i => i == 0 || symbol o.symbols[i]! f.symbols[i]!) &&
    o.groups == f.comdats.map (fun g => (SystemLink.letters g.signature,g.members)) &&
    (List.range f.symbols.size).all (fun n => let y := f.symbols[n]!
      y.name.splitOn "@" == [y.name] && (y.binding == 0 || match y.location with | .inside k => f.sections[k]!.flags &&& 0x80000000 == 0 | _ => true)) &&
    f.sections.size == o.sections.size && (List.range o.sections.size).all fun n => section_ o.bytes n o.sections[n]! f.sections[n]! o.relocs[n]!

variable (own : ObjectFile → Bool)

/-- `own` is what has to hold for a file that the command names itself. -/
def pool (p : Pool) (fs : List ObjectFile) (whole : Bool) : Bool :=
  p.length == fs.length && (p.zip fs).all fun (m,f) => m.2 == whole && object m.1 f && (m.1.member || own f)

mutual
/-- An input of the Lean linker stands for the first pools of this list. What is left comes after it. -/
def input : Input → Group → Option Group
  | .object f, [(o,true)] :: g => if object o f && (o.member || own f) then some g else none
  | .archive fs whole, p :: g => if pool own p fs.toList whole then some g else none
  -- An empty pool ends a group.
  | .group xs, g => (inputs xs g).bind fun g => match g with | [] :: g => some g | _ => none
  | _, _ => none
def inputs : List Input → Group → Option Group
  | [], g => some g
  | x :: xs, g => (input x g).bind (inputs xs)
end

/-- The theorem is about this kind of command: a program without a loader by GNU ld's rules, without definitions, scripts and options that
allow missing names or several definitions. -/
def covers (r : Request) (o : Options) : Bool :=
  o.kind == (if r.moves then .pie else .exec) && !r.shared && r.defined.isEmpty && r.lld == some false &&
    o.machine == .x86 && o.script.isNone && !o.lazy && o.definitions.isEmpty && !o.tolerant && o.ignored.isEmpty && !o.versions.active && !o.multiple && !o.execStack

/-- The settings of the Lean linker are those of this request. -/
def settings (r : Request) (o : Options) : Bool :=
  covers r o && (SystemLink.request o).wanted.map SystemLink.letters == r.names && r.entry == ascii (o.entry.getD "_start") && (!r.index || o.frameHeader)

/-- The groups of a command, with the names that `--wrap` changes. -/
def groups (c : Command) : List Group := c.items.map (·.map (·.map fun m => (c.request.wrap m.1,m.2)))

/-- `p` is the program that the Lean linker plans. It says which files the command names itself. -/
def agrees (c : Command) (o : Options) (xs : List Input) (p : SystemLink.Meaning.Selection) : Bool :=
  let gs := groups c
  let others := Std.HashSet.ofList (((List.range p.link.source.files.size).filter (!p.named.contains ·)).map (p.link.source.files[·]!.path))
  settings c.request o && gs.all (fun g => g.all fun p => p.all fun m => num m.1.bytes 16 2 != 3) &&
    gs.length == xs.length && (gs.zip xs).all fun (g,x) => (input (fun f => !others.contains f.path) x g).any (·.isEmpty)

/-! ## Reports -/

/-- The first word without which, or without which and its value, the short rules know the command, for a message. -/
def unknown (files : Name → Option ByteArray) (words : List String) : String :=
  let without := fun (n : Nat) => (List.range words.length).find? fun i => (Command.of files (words.take i ++ words.drop (i+n))).isSome
  match (without 1).or (without 2) with
  | some i => words[i]!
  | none => "several words"

/-- What keeps `covers` or `agrees` from holding, for a message. -/
def faults (c : Command) (o : Options) (xs : List Input) : List String :=
  let r := c.request
  ([("-pie",o.kind != if r.moves then .pie else .exec),("-shared",r.shared),("--defsym",!r.defined.isEmpty || !o.definitions.isEmpty),("LLD's rules",r.lld != some false),("another machine",o.machine != .x86),("a placement script",o.script.isSome),
    ("LLD's rules",o.lazy),("--unresolved-symbols",o.tolerant || !o.ignored.isEmpty),("a version script",o.versions.active),("-z muldefs",o.multiple),
    ("an executable stack",o.execStack),("other names to look for",(SystemLink.request o).wanted.map SystemLink.letters != r.names),
    ("another entry point",r.entry != ascii (o.entry.getD "_start")),("--eh-frame-hdr",r.index && !o.frameHeader),("other inputs",(groups c).length != xs.length)].filter (·.2)).map (·.1) ++
  ((groups c).zip xs).zipIdx.filterMap fun ((g,x),i) => if (input (fun _ => true) x g).any (·.isEmpty) then none else some s!"input {i+1}"

end Short.Agree
