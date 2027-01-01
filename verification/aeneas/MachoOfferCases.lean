import MachoExports

/-! A small program, with an object that has a symbol of each kind, tentative storage, and a library with weak definitions. -/
open Aeneas Aeneas.Std Result bald_macho_exports
namespace MachoOfferCases

instance : Foreign Unit where
  type0 := List (Slice Std.U8)
  type1 := Slice Std.U8
  type2 := List (Slice Std.U8)
  type3 := Unit

def slice {α : Type} (xs : List α) : Slice α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)

def text (s : String) : Slice Std.U8 := slice (s.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩)

/-- All names. The number of a name is one more than its place. -/
def names : List (Slice Std.U8) := ["_strong","_lost","_private","__ZN3one17h0123456789abcdefE","__ZN3two17h0123456789abcdefE",
  "_number","_common","_hidden","_shared","__ZN3one17h0123456789abcdxyE"].map text

def number (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩

/-- The name of each symbol of the object. -/
def called : List Nat := [0,1,2,3,4,5,9,8]

instance : Calls Unit where
  function0 _ _ h := ok h
  function1 _ _ _ h := ok h
  function2 _ _ _ h := ok h
  function3 _ a := ok (if a.object.val = 0 then some ⟨0#u32,0x20#u64⟩ else none)
  function4 _ y := ok (names.getD y.n_strx.val (text ""))
  function5 _ i := ok (number (called.getD i.symbol.val 0+1))
  function6 t s := ok ((t.findIdx? fun x => x.val = s.val).map fun i => number (i+1))
  function7 t n := ok (t.getD (n.val-1) (text ""))
  function8 p := ok p.val
  function9 p s := ok (p.any fun x => x.val = s.val)
  function10 _ := ok 0#u64
  function11 h _ := ok h
  -- What is found without an export is the hidden definition.
  function12 _ c n := ok (if n.val = (text "_private").val then some ⟨n,0x410c#u64,false,.Regular,none⟩ else none,c)

def vec {α : Type} (xs : List α) : alloc.vec.Vec α := if h : xs.length ≤ Std.Usize.max then .from xs h else .from [] (by scalar_tac)

/-- Symbol `i` has name `i`. -/
def symbol (i : Nat) (type : Std.U8) (desc : Std.U16) (value : Std.U64) : bald_macho_types.Nlist64 := ⟨number i,type,1#u8,desc,value⟩

/-- A section at 0x100, with symbols: strong, weak but not chosen, private, two of Rust (the second is weak), a number, one that only looks
like Rust's, and a weak one that a library has as well. -/
def object : bald_macho_input.MachoObject :=
  { copy_hashes := none, «name» := .ofList [], data := text "", cputype := 0x100000c#i32, cpusubtype := 0#i32
    flags := 0#u32, layout_order := 0#u32, platform := 1#u8, minimum_os := 0#u32, has_weak_definitions := true, lto_generated := false
    lto_mtime := 0#u32, lto_weak_losers := none, outranked := false
    sections := vec [⟨toStr "__TEXT",toStr "__text",0x100#u64,0x40#u64,0#u32,0#u32,0#u64,0#u32,0#u32,vec [],none⟩]
    symbols := vec [symbol 0 0x0f#u8 0#u16 0x104#u64,symbol 1 0x0f#u8 0x80#u16 0x108#u64,symbol 2 0x1f#u8 0#u16 0x10c#u64,
      symbol 3 0x0f#u8 0#u16 0x110#u64,symbol 4 0x0f#u8 0x80#u16 0x114#u64,symbol 5 0x03#u8 0#u16 0x9000#u64,
      symbol 9 0x0f#u8 0#u16 0x118#u64,symbol 8 0x0f#u8 0x80#u16 0x11c#u64]
    has_indirect_symbols := false, sym_name_lens := slice [], sym_name_starts := slice [], sym_name_hashes := slice []
    linker_options := vec [], optimization_hints := vec []
    data_in_code := (0#u32,0#u32), sym_sect := vec (List.replicate 8 0#u32), strtab_off := 0#usize, strtab_len := 0#usize
    references := () }

def link (mode : bald_macho_core.OutputMode) (unexported : Option (Slice (Slice Std.U8))) : ExportInputs :=
  { objects := slice [object], placements := ⟨⟨slice [],vec []⟩⟩
    sections := slice [⟨.ofList [],.ofList [],0#u32,0#u32,⟨0x100#u64,0#u64⟩,0x100004000#u64,0#u32,false,0#u32,0#u32,vec []⟩]
    globals := ⟨vec ((0#u32 :: (List.range 9).map fun i => number (i+1))),vec [(1#u32,.Section 0#u32 0#u32 0x104#u64),(2#u32,.Section 1#u32 0#u32 0x108#u64),
      (3#u32,.Section 0#u32 0#u32 0x10c#u64),(4#u32,.Section 0#u32 0#u32 0x110#u64),(5#u32,.Section 0#u32 0#u32 0x114#u64),(6#u32,.Absolute 0x9000#u64),
      (7#u32,.Common 0x100005000#u64),(8#u32,.Common 0x100005008#u64),(9#u32,.Section 0#u32 0#u32 0x11c#u64)]⟩
    hidden_weak := ⟨vec [0#u64],0#usize⟩, object_names := ⟨vec [],vec []⟩
    common_symbols := slice [⟨0#usize,7#u32,0x100005000#u64,1#u8,false⟩,⟨0#usize,8#u32,0x100005008#u64,1#u8,true⟩]
    names := names, aliases := slice [], exported := none, unexported := unexported
    dylib_weak_exports := ⟨[text "_strong",text "_shared",text "_elsewhere"]⟩
    mode := mode, export_dynamic := false, base := 0x100000000#u64 }

def observed {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none

/-- The names of the exports with their addresses. -/
def listed (l : ExportInputs) : Option (List (String × Nat)) := observed do
  let e ← collect .alone l
  ok (e.exports.val.map fun e => (String.ofList (e.name.val.map fun b => Char.ofNat b.val),e.addr.val))
def count (l : ExportInputs) : Option Nat := (listed l).map List.length

/-- A weak definition that was not chosen isn't exported. -/
def OfferChosen : Option Nat := count (link .DynamicExecutable none)
/-- Neither is private tentative storage. -/
def OfferPrivate : Option Nat := count (link .Dylib none)
/-- Programs keep Rust's weak definitions. -/
def OfferWeak : Option Bool := (listed (link .DynamicExecutable none)).map (·.any (·.1 == "__ZN3two17h0123456789abcdefE"))
/-- And names that only look like Rust's. -/
def OfferHash : Option Bool := (listed (link .DynamicExecutable none)).map (·.any (·.1 == "__ZN3one17h0123456789abcdxyE"))
/-- `-unexported_symbol` hides what it names. -/
def OfferHides : Option Nat := count (link .Dylib (some (slice [text "_strong"])))
/-- Addresses count from the header. -/
def OfferPlace : Option Nat := (listed (link .Dylib none)).bind fun e => e.head?.map (·.2)
/-- A library has no header of a program. -/
def OfferHeader : Option Bool := (listed (link .Dylib none)).map (·.any (·.1 == "__mh_execute_header"))
/-- The strong ones that replace a weak definition of a library. -/
def OfferStrong : Option Nat := observed do
  let e ← collect .alone (link .DynamicExecutable none)
  ok e.strong_overrides.val.length

/-- The same library with aliases: a chain of two whose end comes last, one of a hidden definition, one of a weak definition, and one of nothing. -/
def renamed (aliases : List (String × String)) : ExportInputs := { link .Dylib none with aliases := slice aliases }
def OfferChain : Option (List Nat) := (listed (renamed [("_b","_c"),("_strong","_b"),("_private","_d"),("__ZN3two17h0123456789abcdefE","_e"),
  ("_missing","_f")])).map fun e => (e.drop 7).map (·.2)
/-- One alias, which looks at two names only. -/
def OfferSingle : Option (List Nat) := (listed (renamed [("_number","_b")])).map fun e => (e.drop 7).map (·.2)
/-- An alias of a weak definition is weak. -/
def OfferSame : Option Nat := observed do
  let e ← collect .alone (renamed [("__ZN3two17h0123456789abcdefE","_e"),("_strong","_b")])
  ok (e.exports.val.filter (·.weak)).length

end MachoOfferCases
