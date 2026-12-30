import MachoReloc

/-! Relocation tables with a fault in how their records are joined. -/
section
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_read bald_macho_read.pairs
namespace MachoPairCases

/-- The iterator's first items, by their place, addend and whether they are the second half of a pair. -/
def items : Nat → PairedRelocations → List (Nat × Int × Bool)
  | 0, _ => []
  | n + 1, it =>
    match (PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next it).match with
    | .ok (some x,it) =>
      (x.index.val,(x.explicit_addend.map (·.value.val)).getD 0,match x.pairing with | .Minuend => true | _ => false) :: items n it
    | _ => []

def table (cpu : Std.I32) (records : Std.Array bald_macho_types.RelocationInfo 2#usize) : Option (List (Nat × Int × Bool)) :=
  match (paired_relocations (Array.to_slice records) cpu).match with
  | .ok it => some (items 3 it)
  | _ => none

/-- An addend of -16 for the call after it. -/
def MachoPairAddend := table 0x100000c#i32 (Array.make 2#usize [⟨0#i32,0xa4fffff0#u32⟩,⟨0#i32,0x2d000001#u32⟩])
/-- A difference on x86-64. -/
def MachoPairHalf := table 0x1000007#i32 (Array.make 2#usize [⟨0#i32,0x5e000001#u32⟩,⟨0#i32,0x0e000002#u32⟩])

end MachoPairCases
end

/-! Small links with a fault in the address of a relocation's target. -/
section
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
namespace MachoTargetCases

def vec {α : Type} (n : Std.Usize) (x : Array α n) : alloc.vec.Vec α := alloc.slice.Slice.into_vec (Array.to_slice x)
def none_ {α : Type} : alloc.vec.Vec α := alloc.vec.Vec.new α

/-- 16 bytes at 0x100 in the object file. -/
def piece (called : Str) (flags : Std.U32) : bald_macho_input.MachoSection :=
  ⟨toStr "__TEXT",called,0x100#u64,0x10#u64,0#u32,0#u32,0#u64,flags,0#u32,none_,none⟩

/-- A file with one section and its symbol: a weak global one, 4 bytes into the section. -/
def file (called : String) (s : bald_macho_input.MachoSection) : bald_macho_input.MachoObject :=
  { copy_hashes := none, «name» := called, data := Array.to_slice (Array.make 1#usize [0#u8]), cputype := 0x100000c#i32, cpusubtype := 0#i32
    flags := 0#u32, layout_order := 0#u32, platform := 1#u8, minimum_os := 0#u32, has_weak_definitions := true, lto_generated := false
    lto_mtime := 0#u32, lto_weak_losers := none, sections := vec 1#usize (Array.make 1#usize [s])
    symbols := vec 1#usize (Array.make 1#usize [⟨0#u32,0x0f#u8,1#u8,0x80#u16,0x104#u64⟩])
    has_indirect_symbols := false, sym_name_lens := .from [] (by simp), sym_name_starts := .from [] (by simp), sym_name_hashes := .from [] (by simp)
    linker_options := none_, optimization_hints := none_
    data_in_code := (0#u32,0#u32), sym_sect := vec 1#usize (Array.make 1#usize [0#u32]), strtab_off := 0#usize, strtab_len := 0#usize
    references := () }

/-- The section is 0x20 bytes into an output section at 0x4000. Its symbol was taken from elsewhere. -/
def link (s : bald_macho_input.MachoSection) : Result RelocTargetContext := do
  let text ← toStr "a.o" |> alloc.string.String.Insts.CoreConvertFromShared0Str.from
  ok { out_secs := Array.to_slice (Array.make 1#usize [⟨text,text,0#u32,0#u32,⟨0x100#u64,0#u64⟩,0x4000#u64,0#u32,false,0#u32,0#u32,none_⟩])
       placements := ⟨⟨Array.to_slice (Array.make 2#usize [0#usize,1#usize]),vec 1#usize (Array.make 1#usize [some ⟨0#u32,0x20#u64⟩])⟩⟩
       objects := Array.to_slice (Array.make 1#usize [file text s])
       object_names := ⟨vec 2#usize (Array.make 2#usize [0#usize,1#usize]),vec 1#usize (Array.make 1#usize [7#u32])⟩
       globals := ⟨vec 8#usize (Array.make 8#usize [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1#u32]),
         vec 1#usize (Array.make 1#usize [(7#u32,.Absolute 0x9000#u64)])⟩
       demangle := false }

/-- A record that names the symbol. -/
def symbol : bald_macho_types.RelocationInfo := ⟨0#i32,0x0e000000#u32⟩
/-- A record that names the section. -/
def «section» : bald_macho_types.RelocationInfo := ⟨0#i32,0x06000001#u32⟩

def observed {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none

def MachoTargetOffset : Option Nat := observed do
  let l ← link (piece (toStr "__text") 0#u32)
  let a ← final_addr l.out_secs l.placements l.objects (.Section 0#u32 0#u32 0x104#u64)
  ok a.val
/-- The end of a section of strings. -/
def MachoLiteralEnd : Option Bool := observed do
  let l ← link (piece (toStr "__cstring") 2#u32)
  let r ← check_literal_target l.objects 0#u32 «section» 0x110#i128
  match r with
  | .Ok _ => ok true
  | .Err _ => ok false
def MachoOwnCopy : Option Nat := observed do
  let l ← link (piece (toStr "__eh_frame") 0#u32)
  let r ← difference_ends l 0#u32 (piece (toStr "__eh_frame") 0#u32) «section» symbol
  match r with
  | .Ok e => ok e.to.val
  | .Err _ => ok 0

end MachoTargetCases
end

/-! Relocations with a fault in one of them. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field
namespace MachoRelocCases

def number : List Std.U8 → Nat
  | [] => 0
  | b :: l => b.val + 256 * number l

/-- A symbol at `address`, with a stub for calls if it has one. It has a string
that starts 8 bytes further on and went to 0x9000. -/
def symbol (address : Std.U64) (stub : Option Std.U64 := none) (section_ : Option Std.U64 := none) : Names Unit Unit where
  imported _ := ok false
  import_stub _ := ok 0#u64
  import_slot _ := ok 0#u64
  weak_stub _ := ok stub
  selector_stub _ := ok none
  slot _ := ok none
  thread_slot _ := ok none
  thread_local _ := ok (.Ok ())
  address _ := ok (.Ok address)
  apart _ a := ok (if a = 8#i64 then some 0x9000#u64 else if a = 12#i64 then some 0x9004#u64 else none)
  «section» _ := ok section_
  reachable _ _ := ok (.Ok ())

/-- Calls without thunks. -/
def direct : section.Sites Unit Unit Unit where
  site _ _ := ok ((),())
  route _ _ _ t := ok (.Ok t,())

def four (v : Std.U32) : Slice Std.U8 := Array.to_slice (core.num.U32.to_le_bytes v)
def eight (v : Std.U64) : Slice Std.U8 := Array.to_slice (core.num.U64.to_le_bytes v)

/-- The section afterwards, as one number, or nothing for a refusal. -/
def filled (r : Result (core.result.Result Unit (Failure Unit) × Slice Std.U8)) : Option Nat :=
  match r.match with
  | .ok (.Ok _,out) => some (number out.val)
  | _ => none

def fixup (kind : Std.U8) (width : Std.Usize := 4#usize) (addend : Std.I64 := 0#i64) (at_ : Std.Usize := 0#usize) : Fixup :=
  ⟨kind,width,at_,addend,0x1ff8#u64,0x40#u64⟩

def arm (out : Slice Std.U8) (f : Fixup) (find : Names Unit Unit) : Option Nat := filled (do let (x,after,_) ← arm64.apply find direct out f () 0#usize (); ok (x,after))
def x64 (out : Slice Std.U8) (f : Fixup) (find : Names Unit Unit) : Option Nat := filled (x86_64.apply find out f ())
/-- Only a difference asks for this. -/
def whole : section.Link Unit Unit Unit where
  coremarkerCopyInst := { cloneInst := { clone := fun _ => ok () } }
  check _ _ := ok (.Ok ())
  ends _ _ _ := ok (.Err ())
  apart _ _ _ _ := ok none
  second _ _ := ok ()
  unpaired _ := ok ()
  refuse _ out _ _ _ := ok (.Err (),out)

def MachoBranchWord := arm (four 0x94000000#u32) (fixup 2#u8) (symbol 0x2000#u64)
/-- Eight bytes further on is another page. -/
def MachoPageDistance := arm (four 0x90000000#u32) (fixup 3#u8) (symbol 0x2000#u64)
def MachoLoadUnits := arm (four 0xf9400000#u32) (fixup 4#u8) (symbol 0x2010#u64)
def MachoRelaxedLoad := arm (four 0xf9400021#u32) (fixup 6#u8) (symbol 0x2010#u64)
/-- An addend of four in the field and another of four before it. -/
def MachoStatedAddend := arm (eight 4#u64) (fixup 0#u8 8#usize 4#i64) (symbol 0x8000#u64)
/-- An address over 2 GiB. -/
def MachoNarrowPointer := arm (four 0#u32) (fixup 0#u8) (symbol 0x80000000#u64)
def MachoMissingSlot := arm (four 0#u32) (fixup 7#u8) (symbol 0x2000#u64)
/-- A call past the start of a function does not go to its stub. -/
def MachoStubStart := arm (four 0x94000000#u32) (fixup 2#u8 4#usize 4#i64) (symbol 0x2000#u64 (some 0x3000#u64))
def MachoSignedPointer := arm (eight 0x8000000000000010#u64) (fixup 11#u8 8#usize) (symbol 0x8000#u64)
/-- The string is reached with the 4 bytes that the assembler took off. -/
def MachoImmediate := x64 (four 4#u32) (fixup 8#u8) (symbol 0x2000#u64)
def MachoLeaOpcode :=
  x64 (Array.to_slice (Array.make 7#usize [0x48#u8,0x8b#u8,0x05#u8,0#u8,0#u8,0#u8,0#u8])) (fixup 3#u8 4#usize 0#i64 3#usize) (symbol 0x1fff#u64)
/-- A field that holds a distance in the object file. -/
def MachoFieldPlace := x64 (four 0#u32) (fixup 1#u8) (symbol 0x2000#u64 none (some 0x40#u64))
/-- The second end is a section at 0x30 in the object file. -/
def MachoSectionEnd :=
  filled (difference.store (symbol 0x8000#u64) whole (eight 0xffffffffffffffd0#u64) () ⟨0#i32,0x1e000000#u32⟩ ⟨0#i32,0x0e000000#u32⟩
    ⟨0x8000#u64,0x7000#u64,0x30#u64⟩ 0#i64 ())

/-! Whole sections. Symbol `n` is at `0x1000 * n`. -/

def names : Names Std.U64 Unit where
  imported _ := ok false
  import_stub _ := ok 0#u64
  import_slot _ := ok 0#u64
  weak_stub _ := ok none
  selector_stub _ := ok none
  slot _ := ok none
  thread_slot _ := ok none
  thread_local _ := ok (.Ok ())
  address a := ok (.Ok a)
  apart _ _ := ok none
  «section» _ := ok none
  reachable _ _ := ok (.Ok ())

def named (r : bald_macho_types.RelocationInfo) : Std.U64 := UScalar.ofNatCore (ty := .U64) (0x1000 * (r.r_info.val % 2^24)) (by
  have : r.r_info.val % 2^24 < 2^24 := Nat.mod_lt _ (by decide)
  change _ < 2^64; omega)

/-- Refusals end the link. The first symbol of a difference is at 0x7000. -/
def link : section.Link Unit Std.U64 Unit where
  coremarkerCopyInst := { cloneInst := { clone := fun _ => ok () } }
  check _ _ := ok (.Ok ())
  ends _ _ to_ := ok (.Ok ⟨named to_,0x7000#u64,0#u64⟩)
  apart _ _ _ _ := ok none
  second _ to_ := ok (named to_)
  unpaired _ := ok ()
  refuse _ out _ _ _ := ok (.Err (),out)

def sites : section.Sites Unit Std.U64 Unit where
  site _ r := ok (named r,())
  route _ _ _ t := ok (.Ok t,())

def items : core.iter.traits.iterator.Iterator (List bald_macho_read.pairs.PairedRelocation) bald_macho_read.pairs.PairedRelocation where
  next l := ok (l.head?,l.tail)

/-- The section at 0x1000 with the relocations of a table. -/
def relocated (out : Slice Std.U8) (table : List bald_macho_read.pairs.PairedRelocation) (arm : Bool := true) : Option Nat :=
  match (section.apply arm names link sites items out () () table ⟨0x1000#u64,0#u64⟩).match with
  | .ok (.Ok _,after,_) => some (number after.val)
  | _ => none

/-- A BRANCH26 to symbol 2 with another addend. -/
def MachoTableAddend := relocated (four 0x94000000#u32) [⟨0#usize,⟨0#i32,0x2d000002#u32⟩,some ⟨0#usize,8#i64⟩,.Single⟩]
/-- The second of two calls. -/
def MachoTablePlace := relocated (eight 0x9400000094000000#u64)
  [⟨0#usize,⟨0#i32,0x2d000002#u32⟩,none,.Single⟩,⟨1#usize,⟨4#i32,0x2d000002#u32⟩,none,.Single⟩]
/-- A call of a place that is too far away. -/
def MachoTableRefused := relocated (four 0x94000000#u32) [⟨0#usize,⟨0#i32,0x2dffffff#u32⟩,none,.Single⟩]
/-- Symbol 9 minus symbol 7. -/
def MachoTableSecond := relocated (eight 0#u64)
  [⟨0#usize,⟨0#i32,0x1e000007#u32⟩,none,.Subtrahend (some ⟨0#i32,0x0e000009#u32⟩)⟩,⟨1#usize,⟨0#i32,0x0e000009#u32⟩,none,.Minuend⟩]
/-- The same difference in the second half of the section, which its records do not say again. -/
def MachoTableHalf := relocated (eight 0#u64)
  [⟨0#usize,⟨4#i32,0x5c000007#u32⟩,none,.Subtrahend (some ⟨4#i32,0x0c000009#u32⟩)⟩,⟨1#usize,⟨4#i32,0x0c000009#u32⟩,none,.Minuend⟩] false

/-! The iterator over a table, and addresses of targets. -/
export MachoPairCases (MachoPairAddend MachoPairHalf)
export MachoTargetCases (MachoTargetOffset MachoLiteralEnd MachoOwnCopy)

/-! What the tables of a link answer about its one symbol, a weak one of which another copy at 0x9000 was chosen. -/
section
open bald_macho_reloc
open MachoTargetCases (vec none_ piece observed)

def empty : bald_macho_name_map.NameMap Std.U64 := ⟨none_,none_⟩
/-- Name 7 has an address. -/
def seven (a : Std.U64) : bald_macho_name_map.NameMap Std.U64 :=
  ⟨vec 8#usize (Array.make 8#usize [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1#u32]),vec 1#usize (Array.make 1#usize [(7#u32,a)])⟩

/-- The link of `MachoTargetCases`, whose section has these flags. The section moved from 0x100 to 0x4020. -/
def context (flags : Std.U32) : Result RelocContext := do
  let t ← MachoTargetCases.link (piece (toStr "__text") flags)
  ok { out_secs := t.out_secs, placements := t.placements, objects := t.objects, object_names := t.object_names, globals := t.globals
       imports := { stub := empty, thumb_tails := empty, interwork := ⟨[]⟩, weak_stub := empty, objc_stub := empty, got := empty, names := ⟨none_,0#usize⟩
                    tlv := empty, local_got := seven 0x5000#u64, local_got_symbol := ⟨[]⟩, tlv_symbol := ⟨[]⟩ }
       demangle := false, overflows := false, sections := ⟨t.objects,none_,none_,none_,none_⟩, thunks := (fun _ => false,fun _ _ target => .Ok target)
       islands := (), known := none, thread_local := false }

def known : bald_macho_known_addresses.KnownAddresses :=
  ⟨vec 8#usize (Array.make 8#usize [0#u64,0#u64,0#u64,0#u64,0#u64,0#u64,0#u64,0x9000#u64]),
    ⟨Array.to_slice (Array.make 2#usize [0#usize,1#usize]),vec 1#usize (Array.make 1#usize [0x3f20#u64])⟩⟩

/-- A section at 0x100 goes to 0x4020. -/
def MachoMoves : Option (List Nat) := observed do
  let t ← MachoTargetCases.link (piece (toStr "__text") 0#u32)
  let r ← bald_macho_known_addresses.find_moves (Array.to_slice (Array.make 1#usize [bald_macho_known_addresses.UNKNOWN]))
    (Array.to_slice (Array.make 1#usize [piece (toStr "__text") 0#u32])) (Array.to_slice (Array.make 1#usize [some ⟨0#u32,0x20#u64⟩])) t.out_secs
  ok (r.val.map (·.val))
/-- A name in a section that went nowhere. -/
def MachoFound : Option Nat := observed do
  let a ← bald_macho_known_addresses.find_address
    ⟨Array.to_slice (Array.make 2#usize [0#usize,1#usize]),vec 1#usize (Array.make 1#usize [bald_macho_known_addresses.UNKNOWN])⟩
    (.from [] (by simp)) (.Section 0#u32 0#u32 0x104#u64)
  ok a.val

/-- Another symbol came before. -/
def MachoLastSymbol : Option Nat := observed do
  let c ← context 0#u32
  let (s,_) ← Site.new c 0#u32 MachoTargetCases.symbol ⟨some 5#u32,.Address 1#u64⟩
  ok (match s.own.found with | .Address a => a.val | _ => 0)
def MachoKnownChoice : Option Nat := observed do
  let c ← context 0#u32
  let a ← bald_macho_known_addresses.KnownAddresses.target known c.objects c.object_names 0#u32 MachoTargetCases.symbol
  ok ((a.map (·.val)).getD 0)
/-- The slot of a name. -/
def MachoSlotName : Option Nat := observed do
  let c ← context 0#u32
  let a ← RelocContext.slot false c 0#u32 0#u32
  ok ((a.map (·.val)).getD 0)
/-- The stub that passes on a selector. -/
def MachoSelectorTable : Option Nat := observed do
  let c ← context 0#u32
  let c := { c with imports := { c.imports with objc_stub := seven 0x6000#u64 } }
  let a ← bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.selector_stub ⟨c,0#u32,MachoTargetCases.symbol,⟨some 0#u32,.Nothing⟩⟩
  ok ((a.map (·.val)).getD 0)
/-- Bytes of a section of strings from 0x100 on. -/
def strings (start size : Std.U64) (offset : Std.U32) : bald_macho_input.MachoSection :=
  { piece (toStr "__cstring") 2#u32 with addr := start, size, offset, input_section := 1#u32 }
/-- `ab`, then `c` and `d` in one piece, and `e`. -/
def cut : Result bald_macho_input.MachoObject := do
  let called ← toStr "a.o" |> alloc.string.String.Insts.CoreConvertFromShared0Str.from
  ok { MachoTargetCases.file called (strings 0x100#u64 3#u64 0#u32) with
    data := Array.to_slice (Array.make 9#usize [97#u8,98#u8,0#u8,99#u8,0#u8,100#u8,0#u8,101#u8,0#u8])
    sections := vec 3#usize (Array.make 3#usize [strings 0x100#u64 3#u64 0#u32,strings 0x103#u64 4#u64 3#u32,strings 0x107#u64 2#u64 7#u32])
    symbols := vec 1#usize (Array.make 1#usize [⟨0#u32,0x0e#u8,1#u8,0#u16,0x100#u64⟩]) }
def leads (own : Std.U32) (from_ target : Std.U64) : Option (Option Nat) := observed do
  let x ← cut
  let a ← bald_macho_reloc_target.liveness.other_string x own from_ target
  ok (a.map (·.val))
/-- Two strings further on from `c`, in the next piece. -/
def MachoStringEnd := leads 1#u32 0x103#u64 0x107#u64
/-- The end of `ab`, where `c` starts. -/
def MachoStringRun := leads 0#u32 0x100#u64 0x103#u64
/-- The end of the section. -/
def MachoStringLast := leads 0#u32 0x100#u64 0x109#u64
/-- The second byte of `e`, whose piece went to 0x4010. -/
def MachoStringPlace : Option Nat := observed do
  let x ← cut
  let c ← context 0#u32
  let c := { c with
    objects := Array.to_slice (Array.make 1#usize [x])
    placements := ⟨⟨Array.to_slice (Array.make 2#usize [0#usize,3#usize]),
      vec 3#usize (Array.make 3#usize [some ⟨0#u32,0x20#u64⟩,some ⟨0#u32,0x40#u64⟩,some ⟨0#u32,0x10#u64⟩])⟩⟩ }
  let a ← RelocContext.symbol_plus c 0#u32 (some 0#u32) 8#i64
  ok ((a.map (·.val)).getD 0)
/-- A branch in a section that needs no thunks, where `route` would have one at 0x7000. -/
def MachoRouteUse : Option Nat := observed do
  let c ← context 0#u32
  let c := { c with thunks := (fun _ => false,fun _ _ _ => .Ok 0x7000#u64) }
  let (r,_) ← SectionSites.Insts.Bald_macho_reloc_fieldSectionSitesSiteError.route
    (⟨⟨c,0#u32,0#u32⟩,Last.NONE,false⟩ : SectionSites true) 0#usize 0x4020#u64 0x5000#u64
  match r with
  | .Ok a => ok a.val
  | .Err _ => ok 0
/-- A field that is too small, in a link that has no error to report. -/
def MachoNotedOverflow : Option Bool := observed do
  let c ← context 0#u32
  let r ← refusal (.Overflow 5#i128) { c with overflows := false } (0#u32,0#u32) MachoTargetCases.symbol 0x4020#u64 16#usize
  match r with
  | .Ok _ => ok true
  | .Err _ => ok false
/-- `bl` at the start of a section, which is 0x20 bytes into the output's. -/
def MachoSectionPlace : Option Nat := observed do
  let c ← context 0#u32
  let x ← cut
  let text := { piece (toStr "__text") 0#u32 with relocs := vec 1#usize (Array.make 1#usize [⟨0#i32,0x2d000000#u32⟩]) }
  let c := { c with objects := Array.to_slice (Array.make 1#usize [{ x with
    sections := vec 1#usize (Array.make 1#usize [text])
    symbols := vec 1#usize (Array.make 1#usize [⟨0#u32,0x0f#u8,1#u8,0x80#u16,0x104#u64⟩]) }]) }
  let (_,out) ← apply_relocs true (Array.to_slice (Array.make 4#usize [0#u8,0#u8,0#u8,0x94#u8])) false c 0#u32 0#u32 ⟨0#u32,0x20#u64⟩
  ok (number out.val)
/-- `cut` with 16 bytes of data at 0x200, where symbol 1 is 2 bytes from the start and symbol 2 follows after 2 more. -/
def described (flags : Std.U32) : Result bald_macho_input.MachoObject := do
  let x ← cut
  ok { x with
    flags
    sections := vec 4#usize (Array.make 4#usize [strings 0x100#u64 3#u64 0#u32,strings 0x103#u64 4#u64 3#u32,strings 0x107#u64 2#u64 7#u32,
      { piece (toStr "__data") 0#u32 with addr := 0x200#u64, input_section := 2#u32 }])
    symbols := vec 3#usize (Array.make 3#usize [⟨0#u32,0x0e#u8,1#u8,0#u16,0x100#u64⟩,⟨0#u32,0x0f#u8,2#u8,0#u16,0x202#u64⟩,⟨0#u32,0x0f#u8,2#u8,0#u16,0x204#u64⟩])
    sym_sect := vec 3#usize (Array.make 3#usize [0#u32,3#u32,3#u32]) }
/-- A SUBTRACTOR at 0x206 that names symbol 1. -/
def subtractor : bald_macho_types.RelocationInfo := ⟨6#i32,0x1e000001#u32⟩
def MachoFieldDistance : Option Nat := observed do
  let x ← described 0#u32
  let d ← bald_macho_reloc_target.liveness.behind x { piece (toStr "__data") 0#u32 with addr := 0x200#u64, input_section := 2#u32 } subtractor
  ok d.val
/-- Symbol 2 is at 0x204 itself. -/
def MachoAtomPlace : Option Bool := observed do
  let x ← described 0x2000#u32
  bald_macho_reloc_target.SectionIndex.same_atom
    ⟨Array.to_slice (Array.make 1#usize [x]),none_,none_,none_,vec 1#usize (Array.make 1#usize [()])⟩ 0#u32 0x202#u64 0x204#u64
/-- The second byte of `e`, 4 bytes past the field. -/
def MachoDifferenceField : Option (Option (Nat × Nat × Nat)) := observed do
  let x ← cut
  let a ← bald_macho_reloc_target.liveness.difference_string x 0#u32 0x100#u64 4#i64 4#u64
  ok (a.map fun a => (a.1.val,a.2.1.val,a.2.2.val))
def minus (flags : Std.U32) (addend : Std.I64) : Option Int := observed do
  let x ← described flags
  let c ← context 0#u32
  let objects := Array.to_slice (Array.make 1#usize [x])
  let c := { c with
    objects, sections := ⟨objects,none_,none_,none_,vec 1#usize (Array.make 1#usize [()])⟩
    placements := ⟨⟨Array.to_slice (Array.make 2#usize [0#usize,4#usize]),
      vec 4#usize (Array.make 4#usize [some ⟨0#u32,0x20#u64⟩,some ⟨0#u32,0x40#u64⟩,some ⟨0#u32,0x10#u64⟩,some ⟨0#u32,0x50#u64⟩])⟩⟩ }
  let a ← RelocContext.symbol_minus c 0#u32 3#u32 subtractor ⟨6#i32,0x0e000000#u32⟩ addend
  ok ((a.map (·.val)).getD 0)
/-- The second byte of `e` again, which went to 0x4011, less the 4 bytes to the field. -/
def MachoFieldBehind := minus 0#u32 4#i64
/-- Symbol 2 is between symbol 1 and the field, so nobody wrote `.`. This is the end of `d`, whose piece went to 0x4040. -/
def MachoDifferenceAtom := minus 0x2000#u32 6#i64
/-- The chosen copy is no thread-local variable, but the one here is. -/
def MachoThreadChoice : Option Bool := observed do
  let c ← context 0x13#u32
  let r ← RelocContext.validate_tlv c 0#u32 0#u32
  match r with
  | .Ok _ => ok true
  | .Err _ => ok false
/-- The Mach header, which is in no section. -/
def MachoThreadHeader : Option Bool := observed do
  let c ← context 0x13#u32
  RelocContext.is_tlv_definition c (.Common 0#u64)
/-- The section of `context` as a job, with 4 bytes of relocations or none, in a section of the file or not, folded or not. -/
def filled (relocs : Bool) (zerofill folded : Bool) : Option Bool := observed do
  let c ← context 0#u32
  let outs := Array.to_slice (Array.make 1#usize [{ (← Slice.index_usize c.out_secs 0#usize) with zerofill }])
  let one := { piece (toStr "__text") 0#u32 with relocs := if relocs then vec 1#usize (Array.make 1#usize [⟨0#i32,0x2d000000#u32⟩]) else none_ }
  let r ← job outs c.placements (fun _ => folded) ⟨0#u32,0#u32⟩ one
  ok r.isSome
/-- A section whose bytes aren't in the file. -/
def MachoJobBlank := filled true true false
/-- A section that has the bytes of another. -/
def MachoJobFolded := filled true false true
end

end MachoRelocCases
