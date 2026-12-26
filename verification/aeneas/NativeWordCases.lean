import NativeArgv

/-! Observations on words that are not UTF-8. A text is known by its bytes, so equal texts are one word here. -/
open Aeneas Aeneas.Std Result bald_native_argv
namespace NativeWordCases

instance : Foreign Unit where
  type0 := List Std.U8
  function0 bytes := ok (Slice.len (.from (bytes.val.takeWhile (·.val < 128)) ((List.takeWhile_sublist _).length_le.trans bytes.property)))
  function1 text := ok (Slice.len (text : Slice Std.U8),0#usize)
  function2 bytes := ok (.Ok bytes.val)

def slice (bs : List Std.U8) : Slice Std.U8 := .from (bs.take 32) (by have := List.length_take_le 32 bs; scalar_tac)

/-- The class of a word if the driver knows every option: a directory, a bad value or unknown. -/
def class_ (bs : List Std.U8) : Option Nat :=
  match (classify_option (T0 := Unit) ⟨fun _ _ => ok true⟩ (slice bs) false ()).match with
  | .ok (.LibraryDirectory _) => some 0
  | .ok .UnsupportedValue => some 1
  | .ok .Unknown => some 2
  | _ => none

def X144 := class_ [45#u8,45#u8,255#u8]
def JoinedLibrary := class_ [45#u8,76#u8,255#u8]

def nats (bs : List Std.U8) : List Nat := bs.map (·.val)

def held (t : String) : List Nat := t.toByteArray.data.toList.map UInt8.toNat

def view (t : String) : Str := slice2 (alloc.string.String.bytes t)
where slice2 (bs : List Std.U8) : Slice Std.U8 := .from (bs.take 200) (by have := List.length_take_le 200 bs; scalar_tac)

/-- The word for an argument, without the marker's 28 bytes. -/
def word (bs : List Std.U8) (expand : Bool) : Option (List Nat) :=
  match (token bs expand).match with
  | .ok t => some ((held t).take 4 ++ (held t).drop 30)
  | _ => none

/-- What a parser that notes the word reads from it, and how many tokens that counts. -/
def claimed (bs : List Std.U8) : Option (List Nat × Nat) :=
  match (do
    let t ← token bs false
    let (s,tail) ← register (view t)
    let tokens ← match tail with
      | some tail => do let i ← identity tail; alloc.vec.Vec.push (alloc.vec.Vec.new (Std.Usize × Std.Usize)) i
      | none => ok (alloc.vec.Vec.new (Std.Usize × Std.Usize))
    Parse.word_bytes { active := true, tokens := tokens, consumed := 0#usize } s).match with
  | .ok (.Ok (some v),p) => some (nats v.val,p.consumed.val)
  | .ok (.Ok none,_) => some ([],0)
  | _ => none

/-- The name that a response reference opens. -/
def opened (bs : List Std.U8) : Option (List Nat) :=
  match (do
    let t ← token bs true
    response.native_reference (view t)).match with
  | .ok (.Ok (some (path,_))) => some (nats path)
  | _ => none

/-- Where the header lands. -/
def header (words : List (List Std.U8)) : Option (List Nat) :=
  match (transport_words (.from (words.take 4) (by have := List.length_take_le 4 words; scalar_tac)) false).match with
  | .ok v => some (v.val.map (·.length))
  | _ => none

def ReferenceRole := word [64#u8,255#u8] true
def OptionText := word [45#u8,111#u8,120#u8,61#u8,255#u8] false
def WholeOutput := claimed [45#u8,79#u8,117#u8,84#u8,58#u8,255#u8]
def ReadOnce := claimed [45#u8,255#u8]
def NulPath := claimed [255#u8,0#u8]
def ReferenceName := opened [64#u8,255#u8]
def HeaderPlace := header [[45#u8,114#u8,117#u8,110#u8],[97#u8],[255#u8]]

/-- Register a quoted decoy and a native word with the same spelling. Even
their end addresses coincide in this evaluation. -/
def selection (literal : Bool) : Option (List Nat × Nat × Bool) :=
  let a := view "--bald-internal-literal-file=--bald-internal-native-file=2dff"
  let b := view "--bald-internal-native-file=2dff"
  let start : Parse := { active := true, tokens := alloc.vec.Vec.new _, consumed := 0#usize }
  match (do
    let (_,p) ← Parse.prepare_word start a 0#usize
    let (_,q) ← Parse.prepare_word p b 0#usize
    let (v,r) ← Parse.positional_bytes q (if literal then a else b)
    let done ← Parse.finish r
    ok (v,r.consumed,done)).match with
  | .ok (.Ok v,c,done) => some ((nats v.val).take 2,c.val,match done with | .Ok _ => true | _ => false)
  | _ => none

def SkipTwin := selection true
def ReadTwin := selection false

end NativeWordCases
