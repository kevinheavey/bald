import ResponseBytes

/-! Observations on quotes, runs of backslashes and a byte order mark. -/
open Aeneas Aeneas.Std Result bald_response_bytes bald_response_bytes.quoting
namespace ResponseCases

instance : Foreign Unit where
  function0 bytes _ _ := ok (.Ok (.Native bytes))
  function1 bytes := ok (.Ok (.Native (.from bytes.val bytes.property)))

def bytes (text : String) : List Std.U8 := text.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩

def slice (bs : List Std.U8) : Slice Std.U8 := .from (bs.take 32) (by have := List.length_take_le 32 bs; scalar_tac)

/-- A quote is shown as `'`, a backslash as `/` and a line feed as `;`. -/
def shown (bs : List Std.U8) : String := String.ofList (bs.map fun b =>
  if b.val = 34 then '\'' else if b.val = 92 then '/' else if b.val = 10 then ';' else Char.ofNat b.val)

def value {α β} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok a => some (f a)
  | _ => none

def written (windows : Bool) (word : String) : Option String :=
  value (write_argument (alloc.vec.Vec.new Std.U8) (slice (bytes word)) windows) fun v => shown v.val

def word (windows : Bool) (text : String) : Option (String × Nat) :=
  let run := if windows then quoting.windows_word (slice (bytes text)) (alloc.vec.Vec.new Std.U8)
    else quoting.posix_word true (slice (bytes text)) (alloc.vec.Vec.new Std.U8)
  value run fun r => (shown r.2.val,r.1.val)

/-- Finish the word at the start of `text` from its byte at `cursor`. -/
def finish (windows : Bool) (text : String) (cursor : Std.Usize) : Option (String × Nat) :=
  value (response_word true (slice (bytes text)) 0#usize cursor windows (alloc.vec.Vec.new Std.U8)) fun r =>
    (match r.1 with
      | .Input at_ => shown (((bytes text).take at_.end.val).drop at_.start.val)
      | .Decoded at_ => shown ((r.2.2.val.take at_.end.val).drop at_.start.val),r.2.1.val)

/-- Split a whole file. -/
def split (text : String) : Option (List String) :=
  value (posix_words true (slice (bytes text)) (alloc.vec.Vec.new Std.U8)) fun r => r.1.val.map fun
    | .Input at_ => shown (((bytes text).take at_.end.val).drop at_.start.val)
    | .Decoded at_ => shown ((r.2.val.take at_.end.val).drop at_.start.val)

def WriteQuote := written true "a\\\"b"
def WriteEscape := written false "a\\b"
def ReadRun := word true "\"a\\\\\\\"b\" c"
def ReadEscape := word false "\"a\\\"b\" c"
def ReadPair := word true "\"a\"\"b\" c"
def QuoteAfterRun := finish true "a\\\"b c\" d" 2#usize
def QuoteThenText := finish false "\"a\"b c" 0#usize
def SplitPlain := split "ab  c"
def SplitSpaces := split "ab  c"

def MarkDropped : Option String :=
  match (read (.from ([239#u8,187#u8,191#u8] ++ bytes "x") (by simp [bytes]; scalar_tac)) false false).match with
  | .ok (.Ok (.Native v)) => some (shown v.val)
  | _ => none

end ResponseCases
