import LinkFinishOptions

/-! `--package-metadata`: a note that names the package of a program, as JSON. -/
namespace LinkFinish
open LinkObjects LinkEdit

private def hex (c : UInt8) : Option Nat :=
  let i := "0123456789abcdef".toList.idxOf (Char.ofNat c.toNat).toLower
  if i < 16 then some i else none

/-- `%` and two digits stand for a byte. GNU ld keeps any other `%`, which LLD refuses. -/
def unescape (lld : Bool) : List UInt8 → ResultOf (List UInt8)
  | 37::a::b::rest => match hex a,hex b with
    | some x,some y => ((16*x+y).toUInt8 :: ·) <$> unescape lld rest
    | _,_ => if lld then wrong else (37 :: ·) <$> unescape lld (a::b::rest)
  | c::rest => if lld && c == 37 then wrong else (c :: ·) <$> unescape lld rest
  | [] => .ok []
where
  wrong := .error "expected two hexadecimal digits after % in --package-metadata"

/-! ## JSON

GNU ld leaves out a text that is no JSON. It also refuses numbers that are too large and
escapes of halves of a character, which pass here. -/

private def space (s : List Char) : List Char := s.dropWhile [' ','\t','\r','\n'].contains

/-- The rest behind a string without its first quote. -/
private def string : List Char → Option (List Char)
  | '"'::s => some s
  | '\\'::'u'::a::b::c::d::s => if [a,b,c,d].all fun x => x.isDigit || "abcdef".toList.contains x.toLower then string s else none
  | '\\'::c::s => if "\"\\/bfnrt".toList.contains c then string s else none
  | c::s => if c.toNat < 32 || c == '\\' then none else string s
  | [] => none

private def digits : List Char → Option (List Char)
  | c::s => if c.isDigit then some (s.dropWhile Char.isDigit) else none
  | [] => none

private def number (s : List Char) : Option (List Char) := do
  let after := fun (cs s : List Char) => match s with
    | c::t => if cs.contains c then some t else none
    | [] => none
  let s := (after ['-'] s).getD s
  let s ← (after ['0'] s).or (digits s)
  let s ← match after ['.'] s with | some t => digits t | none => some s
  match after ['e','E'] s with | some t => digits ((after ['+','-'] t).getD t) | none => some s

mutual
/-- The rest behind one value. -/
private def value : Nat → List Char → Option (List Char)
  | 0,_ => none
  | n+1,s => match space s with
    | '"'::s => string s
    | '{'::s => match space s with | '}'::s => some s | _ => items n true s
    | '['::s => match space s with | ']'::s => some s | _ => items n false s
    | 't'::'r'::'u'::'e'::s | 'f'::'a'::'l'::'s'::'e'::s | 'n'::'u'::'l'::'l'::s => some s
    | s => number s
/-- The rest behind the items of an object or array. -/
private def items : Nat → Bool → List Char → Option (List Char)
  | 0,_,_ => none
  | n+1,named,s => do
    let s ← if !named then some s else
      match space s with
      | '"'::s => match space (← string s) with | ':'::s => some s | _ => none
      | _ => none
    match space (← value n s) with
    | ','::s => items n named s
    | c::s => if c == (if named then '}' else ']') then some s else none
    | [] => none
end

/-- One object or array and nothing else. -/
def isJson (text : String) : Bool :=
  let s := text.toList
  ((space s).head?.any fun c => c == '{' || c == '[') && (value (2*s.length+2) s).any (space · == [])

#guard ["{}"," [1, -0.5e+3,\t\"a\\u00e9\\n\"] ","{\"a\":{\"b\":[true,false,null]},\"c\":[[]]}"].all isJson
#guard ["","1","\"a\"","{","[1,]","{\"a\"}","{\"a\":1,}","[01]","[1.]","[\"\\x\"]","[\"\n\"]","{} {}","[1 2]","{1:2}"].all (!isJson ·)

/-- The contents of the note, or none if GNU ld leaves it out with a warning. They end with a zero byte.
GNU ld also counts the padding, and stops at a zero byte in the text. -/
def readPackage (lld : Bool) (text : String) : ResultOf (Option ByteArray) := do
  let names := if lld then [] else [("comma",","),("lbrace","{"),("rbrace","}"),("quot","\""),("space"," ")]
  let text := names.foldl (fun s (name,c) => s.replace s!"%[{name}]" c) text
  let bytes ← unescape lld text.toUTF8.toList
  if lld then return some ⟨(bytes ++ [0]).toArray⟩
  let bytes := bytes.takeWhile (· != 0)
  unless (String.fromUTF8? ⟨bytes.toArray⟩).any isJson do return none
  return some ⟨(bytes ++ List.replicate (4-bytes.length%4) 0).toArray⟩

private def example_ (lld : Bool) (text : String) : Option (Option (List Char)) :=
  (readPackage lld text).toOption.map (·.map fun b => b.toList.map (Char.ofNat ·.toNat))
#guard example_ false "%[lbrace]%22a%22:%[quot]%zz%4%[quot]%7D" == some (some "{\"a\":\"%zz%4\"}\x00\x00\x00".toList)
#guard example_ false "{}%00x" == some (some "{}\x00\x00".toList)
#guard example_ false "%[COMMA]" == some none
#guard example_ true "%7b%7D%00x" == some (some "{}\x00x\x00".toList)
#guard example_ true "%[comma]" == none && example_ true "{}%4" == none

/-- The whole note of the package, with this order of bytes. -/
def packageNote (f : Relr.Elf.Format) (text : ByteArray) : ByteArray :=
  let le := f.encode 4
  le 4 ++ le text.size ++ le 0xcafe1a7e ++ "FDO\x00".toUTF8 ++ text ++ ⟨Array.replicate ((4-text.size%4)%4) 0⟩

end LinkFinish
