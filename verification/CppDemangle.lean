import Std.Data.HashMap

/-! Names of C++ in the text that `c++filt -i` prints, for `extern "C++"` in version scripts. Follows the mangling rules of the Itanium C++
ABI and the spelling of GNU's libiberty. -/
namespace CppDemangle

/-- Why there is no text. Linkers compare the raw name if it isn't mangled. -/
inductive Failure where
  /-- GNU does not read it either. -/
  | raw
  | other
  | unsupported (what : String)

inductive Node where
  | text (s : String)
  | join (scope name : Node)
  | template (name : Node) (args : List Node)
  /-- The parameter with this number. `id` tells apart the places in the name that say so. -/
  | param (i id : Nat)
  /-- The arguments that one parameter pack stands for. -/
  | pack (xs : List Node)
  | expansion (x : Node)
  | function (result : Option Node) (params : List Node) (after : String)
  | array (size : Option Node) (x : Node)
  | pointer (mark : String) (x : Node)
  | qualified (x : Node) (word : String)
  | member (scope x : Node)
  | constructor (x : Node)
  | destructor (x : Node)
  | conversion (x : Node)
  | tagged (x : Node) (tag : String)
  | labelled (label : String) (x : Node)
  /-- A name with its type. Its template arguments are those that `param` refers to. -/
  | entity (name : Node) (type : Node)
  | within (function entity : Node)
  | lambda (params : List Node) (i : Nat)
  /-- Text with nodes in it. -/
  | phrase (xs : List Node)
  | listed (separator : String) (xs : List Node)
  | group (x : Node)
  | literal (type : Node) (negative : Bool) (value : String)
  /-- What a template requires of its arguments. It stands behind them. -/
  | requires (x : Node)
  deriving Inhabited, BEq

/-! ## Reading -/

structure Reader where
  rest : List Char
  known : Array Node := #[]
  /-- In the type of a conversion operator, arguments belong to the operator. -/
  converting : Bool := false
  /-- How many parameters were read. -/
  params : Nat := 0

abbrev M := StateT Reader (Except Failure)

private def fail {α} : M α := throw .other
private def unsupported {α} (s : String) : M α := throw (.unsupported s)
private def peek : M (Option Char) := do return (← get).rest.head?
private def look (s : String) : M Bool := do return s.toList.isPrefixOf (← get).rest
private def drop (n : Nat) : M Unit := modify fun r => {r with rest := r.rest.drop n}
private def take (s : String) : M Bool := do
  if ← look s then drop s.length; return true
  return false
private def expect (s : String) : M Unit := do unless ← take s do fail
private def learn (n : Node) : M Node := do modify fun r => {r with known := r.known.push n}; return n

private def digits : M String := do
  let ds := (← get).rest.takeWhile Char.isDigit
  drop ds.length
  return String.ofList ds
private def number : M Nat := do
  let ds ← digits
  match ds.toNat? with
  | some n => return n
  | none => fail

/-- `_` is 0 and `n_` is n+1, with the digits of the given base. -/
private def sequence (base : Nat) : M Nat := do
  let ds := (← get).rest.takeWhile fun c => c.isDigit || (base == 36 && c.isUpper)
  drop ds.length
  expect "_"
  if ds.isEmpty then return 0
  return 1 + ds.foldl (fun n c => n*base + if c.isDigit then c.toNat-48 else c.toNat-55) 0

private def sourceName : M String := do
  let n ← number
  let cs := (← get).rest.take n
  if n == 0 || cs.length < n then fail
  drop n
  let s := String.ofList cs
  return if s.startsWith "_GLOBAL_" && (s.toList[8]?.any "_.$".toList.contains) && s.toList[9]? == some 'N' then "(anonymous namespace)" else s

private def basic : Char → Option String
  | 'v' => "void" | 'w' => "wchar_t" | 'b' => "bool" | 'c' => "char" | 'a' => "signed char" | 'h' => "unsigned char" | 's' => "short"
  | 't' => "unsigned short" | 'i' => "int" | 'j' => "unsigned int" | 'l' => "long" | 'm' => "unsigned long" | 'x' => "long long"
  | 'y' => "unsigned long long" | 'n' => "__int128" | 'o' => "unsigned __int128" | 'f' => "float" | 'd' => "double" | 'e' => "long double"
  | 'g' => "__float128" | 'z' => "..." | _ => none

private def basicD : Char → Option String
  | 'f' => "decimal32" | 'd' => "decimal64" | 'e' => "decimal128" | 'h' => "half" | 's' => "char16_t" | 'i' => "char32_t" | 'u' => "char8_t"
  | 'a' => "auto" | 'c' => "decltype(auto)" | 'n' => "decltype(nullptr)" | _ => none

/-- Code, spelling and number of operands. -/
private def operators : List (String × String × Nat) :=
  [("aN","&=",2),("aS","=",2),("aa","&&",2),("ad","&",1),("an","&",2),("at","alignof ",1),("aw","co_await ",1),("az","alignof ",1),("cl","()",2),("cm",",",2),("co","~",1),
   ("dV","/=",2),("da","delete[] ",1),("de","*",1),("dl","delete ",1),("ds",".*",2),("dt",".",2),("dv","/",2),("eO","^=",2),("eo","^",2),("eq","==",2),("ge",">=",2),("gs","::",1),
   ("gt",">",2),("ix","[]",2),("lS","<<=",2),("le","<=",2),("ls","<<",2),("lt","<",2),("mI","-=",2),("mL","*=",2),("mi","-",2),("ml","*",2),("mm","--",1),("na","new[]",3),
   ("ne","!=",2),("ng","-",1),("nt","!",1),("nw","new",3),("oR","|=",2),("oo","||",2),("or","|",2),("pL","+=",2),("pl","+",2),("pm","->*",2),("pp","++",1),("ps","+",1),
   ("pt","->",2),("qu","?",3),("rM","%=",2),("rS",">>=",2),("rm","%",2),("rs",">>",2),("ss","<=>",2),("st","sizeof ",1),("sz","sizeof ",1),("tr","throw",0),("tw","throw ",1)]

/-- A class of the standard library that has a code. A constructor needs its full name, which stands behind the short one. -/
private def standard : Char → Option (String × String × String)
  | 'a' => some ("allocator","allocator","")
  | 'b' => some ("basic_string","basic_string","")
  | 's' => some ("string","basic_string","<char, std::char_traits<char>, std::allocator<char> >")
  | 'i' => some ("istream","basic_istream","<char, std::char_traits<char> >")
  | 'o' => some ("ostream","basic_ostream","<char, std::char_traits<char> >")
  | 'd' => some ("iostream","basic_iostream","<char, std::char_traits<char> >")
  | _ => none

/-- The qualifiers of a member function: r, V, K, then R or O. -/
private def memberQualifiers : M String := do
  let mut words := ""
  if ← take "r" then words := " restrict" ++ words
  if ← take "V" then words := " volatile" ++ words
  if ← take "K" then words := " const" ++ words
  if ← take "R" then words := words ++ " &"
  else if ← take "O" then words := words ++ " &&"
  return words

/-- A template name that isn't a constructor, destructor or conversion has its result type in its mangling. -/
private partial def resultful : Node → Bool
  | .template n _ => !special n
  | .within _ n => resultful n
  | .labelled _ n => resultful n
  | _ => false
where special : Node → Bool
  | .constructor _ | .destructor _ | .conversion _ => true
  | .join _ n => special n
  | .tagged n _ => special n
  | _ => false

mutual
partial def tags (n : Node) : M Node := do
  if ← take "B" then tags (.tagged n (← sourceName)) else return n

/-- The last part of a name. `scope` is what a constructor is named after. -/
partial def unqualified (scope : Option Node) : M Node := do
  let _ ← take "F"
  let _ ← take "L"
  match ← peek with
  | none => fail
  | some c =>
    if c.isDigit then return ← tags (.text (← sourceName))
    if c == 'C' then
      drop 1
      let inherited ← take "I"
      let some k ← peek | fail
      unless "12345".toList.contains k do fail
      drop 1
      -- An inherited one has the name of the class that declares it.
      if inherited then return ← tags (.constructor (lastPart (← type)))
      let some s := scope | fail
      return ← tags (.constructor s)
    if c == 'D' then
      if ← take "DC" then
        let mut xs := []
        while !(← take "E") do xs := .text (← sourceName) :: xs
        return .phrase [.text "[",.listed ", " xs.reverse,.text "]"]
      drop 1
      let some k ← peek | fail
      unless "01245".toList.contains k do fail
      drop 1
      let some s := scope | fail
      return ← tags (.destructor s)
    if c == 'U' then
      if ← take "Ul" then
        let ps ← parameters
        expect "E"
        return ← tags (.lambda ps (← sequence 10))
      if ← take "Ut" then return ← tags (.text s!"\{unnamed type#{(← sequence 10)+1}}")
      fail
    if c.isLower then return ← tags (← operatorName)
    fail
partial def operatorName : M Node := do
  if ← take "cv" then
    let old := (← get).converting
    modify ({· with converting := true})
    let t ← type
    modify ({· with converting := old})
    return .conversion t
  if ← take "li" then return .text ("operator\"\" " ++ (← sourceName))
  if ← take "v" then
    drop 1
    return .text ("operator " ++ (← sourceName))
  let code := String.ofList ((← get).rest.take 2)
  let some (_,s,_) := operators.find? (·.1 == code) | fail
  drop 2
  let s := s.trimAsciiEnd.toString
  return .text (if s.front.isAlpha then "operator " ++ s else "operator" ++ s)

partial def substitution (prefixed : Bool) : M Node := do
  expect "S"
  let some c ← peek | fail
  if c == '_' || c.isDigit || c.isUpper then
    let i ← sequence 36
    let some n := (← get).known[i]? | fail
    return n
  let some (short,full,args) := standard c | fail
  drop 1
  let next ← peek
  let whole := prefixed && (next == some 'C' || next == some 'D')
  let n := Node.join (.text "std") (if whole && args != "" then .labelled args (.text full) else .text short)
  if next == some 'B' then learn (← tags n) else return n

/-- A name between N and E. -/
partial def nested : M Node := do
  let mut here : Option Node := none
  let mut done := false
  while !done do
    let some c ← peek | fail
    if c == 'E' then
      drop 1
      done := true
    else
      let mut fresh := true
      if c == 'S' && !(← look "St") then
        if here.isSome then fail
        let n ← substitution true
        fresh := false
        here := some n
      else if c == 'S' then
        drop 2
        if here.isSome then fail
        here := some (.text "std")
        fresh := false
      else if c == 'I' then
        let some n := here | fail
        here := some (.template n (← arguments))
      else if c == 'T' then
        if here.isSome then fail
        here := some (← templateParam)
      else if c == 'D' && ((← look "Dt") || (← look "DT")) then
        if here.isSome then fail
        here := some (← decltype)
      else if c == 'M' then
        drop 1
        fresh := false
      else
        -- The class whose constructor this is.
        let n ← unqualified (here.map lastPart)
        here := some (match here with
          | some s => .join s n
          | none => n)
      if fresh && (← peek) != some 'E' then
        if let some n := here then discard <| learn n
  match here with
  | some n => return n
  | none => fail

/-- The name of a class without its scope and template arguments. -/
partial def lastPart : Node → Node
  | .join _ n => lastPart n
  | .template n _ => lastPart n
  | .tagged n _ => lastPart n
  | .labelled _ n => lastPart n
  | n => n

partial def arguments : M (List Node) := do
  expect "I"
  argumentsTo
partial def argumentsTo : M (List Node) := do
  let mut xs := []
  while !(← take "E") do xs := (← argument) :: xs
  return xs.reverse
partial def argument : M Node := do
  if ← take "Q" then return .requires (← expression)
  -- binutils 2.42 does not know arguments that say their kind.
  if ["Tn","Tt","Tk","Tp"].any (·.toList.isPrefixOf (← get).rest) then throw .raw
  if (← take "J") || (← take "I") then return .pack (← argumentsTo)
  if ← take "X" then
    let x ← expression
    expect "E"
    return x
  if ← look "L" then return ← primary
  type

partial def templateParam : M Node := do
  expect "T"
  -- Nor parameters of an inner level, or requirements in braces.
  if ← look "L" then throw .raw
  let id := (← get).params
  modify ({· with params := id+1})
  return .param (← sequence 10) id

/-- Returns the name, and the qualifiers of a member function. -/
partial def name : M (Node × String) := do
  if ← take "N" then
    let quals ← memberQualifiers
    return (← nested,quals)
  if ← take "Z" then
    let f ← encoding false
    expect "E"
    if ← take "s" then
      discard <| discriminator
      return (.within f (.text "string literal"),"")
    let mut default := none
    if ← take "d" then default := some (← sequence 10)
    let (n,quals) ← name
    if !(n matches .lambda ..) && !(n matches .text "{") then discard <| discriminator
    let n := match default with
      | some i => .join (.text s!"\{default arg#{i+1}}") n
      | none => n
    return (.within f n,quals)
  if (← look "S") && !(← look "St") then
    let n ← substitution false
    if ← look "I" then return (.template n (← arguments),"")
    return (n,"")
  let std ← take "St"
  let n ← unqualified none
  let n := if std then Node.join (.text "std") n else n
  if ← look "I" then
    discard <| learn n
    return (.template n (← arguments),"")
  return (n,"")

partial def discriminator : M Unit := do
  if ← take "__" then
    discard <| number
    expect "_"
  else if ← look "_" then
    if (← get).rest[1]?.any Char.isDigit then drop 2

partial def parameters : M (List Node) := do
  let mut xs := []
  while !((← peek) == none || (← look "E") || (← look ".") || (← look "Q") || (((← look "RE") || (← look "OE")))) do xs := (← type) :: xs
  return if xs == [.text "void"] then [] else xs.reverse

partial def type : M Node := do
  let some c ← peek | fail
  if let some s := basic c then
    drop 1
    return .text s
  match c with
  | 'r' | 'V' | 'K' =>
    let mut words := []
    if ← take "r" then words := " restrict" :: words
    if ← take "V" then words := " volatile" :: words
    if ← take "K" then words := " const" :: words
    -- A function gets one number together with its qualifiers.
    let after := "".intercalate words
    if ← look "F" then return ← functionType after
    if ← take "Do" then return ← functionType (" noexcept" ++ after)
    learn (words.foldl .qualified (← type))
  | 'P' => drop 1; learn (.pointer "*" (← type))
  | 'R' => drop 1; learn (.pointer "&" (← type))
  | 'O' => drop 1; learn (.pointer "&&" (← type))
  | 'C' => drop 1; learn (.qualified (← type) " _Complex")
  | 'G' => drop 1; learn (.qualified (← type) " _Imaginary")
  | 'U' =>
    drop 1
    let s ← sourceName
    let args ← if ← look "I" then some <$> arguments else pure none
    let x ← type
    match args with
    | none => learn (.qualified x (" " ++ s))
    | some _ => unsupported "a vendor qualifier with arguments"
  | 'u' =>
    drop 1
    let n := Node.text (← sourceName)
    learn (← if ← look "I" then .template n <$> arguments else pure n)
  | 'F' => functionType ""
  | 'A' =>
    drop 1
    let size ← match ← peek with
      | some '_' => pure none
      | some c => if c.isDigit then some <$> .text <$> digits else some <$> expression
      | none => fail
    expect "_"
    learn (.array size (← type))
  | 'M' =>
    drop 1
    let s ← type
    learn (.member s (← type))
  | 'T' =>
    if (← look "Ts") || (← look "Tu") || (← look "Te") then
      drop 2
      return ← learn (← name).1
    let p ← learn (← templateParam)
    if (← look "I") then
      if (← get).converting then
        -- GNU reads arguments of the parameter only if more arguments follow, which are the operator's.
        let old ← get
        let args ← arguments
        if ← look "I" then return ← learn (.template p args)
        set old
        return p
      return ← learn (.template p (← arguments))
    return p
  | 'S' =>
    if ← look "St" then return ← learn (← name).1
    let n ← substitution false
    if ← look "I" then return ← learn (.template n (← arguments))
    return n
  | 'D' =>
    let some k := (← get).rest[1]? | fail
    if let some s := basicD k then
      drop 2
      return .text s
    match k with
    | 't' | 'T' => learn (← decltype)
    | 'p' => drop 2; learn (.expansion (← type))
    | 'o' => drop 2; functionType " noexcept"
    | 'O' =>
      drop 2
      let x ← expression
      expect "E"
      match ← functionType "" with
      | .function r ps after => learn (.phrase [.function r ps after,.text " noexcept(",x,.text ")"])
      | _ => fail
    | 'x' => drop 2; functionType " transaction_safe"
    | 'v' =>
      drop 2
      let size ← if ← take "_" then expression else .text <$> digits
      expect "_"
      let x ← type
      learn (.phrase [x,.text " __vector(",size,.text ")"])
    | 'F' =>
      drop 2
      let n ← digits
      if ← take "b" then return .text "std::bfloat16_t"
      if ← take "x" then return .text s!"_Float{n}x"
      expect "_"
      return .text s!"_Float{n}"
    | 'B' =>
      drop 2
      let n ← digits
      expect "_"
      return .text s!"signed _BitInt({n})"
    | 'U' =>
      drop 2
      let n ← digits
      expect "_"
      return .text s!"unsigned _BitInt({n})"
    | 'k' | 'K' => unsupported "a constrained placeholder"
    | _ => fail
  | _ =>
    if c.isDigit || c == 'N' || c == 'Z' then learn (← name).1 else fail

partial def functionType (after : String) : M Node := do
  expect "F"
  let _ ← take "Y"
  let r ← type
  let ps ← parameters
  let ref ← if ← take "R" then pure " &" else if ← take "O" then pure " &&" else pure ""
  expect "E"
  learn (.function (some r) ps (ref ++ after))

partial def decltype : M Node := do
  unless (← take "Dt") || (← take "DT") do fail
  let x ← expression
  expect "E"
  return .phrase [.text "decltype (",x,.text ")"]

partial def primary : M Node := do
  expect "L"
  if (← look "_Z") || (← look "Z") then
    let _ ← take "_"
    expect "Z"
    let x ← encoding true
    expect "E"
    return x
  let t ← type
  let negative ← take "n"
  let s := (← get).rest.takeWhile (· != 'E')
  drop s.length
  expect "E"
  return .literal t negative (String.ofList s)

partial def expressions : M (List Node) := do
  let mut xs := []
  while !(← take "E") do xs := (← expression) :: xs
  return xs.reverse

partial def expression : M Node := do
  let some c ← peek | fail
  if c == 'L' then return ← primary
  if c == 'T' then return ← templateParam
  if ← take "sp" then
    return .expansion (← expression)
  if ← take "sr" then
    let t ← if (← peek).any Char.isDigit then
        -- Scopes and an E. They have no numbers.
        let mut whole := none
        while !(← take "E") do
          let n ← unqualified none
          let n := match whole with | some s => .join s n | none => n
          whole := some (← if ← look "I" then .template n <$> arguments else pure n)
        match whole with | some n => pure n | none => fail
      else type
    let n ← unqualified none
    let whole := Node.join t n
    if ← look "I" then return .template whole (← arguments)
    return whole
  if ← take "fpT" then return .text "this"
  if ← take "fp" then
    discard <| memberQualifiers
    return .text s!"\{parm#{(← sequence 10)+1}}"
  if (← look "il") || (← look "tl") then
    let typed ← look "tl"
    drop 2
    let t ← if typed then type else pure (.text "")
    return .phrase [t,.text "{",.listed ", " (← expressions),.text "}"]
  if ← take "sZ" then
    let x ← if ← look "T" then templateParam else expression
    return .phrase [.text "sizeof...(",x,.text ")"]
  if ← take "cv" then
    let t ← type
    if ← take "_" then return .phrase [.group t,.text "(",.listed ", " (← expressions),.text ")"]
    return .phrase [.group t,.group (← expression)]
  for (code,word) in [("sc","static_cast"),("cc","const_cast"),("dc","dynamic_cast"),("rc","reinterpret_cast")] do
    if ← take code then
      let t ← type
      return .phrase [.text (word ++ "<"),t,.text ">",.group (← expression)]
  for (code,word) in [("ti","typeid "),("te","typeid "),("st","sizeof "),("at","alignof ")] do
    if ← take code then return .phrase [.text word,.group (← if code == "te" then expression else type)]
  if ← take "nx" then return .phrase [.text "noexcept ",.group (← expression)]
  if (← look "rq") || (← look "rQ") then throw .raw
  for (code,first,second) in [("fl","(...",""),("fr","(","...)"),("fL","(",""),("fR","(","")] do
    if ← take code then
      let op := String.ofList ((← get).rest.take 2)
      let some (_,s,_) := operators.find? (·.1 == op) | fail
      drop 2
      let x := Node.group (← expression)
      if second != "" then return .phrase [.text first,x,.text (s ++ second)]
      if code == "fl" then return .phrase [.text (first ++ s),x,.text ")"]
      return .phrase [.text first,x,.text (s ++ "..." ++ s),.group (← expression),.text ")"]
  if (← look "gsn") || (← look "nw") || (← look "na") then
    let front := if ← take "gs" then "::new" else "new"
    let front := if ← take "na" then front ++ "[]" else front
    let _ ← take "nw"
    let mut places := []
    while !(← take "_") do places := (← expression) :: places
    let t ← type
    let made := Node.phrase [.text (front ++ " "),.phrase (if places.isEmpty then [] else [.text "(",.listed ", " places.reverse,.text ") "]),t]
    if ← take "E" then return made
    expect "pi"
    return .phrase [made,.text "(",.listed ", " (← expressions),.text ")"]
  if c.isDigit || (← look "on") || (← look "gs") then
    let glob ← take "gs"
    let _ ← take "on"
    let n ← unqualified none
    let n := if glob then .phrase [.text "::",n] else n
    if ← look "I" then return .template n (← arguments)
    return n
  let code := String.ofList ((← get).rest.take 2)
  let some (_,s,k) := operators.find? (·.1 == code) | unsupported s!"the expression {code}"
  drop 2
  match code with
  | "cl" =>
    let f ← expression
    return .phrase [match f with | .entity n _ => n | _ => .group f,.text "(",.listed ", " (← expressions),.text ")"]
  | "ix" => return .phrase [.group (← expression),.text "[",← expression,.text "]"]
  | "dt" | "pt" =>
    let x ← expression
    return .phrase [.group x,.text s,← expression]
  | "qu" =>
    let a ← expression
    let b ← expression
    return .phrase [.group a,.text "?",.group b,.text " : ",.group (← expression)]
  | "pp" | "mm" =>
    let front ← take "_"
    let x ← expression
    return .phrase (if front then [.text s,.group x] else [.group x,.text s])
  | _ =>
    if k == 0 then return .text s
    if k == 1 then
      let x ← expression
      -- GNU leaves out the parentheses of a function's name.
      return .phrase [.text s,match code,x with
        | "ad",.entity (.join a b) (.function _ _ "") => .join a b
        | _,_ => .group x]
    let a ← expression
    let b ← expression
    let whole := Node.phrase [.group a,.text s,.group b]
    return if code == "gt" then .phrase [.text "(",whole,.text ")"] else whole

partial def encoding (whole : Bool) : M Node := do
  if ← look "T" then return ← specialT
  if ← look "G" then return ← specialG
  let (n,quals) ← name
  let next ← peek
  if next == none || next == some 'E' || next == some '.' then
    return if quals.isEmpty then n else .labelled quals n
  let result ← if resultful n then some <$> type else pure none
  let ps ← parameters
  -- binutils 2.42 does not know requirements at the end.
  if ← look "Q" then throw .raw
  let _ := whole
  return .entity n (.function result ps quals)

partial def offset : M Unit := do
  let one := do
    let _ ← take "n"
    discard <| number
    expect "_"
  if ← take "h" then one
  else if ← take "v" then one; one
  else fail

partial def specialT : M Node := do
  drop 1
  let some c ← peek | fail
  drop 1
  let labelled (s : String) (x : M Node) : M Node := do return .phrase [.text s,← x]
  match c with
  | 'V' => labelled "vtable for " type
  | 'T' => labelled "VTT for " type
  | 'I' => labelled "typeinfo for " type
  | 'S' => labelled "typeinfo name for " type
  | 'F' => labelled "typeinfo fn for " type
  | 'h' =>
    modify fun r => {r with rest := 'h'::r.rest}
    offset
    labelled "non-virtual thunk to " (encoding false)
  | 'v' =>
    modify fun r => {r with rest := 'v'::r.rest}
    offset
    labelled "virtual thunk to " (encoding false)
  | 'c' => offset; offset; labelled "covariant return thunk to " (encoding false)
  | 'C' =>
    let derived ← type
    discard <| number
    expect "_"
    return .phrase [.text "construction vtable for ",← type,.text "-in-",derived]
  | 'H' => labelled "TLS init function for " (do return (← name).1)
  | 'W' => labelled "TLS wrapper function for " (do return (← name).1)
  | 'A' => labelled "template parameter object for " argument
  | _ => fail

partial def specialG : M Node := do
  drop 1
  let some c ← peek | fail
  drop 1
  match c with
  | 'V' => return .phrase [.text "guard variable for ",(← name).1]
  | 'R' =>
    let n := (← name).1
    let i ← digits
    -- GNU does not know the form with an underscore, which compilers use.
    if (← peek) == some '_' then throw .raw
    return .phrase [.text s!"reference temporary #{if i.isEmpty then "0" else i} for ",n]
  | 'A' => return .phrase [.text "hidden alias for ",← encoding false]
  | 'T' =>
    if ← take "n" then return .phrase [.text "non-transaction clone for ",← encoding false]
    let _ ← take "t"
    return .phrase [.text "transaction clone for ",← encoding false]
  | _ => fail
end

/-! ## Writing -/

/-- What surrounds a type, from the inside out. -/
inductive Around where
  | mark (s : String)
  | word (s : String)
  | member (scope : String)
  | size (s : String)
  /-- A function's own name and parameters, whose result this type is. -/
  | tail (s : String)

structure Printer where
  /-- The arguments that parameters refer to. Those of an inner template can refer to the next list. -/
  scopes : List (List Node) := []
  /-- The element of a pack that is being written. -/
  index : Option Nat := none
  /-- Its parameters have no arguments. -/
  lambda : Bool := false

private partial def argumentsOf : Node → List Node
  | .template _ xs => xs
  | .within _ n => argumentsOf n
  | .labelled _ n => argumentsOf n
  | _ => []

private def Printer.args (p : Printer) : List Node := p.scopes.headD []
private def Printer.outer (p : Printer) : Printer := {p with scopes := p.scopes.tail}

/-- How many elements the packs in a pattern have. -/
private partial def packs (p : Printer) : Node → Option Nat
  | .param i _ => match p.args[i]? with
    | some (.pack xs) => some xs.length
    | _ => none
  | .join a b | .member a b | .entity a b | .within a b => (packs p a).or (packs p b)
  | .template a xs => (packs p a).or (xs.findSome? (packs p))
  | .function r xs _ => (r.bind (packs p)).or (xs.findSome? (packs p))
  | .array _ x | .pointer _ x | .qualified x _ | .constructor x | .destructor x | .conversion x | .tagged x _ | .labelled _ x | .group x => packs p x
  | .phrase xs | .listed _ xs => xs.findSome? (packs p)
  | .literal t _ _ => packs p t
  | _ => none

/-- GNU looks up a parameter behind a reference where it wrote that first, even if the name repeats it (S_) inside of another template. -/
abbrev W := StateM (Std.HashMap Nat (List (List Node)))

/-- `inside` a parenthesis nothing separates a pointer from what it points to. -/
private def applied (inside : Bool) (base : String) : List Around → String
  | [] => base
  | x :: xs =>
    let space := if base.isEmpty || " (".toList.contains base.back || inside && "*&".toList.contains base.back then "" else " "
    applied inside (base ++ match x with
      | .mark s | .word s | .size s => s
      | .member s => space ++ s ++ "::*"
      | .tail s => space ++ s) xs

/-- What a parameter stands for, and where to write that. -/
private def resolved (p : Printer) (n : Node) : Printer × Node :=
  match n with
  | .param i _ => match p.args[i]? with
    | some (.pack xs) => (p.outer,match p.index with
      | some k => xs[k]?.getD (.text "")
      | none => .pack xs)
    | some m => (p.outer,m)
    | none => (p,n)
  | _ => (p,n)

/-- GNU leaves a separator behind an empty pack. -/
private def joined (separator : String) (xs : List String) : String :=
  xs.foldr (init := "") fun x rest => if rest.isEmpty then x else x ++ separator ++ rest

mutual
partial def listed (p : Printer) (separator : String) (xs : List Node) : W String := do
  return joined separator (← texts p xs)

/-- The texts of the elements, and an empty one for an empty pack. -/
partial def texts (p : Printer) (xs : List Node) : W (List String) := do
  return (← xs.mapM fun x => return match ← one p x with | [] => [""] | ys => ys).flatten

partial def one (p : Printer) (x : Node) : W (List String) :=
  match resolved p x with
  | (q,.pack ys) => ys.mapM (write q · [])
  | (_,.expansion y) => match packs p y with
    | some n => (List.range n).mapM fun k => write {p with index := some k} y []
    | none => return [(← plain p (.group y)) ++ "..."]
  | _ => return [← write p x []]

partial def bracketed (p : Printer) (xs : List Node) : W String := do
  let all ← texts p (xs.filter fun | .requires _ => false | _ => true)
  let s := joined ", " all
  -- GNU writes no space if an empty pack stands between.
  let ends := all.length < 2 || all.getLast? != some ""
  return "<" ++ s ++ (if s.back == '>' && ends then " >" else ">")

/-- The text of a type with what surrounds it. -/
partial def write (p : Printer) (n : Node) (around : List Around) : W String := do
  match n with
  | .param .. => match resolved p n with
    | (_,.param i _) => return applied false s!"auto:{i+1}" around
    | (q,m) => write q m around
  | .pointer s x =>
    let mut q := p
    if let .param _ id := x then
      if s != "*" && !p.lambda then
        match (← get)[id]? with
        | some scopes => q := {p with scopes}
        | none => modify (·.insert id p.scopes)
    -- References to references collapse.
    let (p,x) := resolved q x
    match s,x with
    | "&&",.pointer "&" _ | "&",.pointer "&" _ | "&&",.pointer "&&" _ => write p x around
    | "&",.pointer "&&" y => write p (.pointer "&" y) around
    | _,_ => write p x (.mark s :: around)
  | .qualified x s =>
    match resolved p x with
    -- The elements of an array are constant, not the array.
    | (q,.array size z) => write q (.array size (.qualified z s)) around
    | (_,y) => if y matches .qualified _ " const" && s == " const" then write p x around else write p x (.word s :: around)
  | .member s x => write p x (.member (← write p s []) :: around)
  | .array size x =>
    let own := "[" ++ (← match size with | some s => write p s [] | none => pure "") ++ "]"
    if x matches .array .. then write p x (.size own :: around) else
      let (dims,outer) := around.span fun | .size _ => true | _ => false
      let all := "".intercalate (dims.map fun | .size s => s | _ => "") ++ own
      write p x [.tail (if outer.isEmpty then all else "(" ++ applied true "" outer ++ ") " ++ all)]
  | .function r ps after =>
    let params := "(" ++ (← listed p ", " ps) ++ ")" ++ after
    let own := match around with
      | [] => params
      | .tail s :: rest => applied false (s ++ params) rest
      | _ => "(" ++ applied true "" around ++ ")" ++ params
    match r with
    | some r => write p r [.tail own]
    | none => return own
  | .entity n t =>
    let q := match argumentsOf n with | [] => p | xs => {p with scopes := xs :: p.scopes}
    match t with
    | .function r ps after =>
      -- The result comes first, also for the references in it.
      if let some r := r then discard <| write q r []
      let needs ← (q.args.filterMap fun | .requires x => some x | _ => none).mapM fun x => return " requires " ++ (← write q x [])
      let needs := if (argumentsOf n).isEmpty then "" else String.join needs
      let own := (← write p n []) ++ "(" ++ (← listed q ", " ps) ++ ")" ++ after ++ needs
      match r with
      | some r => write q r [.tail own]
      | none => return own
    | _ => write p n []
  | n => return applied false (← plain p n) around

partial def plain (p : Printer) (n : Node) : W String := do
  match n with
  | .text s => return s
  | .join a b => return (← write p a []) ++ "::" ++ (← write p b [])
  | .template n xs =>
    let s ← write p n []
    -- An operator's sign must not join the bracket.
    return s ++ (if s.back == '<' then " " else "") ++ (← bracketed p xs)
  | .pack xs => listed p ", " xs
  | .expansion x => listed p ", " [.expansion x]
  | .constructor x => write p x []
  | .destructor x => return "~" ++ (← write p x [])
  | .conversion x => return "operator " ++ (← write p x [])
  | .tagged x s => return (← write p x []) ++ "[abi:" ++ s ++ "]"
  | .labelled s x => return (← write p x []) ++ s
  | .within f n =>
    let f := match f with | .entity n (.function _ ps after) => .entity n (.function none ps after) | f => f
    return (← write p f []) ++ "::" ++ (← write p n [])
  | .lambda ps i => return "{lambda(" ++ (← listed {scopes := [], lambda := true} ", " ps) ++ s!")#{i+1}}"
  | .phrase xs => return "".intercalate (← xs.mapM (write p · []))
  | .listed s xs => listed p s xs
  | .group x => if x matches .text _ | .join .. then write p x [] else return "(" ++ (← write p x []) ++ ")"
  | .literal t negative v =>
    let sign := if negative then "-" else ""
    match t with
    | .text "int" => return sign ++ v
    | .text "unsigned int" => return sign ++ v ++ "u"
    | .text "long" => return sign ++ v ++ "l"
    | .text "unsigned long" => return sign ++ v ++ "ul"
    | .text "long long" => return sign ++ v ++ "ll"
    | .text "unsigned long long" => return sign ++ v ++ "ull"
    | .text "bool" => return if v == "0" && !negative then "false" else if v == "1" && !negative then "true" else "(bool)" ++ sign ++ v
    | _ => return "(" ++ (← write p t []) ++ ")" ++ sign ++ v
  | n => write p n []
end

/-- A compiler marks its copies of a function with words that start with a dot, and numbers behind them. -/
private partial def clones (cs : List Char) : String :=
  if cs.isEmpty then "" else
    let word := cs.tail.takeWhile (· != '.')
    let numbers := digits (cs.drop (word.length+1))
    let own := cs.take (1+word.length+numbers)
    s!" [clone {String.ofList own}]" ++ clones (cs.drop own.length)
where digits (cs : List Char) : Nat :=
  let ds := cs.tail.takeWhile Char.isDigit
  if cs.isEmpty || ds.isEmpty then 0 else 1+ds.length+digits (cs.drop (1+ds.length))

/-- The text for a name that is mangled. The caller has to refuse a name that this can't read, because GNU may be able to. -/
def demangle (s : String) : Except Failure String := do
  let cs := s.toList
  if !['_','Z'].isPrefixOf cs then throw .other
  let (n,r) ← (encoding true).run {rest := cs.drop 2}
  let base := ((write {} n []).run {}).1
  match r.rest with
  | [] => return base
  | '.'::_ => return base ++ clones r.rest
  | _ => throw .other

/-- What a linker compares with the patterns of `extern "C++"`: the C++ spelling, or the name itself if it isn't mangled. There is none for a name
that this can't read, and for those of Rust, which GNU spells by other rules. -/
def spelling (name : List Nat) : Option (List Nat) :=
  let s := String.ofList (name.map Char.ofNat)
  if s.startsWith "_Z" then
    if rust s then none else match demangle s with
      | .ok t => some (t.toUTF8.toList.map UInt8.toNat)
      | .error .raw => some name
      | .error _ => none
  else
    -- GNU looks behind a leading dot, too.
    let bare := (s.dropWhile fun c => c == '.' || c == '$').toString
    if ["_Z","_R","_GLOBAL_.","_GLOBAL__","_GLOBAL_$"].any (fun p => bare.startsWith p) then none else some name
where
  /-- The older names of Rust end in a hash. -/
  rust (s : String) : Bool := match (s.splitOn "17h").getLast? with
    | some t => s.startsWith "_ZN" && (s.splitOn "17h").length > 1 && (t.toList.take 17).length == 17 && (t.toList.take 16).all (fun c => c.isDigit || 'a' ≤ c && c ≤ 'f') &&
        t.toList[16]? == some 'E'
    | none => false

end CppDemangle
