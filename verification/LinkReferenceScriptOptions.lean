import LinkReferenceOptions

/-! Script operands at the command boundary, before opening any file.
The GNU driver passes each operand to apply_script immediately. The reference
records it in the input stream for Job.read. -/
namespace LinkReference.Command.ScriptOptions
open LinkObjects

def seen (s : State) (x : String) :=
  s.job.inputs.any (fun | .script p _ => p == x | _ => false)

private def record (s : State) (x : String) : ResultOf State := do
  if !s.groups.isEmpty then invalid "--script inside a group"
  if seen s x then invalid s!"script {x} is given twice"
  return s.link fun j => {j with inputs := j.inputs ++ [.script x s.flags]}

private theorem handler : valued "script" = some record := by rfl

def consume (s : State) (x : String) (tail : List String) : ResultOf State :=
  apply s "script" (record · x) >>= (parse · tail)

-- In each spelling proof reduce only the outer list match of parse. Its third
-- arm handles non-terminators. Generating the full recursive equation here
-- would expand every option arm before we can simplify the selected one.
private theorem shortOperand (s : State) (rest : List String) :
    parse s ("-T"::rest) = List.casesOn (motive := fun _ => ResultOf State) rest
      (invalid "missing argument to -T") (consume s) := by
  conv => lhs; delta parse; dsimp only [List.brecOn,List.brecOn.go,parse._f]
  rewrite [parse.match_7.eq_3]
  · simp only [show longName "-T" = none by decide +kernel,
      show ("-T".startsWith "-") = true by decide +kernel, show ("-T" == "-") = false by decide +kernel,
      show shortNullary.lookup "-T" = none by decide +kernel,
      show "-T".startsWith "-O" = false by decide +kernel,
      show ("-T".toList[1]?).bind (short.lookup ·) = some "script" by decide +kernel,
      handler,show ¬ "-T".length > 2 by decide]
    cases rest with
    | nil => rfl
    | cons => simp [consume]; delta parse; rfl
  · decide

theorem shortSeparate (s : State) (x : String) (tail : List String) :
    parse s ("-T"::x::tail) = consume s x tail :=
  shortOperand s (x::tail)

private theorem longOperand (s : State) (rest : List String) :
    parse s ("--script"::rest) = List.casesOn (motive := fun _ => ResultOf State) rest
      (invalid "missing argument to --script") (consume s) := by
  conv => lhs; delta parse; dsimp only [List.brecOn,List.brecOn.go,parse._f]
  rewrite [parse.match_7.eq_3]
  · simp only [show longName "--script" = some "script" by decide +kernel,
      show cut "script" = ("script",none) by decide +kernel,
      show ¬ "script".length < 2 by decide +kernel,handler,
      show optionalValue.contains "script" = false by decide +kernel]
    cases rest with
    | nil => rfl
    | cons => simp [consume]; delta parse; rfl
  · decide

theorem longSeparate (s : State) (x : String) (tail : List String) :
    parse s ("--script"::x::tail) = consume s x tail :=
  longOperand s (x::tail)

theorem longJoined (s : State) (x : String) (tail : List String) :
    parse s (("--script=" ++ x)::tail) = consume s x tail := by
  have name : longName ("--script=" ++ x) = some ("script=" ++ x) := by
    have a : ("--script=" ++ x).startsWith "--" = true := by
      simp [show "--script=".toList = ['-','-','s','c','r','i','p','t','='] from rfl,
        show "--".toList = ['-','-'] from rfl]
    rw [longName,ite_eq_left a]
    exact congrArg some (String.toList_inj.mp (by
      simp [show "--script=".toList = ['-','-','s','c','r','i','p','t','='] from rfl,
        show "script=".toList = ['s','c','r','i','p','t','='] from rfl]))
  have parts : cut ("script=" ++ x) = ("script",some x) := by
    unfold cut
    rw [String.toList_append,show "script=".toList = ['s','c','r','i','p','t','='] from rfl]
    change (String.ofList "script".toList,some (String.ofList x.toList)) = _
    simp
  conv => lhs; delta parse; dsimp only [List.brecOn,List.brecOn.go,parse._f]
  rewrite [parse.match_7.eq_3]
  · simp only [name,parts,show ¬ "script".length < 2 by decide +kernel,handler]
    simp [consume]
    delta parse
    rfl
  · intro e
    have := congrArg String.length e
    simp only [String.length_append,show "--script=".length = 9 from rfl,show "--".length = 2 from rfl] at this
    omega

/-- Exact long names such as -Ttext and GNU abbreviations take precedence. -/
theorem shortJoined (s : State) (x : String) (tail : List String) (nonempty : x ≠ "")
    (name : longName ("-T" ++ x) = none) (full : abbreviates ("-T" ++ x) = false) :
    parse s (("-T" ++ x)::tail) = consume s x tail := by
  have letters : "-T".toList = ['-','T'] := rfl
  have size : ("-T" ++ x).length > 2 := by
    have more : 0 < x.length := by simpa [Nat.pos_iff_ne_zero] using nonempty
    rw [String.length_append,show "-T".length = 2 from rfl]
    omega
  have absent : shortNullary.lookup ("-T" ++ x) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have keys : ∀ r ∈ shortNullary, r.1.length = 2 := by decide +kernel
    exact bne_iff_ne.mpr fun e => by rw [e,keys p hp] at size; omega
  have dash : ("-T" ++ x).startsWith "-" = true := by simp [letters,show "-".toList = ['-'] from rfl]
  have opt : ("-T" ++ x).startsWith "-O" = false := by simp [letters,show "-O".toList = ['-','O'] from rfl]
  have ne : "-T" ++ x ≠ "-" := by intro e; rw [e] at size; exact absurd size (by decide)
  have path : (("-T" ++ x).drop 2).toString = x := String.toList_inj.mp (by simp [letters])
  conv => lhs; delta parse; dsimp only [List.brecOn,List.brecOn.go,parse._f]
  rewrite [parse.match_7.eq_3]
  · simp only [name,dash,beq_eq_false_iff_ne.mpr ne,absent,opt,String.toList_append,letters,
      List.cons_append,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,
      show short.lookup 'T' = some "script" by decide +kernel,handler,size,full,path]
    simp [consume]
    delta parse
    rfl
  · intro e; rw [e] at size; exact absurd size (by decide)

theorem missing (s : State) :
    parse s ["-T"] = invalid "missing argument to -T" ∧
    parse s ["--script"] = invalid "missing argument to --script" :=
  ⟨shortOperand s [],longOperand s []⟩

/-- Calls at the GNU command boundary. A separate operand is consumed even
when it looks like an option. An equals sign in a short operand is literal. -/
inductive Request where
  | file (path : String)
  | script (path : String)

inductive Spells : List String → Request → Prop where
  | file {x} : x.startsWith "-" = false → Spells [x] (.file x)
  | short {x} : Spells ["-T",x] (.script x)
  | long {x} : Spells ["--script",x] (.script x)
  | equals {x} : Spells ["--script=" ++ x] (.script x)
  | attached {x} : x ≠ "" → longName ("-T" ++ x) = none → abbreviates ("-T" ++ x) = false →
      Spells ["-T" ++ x] (.script x)

def Request.item (flags : ScriptSource.Flags) : Request → ScriptSource.Item
  | .file x => .input (.file x flags)
  | .script x => .script x flags

def Request.names : Request → List String
  | .file _ => []
  | .script _ => ["--script"]

def append (s : State) (rs : List Request) : State :=
  s.link fun j => {j with inputs := j.inputs ++ rs.map (Request.item s.flags), given := j.given ++ rs.flatMap Request.names}

def fresh (s : State) : Request → Prop
  | .file _ => True
  | .script x => seen s x = false

private theorem single {ws : List String} {r : Request} (step : Spells ws r) (s : State)
    (outside : s.groups = []) (new : fresh s r) (tail : List String) :
    parse s (ws ++ tail) = parse (append s [r]) tail := by
  have script (x : String) (ok : seen s x = false) :
      consume s x tail = parse (append s [.script x]) tail := by
    unfold seen at ok
    simp [consume,apply,record,seen,State.link,outside,ok,append,Request.item,Request.names]
  cases step with
  | short => exact (shortSeparate s _ tail).trans (script _ new)
  | long => exact (longSeparate s _ tail).trans (script _ new)
  | equals => exact (longJoined s _ tail).trans (script _ new)
  | attached a b c => exact (shortJoined s _ tail a b c).trans (script _ new)
  | @file x first =>
    have two : x.startsWith "--" = false := by
      simp only [String.startsWith_string_eq_false_iff] at first ⊢
      exact fun h => first (.trans (by decide) h)
    have name : longName x = none := by simp [longName,two,first]
    rw [List.singleton_append]
    conv => lhs; delta parse; dsimp only [List.brecOn,List.brecOn.go,parse._f]
    rewrite [parse.match_7.eq_3]
    · simp [name,first,State.add,State.addInput,outside,append,Request.names,Request.item,State.link]
      delta parse
      rfl
    · rintro rfl; exact absurd first (by decide +kernel)

/-- Read a prefix in call order. Each script must be new when it is
encountered, including with respect to inputs already in the state. -/
inductive Trace : State → List String → List Request → Prop where
  | nil {s} : Trace s [] []
  | next {s ws r rest rs} : Spells ws r → fresh s r → Trace (append s [r]) rest rs →
      Trace s (ws ++ rest) (r::rs)

/-- No sorting or deduplication, and no change to any other state. Even
an error in the arbitrary remaining command is preserved. -/
theorem ordered {s : State} {ws rs} (trace : Trace s ws rs) (outside : s.groups = []) (tail : List String) :
    parse s (ws ++ tail) = parse (append s rs) tail := by
  induction trace with
  | nil => simp [append,State.link]
  | @next s part r rest rs step new _ ih =>
    rw [List.append_assoc,single step s outside new,ih outside]
    simp [append,State.link,List.append_assoc]

theorem duplicate (s : State) (x : String) (tail : List String) (outside : s.groups = []) :
    parse s ("-T"::x::("--script=" ++ x)::tail) = invalid s!"script {x} is given twice" := by
  rw [shortSeparate]
  by_cases prior : seen s x = true
  · unfold seen at prior
    simp [consume,apply,record,seen,State.link,outside,prior]
    rfl
  have no : seen s x = false := by simpa using prior
  rw [← shortSeparate]
  refine (single (Spells.short (x := x)) s outside no (("--script=" ++ x)::tail)).trans ?_
  rw [longJoined]
  simp [consume,apply,record,seen,State.link,outside,append,Request.item,List.any_append]
  rfl

/-- Operand consumption in bald-args-parse-c/src/joined.rs, restricted
to the immediate script arms after address options and GNU spelling
resolution. A missing next word fails. File IO is outside this model. -/
def takeOne : List String → Option (Request × List String)
  | [] => none
  | w::ws =>
    if !w.startsWith "-" then some (.file w,ws)
    else match w.toList with
      | ['-','T'] | ['-','-','s','c','r','i','p','t'] =>
        match ws with
        | [] => none
        | x::tail => some (.script x,tail)
      | '-'::'T'::x | '-'::'-'::'s'::'c'::'r'::'i'::'p'::'t'::'='::x => some (.script (String.ofList x),ws)
      | _ => none

theorem taken {ws r} (h : Spells ws r) (tail : List String) :
    takeOne (ws ++ tail) = some (r,tail) := by
  cases h with
  | file first => simp [takeOne,first]
  | short =>
    simp only [List.cons_append,List.nil_append,takeOne,show "-T".startsWith "-" = true by decide +kernel]
    rfl
  | long =>
    simp only [List.cons_append,List.nil_append,takeOne,show "--script".startsWith "-" = true by decide +kernel]
    rfl
  | @equals x =>
    have front : ("--script=" ++ x).startsWith "-" = true := by
      simp [show "--script=".toList = ['-','-','s','c','r','i','p','t','='] from rfl,show "-".toList = ['-'] from rfl]
    simp [takeOne,front,show "--script=".toList = ['-','-','s','c','r','i','p','t','='] from rfl]
  | @attached x nonempty _ _ =>
    have front : ("-T" ++ x).startsWith "-" = true := by
      simp [show "-T".toList = ['-','T'] from rfl,show "-".toList = ['-'] from rfl]
    have path : x.toList ≠ [] := by simpa using nonempty
    simp only [List.singleton_append,takeOne,front,String.toList_append,show "-T".toList = ['-','T'] from rfl]
    cases e : x.toList with
    | nil => contradiction
    | cons c cs => simp [← e]

def takeMany : Nat → List String → Option (List Request × List String)
  | 0, ws => some ([],ws)
  | n+1, ws => do
    let (r,rest) ← takeOne ws
    let (rs,tail) ← takeMany n rest
    return (r::rs,tail)

/-- Both readers consume exactly the prefix, with identical script
operands and file positions. No success of either parser is assumed. -/
theorem correspondence {s : State} {ws rs} (trace : Trace s ws rs) (outside : s.groups = []) (tail : List String) :
    takeMany rs.length (ws ++ tail) = some (rs,tail) ∧
    parse s (ws ++ tail) = parse (append s rs) tail := by
  refine ⟨?_,ordered trace outside tail⟩
  clear outside
  induction trace with
  | nil => rfl
  | next step _ _ ih =>
    rw [List.length_cons,takeMany,List.append_assoc,taken step]
    simp [ih]

theorem noOperand : takeOne ["-T"] = none ∧ takeOne ["--script"] = none := by
  constructor
  · simp only [takeOne,show "-T".startsWith "-" = true by decide +kernel]
    rfl
  · simp only [takeOne,show "--script".startsWith "-" = true by decide +kernel]
    rfl

#print axioms noOperand
#print axioms missing
#print axioms duplicate
#print axioms correspondence
end LinkReference.Command.ScriptOptions
