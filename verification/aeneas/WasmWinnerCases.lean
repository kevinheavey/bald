import WasmArchiveRounds

/-! Small files on which each fault shows: two definitions of one name, and COMDAT groups. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution
namespace WasmWinnerCases

instance : Foreign Unit := ⟨Unit,Unit,fun _ => Unit,fun _ _ _ => Unit,Unit,Unit,Unit,Unit⟩

/-- The table has the second definition, no name is from bitcode, no other object has a COMDAT group, and all names have one hash. -/
instance : Calls Unit where
  function0 _ _ h := ok h
  function1 _ _ h := ok h
  function2 _ _ h := ok h
  function3 _ _ _ _ h := ok h
  function4 _ _ _ h := ok h
  function5 _ _ _ := fail .panic
  function6 _ f := ok (.Ok (),f)
  function7 _ _ h := ok h
  function8 := ok ()
  function9 _ _ _ := ok ()
  function10 _ s _ := ok (.Ok (),s)
  function11 s _ := ok (.Ok true,s)
  function12 _ _ := ok none
  function13 _ := ok 7#u64
  function14 w _ := ok w
  function15 stubs w _ := ok (stubs,w)
  function16 d z r := match d with
    | .Serial ((_,old)::_) => ok (some old,fun new => .Serial [(z,new.getD old)])
    | _ => ok (none,fun _ => .Serial [(z,r)])
  function17 _ _ := ok (some (1#usize,0#usize))
  function18 _ z r := ok (none,.Serial [(z,r)])
  function19 _ := ok []
  function20 _ _ _ _ _ _ := ok (true,())
  function21 _ _ _ _ _ _ _ _ := ok false
  function22 _ _ _ _ := ok true
  function23 := ok ()
  function24 _ _ _ _ _ _ _ _ := ok false
  function25 _ := ok ()
  function26 _ _ _ _ _ _ _ _ := ok (false,())
  function27 n _ ids := ok (n,ids)

def vec {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α := .from l h
def slice {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : Slice α := .from l h

def symbol (flags : Std.U32) : bald_wasm_object.object.Symbol where
  kind := 1#u8
  flags := flags
  index := 0#u32
  offset := 0#u64
  size := 0#u64
  alignment := 0#u32
  «name» := toStr "a"

/-- An object with one symbol for data. -/
def object (flags : Std.U32) : bald_wasm_object.object.Object where
  file := slice []
  lazy := false
  shared_weak := vec []
  suspensions := vec []
  import_constraints := vec []
  lazy_offers := vec []
  weak_offers := vec []
  redirected_imports := vec []
  relocations := .Compact (vec [])
  direct_calls := ()
  initializer_symbols := ()
  «name» := ""
  origins := []
  memory64 := false
  type_info := ()
  imports := vec []
  globals := vec []
  tables := vec []
  table_types := vec []
  defined_globals := vec []
  global_types := vec []
  global_refs := vec []
  tag_imports := vec []
  tags := vec []
  discarded_tags := vec []
  functions := vec []
  code := vec []
  code_ref_funcs := false
  custom_type_relocs := false
  data := vec []
  data_passive := vec []
  runtime_data_segments := vec []
  code_data_refs := vec []
  elements := vec []
  runtime_element_segments := false
  code_element_refs := vec []
  data_names := vec []
  data_strings := vec []
  symbols := vec [symbol flags]
  symbol_ranks := vec []
  symbol_end_rank := none
  constructors := vec []
  comdats := vec []
  rejected_comdats := ()
  features := vec []
  exports := vec []
  export_names := ()
  custom := vec []
  producers := vec []
  debug_names := ()

def rules : winner.Rules := ⟨false,(),slice []⟩

def result {α : Type _} {β : Type} (m : Result α) (f : α → β) : Option β :=
  match m.match with
  | .ok x => some (f x)
  | _ => none

/-- Which file keeps the name, if that is clear. -/
def fight (flags : Std.U32) : Option (Option Nat) :=
  result (winner.ordinary_winner (slice [object flags,object flags]) rules (0#usize,0#usize) (1#usize,0#usize)) fun r => r.map (·.1.val)

/-- Of two weak definitions, the first stays. -/
def WinnerFirst := fight 1#u32
/-- Two strong ones are for the diagnostics. -/
def WinnerStrong := fight 0#u32

/-- A definition that no COMDAT group takes away gets into the table. -/
def WinnerGone : Option Nat :=
  result (winner.record_definition (vec []) 0#usize (slice [object 1#u32]) rules (0#usize,0#usize)) (·.2.val.length)

/-- Whether the definition in the first file takes its name from the second. -/
def kept (flags : Std.U32) : Option Bool :=
  result (winner.keep_first_definitions (slice [object flags,object 1#u32]) rules (.Serial []) (slice [(0#usize,0#usize)])) fun
    | .Serial l => !l.isEmpty
    | _ => false

/-- An equally strong one does. -/
def WinnerKept := kept 1#u32
/-- One that counts does. -/
def WinnerDropped := kept 0#u32

/-- Which file has the name when the table is made from two files. -/
def chosen (flags : Std.U32) (active : List Bool) (h : active.length ≤ Usize.max := by scalar_tac) : Option (List Nat) :=
  result (winner.ordinary_definitions (slice [object flags,object 0#u32]) (slice active h) rules (.Serial [])) fun
    | (_,.Serial l) => l.map (·.2.1.val)
    | _ => []

/-- A local symbol defines no name for other files. -/
def DefinesLocal := chosen 2#u32 [true,false]
/-- The second file has the stronger definition. -/
def DefinesPlace := chosen 1#u32 [true,true]
/-- The first file is not in the link. -/
def DefinesActive := chosen 1#u32 [false,false]

def chunk (discarded : Bool) : bald_wasm_object.object.Chunk where
  bytes := slice []
  start := 0#u32
  alignment_and_flags := 0#u8
  retain := false
  relocs := ⟨0#usize,0#usize⟩
  grouped := false
  discarded := discarded
  tls := false

/-- An object with two functions and a tag. The first function and the tag are in a COMDAT group that nobody has yet. -/
def grouped (discarded : Bool) : bald_wasm_object.object.Object :=
  {object 0#u32 with
    code := vec [chunk discarded,chunk discarded], discarded_tags := vec [discarded]
    comdats := vec [⟨toStr "g",vec [(.Function,0#u32),(.Tag,0#u32)],discarded⟩]}

/-- What the object has lost: its two functions and the tag. -/
def lost (discarded active : Bool) : Option (List Bool) :=
  result (comdat.select_comdats (slice [grouped discarded]) (slice [active]) ()) fun r =>
    r.1.val.flatMap fun o => o.code.val.map (·.discarded) ++ o.discarded_tags.val

/-- Which functions of the object are marked as members of a group. -/
def GroupsMember : Option (List Bool) :=
  result (comdat.select_comdats (slice [grouped false]) (slice [true]) ()) fun r => r.1.val.flatMap fun o => o.code.val.map (·.grouped)
def GroupsKept := lost false true
def GroupsTag := lost false true
def GroupsRefused := lost false true
def GroupsTaken := lost false true
/-- What an earlier selection said is forgotten. -/
def GroupsReset := lost true true
/-- Objects that aren't in the link stay as they are. -/
def GroupsActive := lost true false
/-- The object lost its group before, and now it is first. -/
def GroupsAgain : Option (List Bool) :=
  result (comdat.reselect_comdats (slice [grouped true]) (slice [true]) (slice [0#usize]) ()) fun r =>
    r.2.1.val.flatMap fun o => o.code.val.map (·.discarded) ++ o.discarded_tags.val

/-- A symbol of the group: the first function, or the tag. -/
def member (kind : Std.U8) : Option Bool :=
  result (bald_wasm_object.object.Object.discarded (grouped true) {symbol 0#u32 with kind}) id
def DiscardedChunk := member 0#u8
/-- Nobody has marked it as a member yet. -/
def GroupedChunk : Option Bool := result (bald_wasm_object.object.Object.grouped (grouped true) {symbol 0#u32 with kind := 0#u8}) id
def DiscardedTag := member 4#u8

/-- The definitions hold a name for another object, but the symbol is local. -/
def ResolveLocal : Option (Nat × Nat) :=
  result (link.resolve (slice [{object 2#u32 with symbols := vec [symbol 2#u32,symbol 2#u32]}]) (.Serial []) (0#usize,1#usize)) fun r => (r.1.val,r.2.val)

/-! Putting objects in another order. -/

def order : Slice Std.Usize := slice [2#usize,0#usize,1#usize]

/-- The first gets the last one's place. -/
def ReorderCycle : Option (List Nat) :=
  result (reorder.permute (slice [10#usize,20#usize,30#usize]) (slice [1#usize,2#usize,3#usize]) order) fun r => r.1.val.map (·.val)
def ReorderPlace : Option (List Nat) := result (reorder.positions order) fun v => v.val.map (·.val)

/-- The second object belongs to a member that wasm-ld doesn't extract. -/
def Activate : Option (List Bool) := result (reorder.activate (slice [true,true]) (slice [none,some 1#usize]) (slice [1#usize])) (·.val)

/-- The first member gets the object behind the only one of the command. -/
def AdmitPlace : Option (List (Option Nat)) :=
  result (reorder.admit (vec [10#usize],vec [true],slice [none,none]) 0#usize 20#usize) fun r => r.2.2.val.map (·.map (·.val))

/-- A symbol with the first name. -/
def global (index : Std.U32) (definition : Bool) : bald_wasm_load_symbols.Symbol := ⟨0#u32,index,definition,false,false⟩

/-- Two files define the name, and the second has it. They change places. -/
def ReorderMoves : Option (List Nat) :=
  result (reorder.replay_definitions (vec [some (toStr "a",(1#usize,0#usize))]) (slice [1#usize,0#usize]) false
    ⟨vec [global 0#u32 true,global 0#u32 true],vec [(0#u32,1#u32),(1#u32,2#u32)]⟩ (slice []) (slice []) rules)
    fun r => r.2.val.filterMap fun e => e.map (·.2.1.val)

/-- A file in the link defines the name. -/
def ReorderAgain : Option Nat :=
  result (reorder.replay_definitions (vec []) (slice [0#usize]) true ⟨vec [global 0#u32 true],vec [(0#u32,1#u32)]⟩ (slice [object 1#u32]) (slice [true]) rules)
    (·.2.val.length)

/-- The file refers to the name before it defines it. -/
def firsts : Option (List Nat) :=
  result (reorder.first_definitions ⟨vec [global 5#u32 false,global 7#u32 true],vec [(0#u32,2#u32)]⟩ (slice [(0#usize,0#usize)])) fun v => v.val.map (·.2.val)
def FirstsScan := firsts
def FirstsRepeat := firsts

/-- All names get the number 0. -/
def numbers : rows.Numbers Unit Unit Unit := ⟨fun _ _ _ => ok (.Ok 0#usize,()),fun _ _ _ _ _ => ok (.Ok 0#usize,())⟩
def recorded (symbols : List bald_wasm_object.object.Symbol) (h : symbols.length ≤ Usize.max := by scalar_tac) : Option (List bald_wasm_load_symbols.Symbol) :=
  result (rows.record numbers () ⟨vec [],vec []⟩ (slice [{object 0#u32 with symbols := vec symbols h}]) 0#usize ()) (·.2.2.symbols.val)

/-- Only the first symbol is global. -/
def RowsLocal : Option (List Nat) := (recorded [symbol 0#u32,symbol 2#u32]).map fun l => l.map (·.index.val)
/-- A reference is no definition. -/
def RowsUndefined : Option (List (Nat × Bool)) := (recorded [symbol 16#u32]).map fun l => l.map fun r => (r.index.val,r.definition)

/-! Numbers of names. -/

def noNames : bald_wasm_names.names.Names := ⟨.Single [],.new _⟩

def named (y z : Str) : Option (List Nat) :=
  result (do
    let (i,n) ← bald_wasm_names.names.Names.intern_input noNames y
    let (j,_) ← bald_wasm_names.names.Names.intern_input n z
    ok [i.val,j.val]) id

def NamesTwice := named (toStr "a") (toStr "a")
def NamesNumber := named (toStr "a") (toStr "b")

/-- An archive member that defines one name. -/
def offers (z : Str) : bald_wasm_archive.archive.Lazy := ⟨toStr "m",slice [],.Native (vec [z])⟩

/-- Two members have one name each. -/
def OffersLength : Option (List Nat) :=
  result (bald_wasm_archive_rounds.offers.number_all noNames (slice [offers (toStr "a"),offers (toStr "b")]) (.new _)) fun r => r.1.val.map (·.val)

/-- Three members have two names each. -/
def OffersCut : Option (List (List Nat)) :=
  result (bald_wasm_archive_rounds.offers.rows (slice [1#usize,2#usize,3#usize,4#usize,5#usize,6#usize]) (slice [2#usize,2#usize,2#usize])) fun r =>
    r.val.map fun s => s.val.map (·.val)

/-- The numbers that are recorded for two symbols, "a" and "b". -/
def met (flags : Std.U32) (provided : Option (Slice Std.Usize)) : Option (List Nat) :=
  let o := {object flags with symbols := vec [symbol flags,{symbol flags with «name» := toStr "b"}]}
  result (meet.record ⟨vec [],vec []⟩ ⟨slice [o],0#usize,[],false,0#usize,0#usize,(),slice [],provided,rules⟩
    ⟨noNames,(),(),⟨(),(),0#usize,.new _,.new _,0#usize,false⟩,none,⟨.new _,false,(),.new _,false,false,false⟩,0#usize⟩) fun r => r.2.2.symbols.val.map (·.id.val)

/-- They refer to the names. -/
def MeetName := met 16#u32 none
/-- They define them, and the file's archive member has numbers for them. -/
def MeetOffered := met 0#u32 (some (slice [5#usize,6#usize]))

/-- Which symbols the table of definitions has afterwards. The names have the numbers 5 and 6. -/
def entered : Option (List Nat) :=
  let o := {object 0#u32 with symbols := vec [symbol 0#u32,{symbol 0#u32 with «name» := toStr "b"}]}
  (result (meet.record ⟨vec [],vec []⟩ ⟨slice [o],0#usize,[],false,0#usize,0#usize,(),slice [],some (slice [5#usize,6#usize]),rules⟩
    ⟨noNames,(),(),⟨(),(),0#usize,.new _,.new _,0#usize,false⟩,some (vec []),⟨.new _,false,(),.new _,false,false,false⟩,0#usize⟩) fun r => r.2.1.slots.map fun t => t.val.filterMap fun e => e.map (·.2.2.val)).join
def MeetEntered := entered
def MeetKept := entered

/-! The rounds of archive resolution. -/

/-- These steps load the first archive member and then nothing. Its name has the number 7. -/
def steps : Steps Nat Unit Unit where
  reject n os _ := ok (n,os)
  direct n _ := ok (.Ok none,n)
  context _ := ok ⟨false,0#usize,0#usize,(),slice [],slice [slice [7#usize]],true,rules⟩
  choose n k h := ok (.Ok (if n = 0 then some 0#usize else none),n+1,k,h)
  load n _ _ _ k := ok (.Ok (some (object 0#u32)),n,k)
  widen n _ _ k := ok (false,n,k)
  generate n st := ok (.Ok .Nothing,n,st)
  order n _ := ok (.Ok (some ()),n)
  finish n st _ := ok (.Ok (),n,st)

def begin_ (objects : List bald_wasm_object.object.Object) (h : objects.length ≤ Usize.max := by scalar_tac) : Result state.State :=
  state.State.new (vec objects h) 1#usize ⟨noNames,(),(),⟨(),(),0#usize,.new _,.new _,0#usize,false⟩,none,⟨.new _,false,(),.new _,false,false,false⟩,0#usize⟩ []

/-- All steps after some objects of the command, or none that loads a member. -/
def played (start : Nat) (objects : List bald_wasm_object.object.Object) (h : objects.length ≤ Usize.max := by scalar_tac) : Option state.State :=
  result (do let st ← begin_ objects h; rounds steps start st) (·.2.2)

def function : bald_wasm_object.object.Object := {grouped false with symbols := vec [{symbol 0#u32 with kind := 0#u8}]}

/-- The first function of the object is in a group. -/
def StepsSelect : Option (List Bool) := (played 1 [function]).map fun st => st.objects.val.flatMap fun o => o.code.val.map (·.grouped)
/-- The object of the command gets a number for its name, and the member's object has one. -/
def StepsOffered : Option (List Nat) := (played 0 [object 0#u32]).map fun st => st.symbols.symbols.val.map (·.id.val)
/-- Two objects have a name each. -/
def StepsRecord : Option Nat := (played 1 [object 0#u32,object 0#u32]).map fun st => st.symbols.symbols.val.length
/-- The object of the first member is the second one. -/
def StepsLast : Option (Nat × Nat) := result (do let st ← begin_ [object 0#u32]; state.State.load st 0#usize (object 0#u32)) fun st => (st.last.1.val,st.last.2.val)
/-- No object is recorded yet. -/
def StepsNew : Option Nat := result (begin_ [object 0#u32]) (·.processed.val)

/-! Arranging the objects. -/

def ArrangeSorted : Option Bool := result (arrange.sorted (slice [0#usize,1#usize])) id

/-- Two objects change places. Both define the name weakly, and the first has it. -/
def moved (twice : Bool) : Option (List Nat) :=
  (result (do
    let st ← begin_ [object 1#u32,object 1#u32]
    let table := some (vec [some (toStr "a",(0#usize,0#usize))])
    arrange.arrange {st with
      symbols := ⟨vec [global 0#u32 true,global 0#u32 true],vec [(0#u32,1#u32),(1#u32,2#u32)]⟩
      known := {st.known with slots := table, learned := {st.known.learned with duplicate_definitions := twice}}}
      ⟨slice [0#usize,1#usize],slice [1#usize,0#usize],slice []⟩ rules)
    fun r => r.2.known.slots.map fun t => t.val.filterMap fun e => e.map (·.2.1.val)).join
/-- Its definition goes with it. -/
def ArrangeMoves := moved false
/-- If the name was defined twice, the object that comes first now gets it. -/
def ArrangeAgain := moved true

/-- The first two objects change places. wasm-ld met the definition in the second one first. -/
def FollowNoted : Option (List Nat) :=
  result (do
    let st ← begin_ [object 1#u32,object 1#u32]
    let none_ : bald_wasm_symbol_ranks.Insertion := ⟨vec [],vec [],vec [],vec [],vec [],none⟩
    arrange.follow {st with symbols := ⟨vec [global 0#u32 true,global 0#u32 true],vec [(0#u32,1#u32),(1#u32,2#u32)]⟩}
      ⟨slice [0#usize,1#usize],slice [1#usize,0#usize],slice []⟩ (slice [(0#usize,1#usize)]) (slice [none_,none_]) rules)
    fun r => r.1.1.val.map (·.1.val)

/-- The order gives the object's symbols a rank, which is not in another field of it. -/
def ArrangeInsert : Option (List Nat) :=
  result (arrange.insert (slice [object 0#u32]) (slice [0#usize]) (slice [⟨vec [],vec [],vec [],vec [],vec [5#usize],none⟩]))
    fun r => r.1.val.flatMap fun o => o.redirected_imports.val.map (·.val)

end WasmWinnerCases
