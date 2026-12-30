import PeExtractQueue

/-! Small queues for `lld-link`: what reading a file, reading a library, taking a member and the rounds over the fallbacks do to them. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueCases

instance : Foreign Unit := by constructor <;> first | exact Unit | exact fun _ => Unit
/-- There are two workers, the sets that are gone through are empty, and little else runs. -/
instance : Calls Unit := by
  constructor <;> first
    | exact ok 2#usize
    | (intro _ x; exact ok x)
    | (intro _ _; exact (ok () : Result Unit))
    | (intro _ rest; exact ok (none,rest))
    | (intro T made _; exact do let v ← made; ok (v,made))
    | (intros; exact fail .panic)

def few {α : Type} (l : List α) (small : l.length ≤ 9 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

/-- The names 0 to 7. Name 1 is asked for, name 2 has a definition, and library 0 offers names 3 and 4. -/
def start : Queue :=
  { tasks := []
    selection :=
      { state := ⟨few [0#u8,2#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8],few []⟩
        lazy := ⟨few [0x7fffffffffffffff#u64,0x7fffffffffffffff#u64,0x7fffffffffffffff#u64,30#u64,40#u64,0x7fffffffffffffff#u64,0x7fffffffffffffff#u64,
          0x7fffffffffffffff#u64],few []⟩
        read := ⟨[0#usize]⟩, pulled := ⟨[(0#usize,30#u64)]⟩, order := few [], fetching := few [], fetched := 0#usize, missed := few []
        by_command_line := few [], suspects := few [], optional := ⟨[]⟩, exports := few [], declared := few [], declares := ⟨[]⟩
        anti_dependencies := ⟨[]⟩, ec_functions := ⟨[]⟩ }
    single := 0#usize, patience := 64#usize }

def shown : Task → List Nat
  | .Library l => [l.val]
  | .Member (l,at_) id => [l.val,at_.val,id.val]
  | _ => []

/-- The queue, the bits of the names and the members taken. -/
def seen (q : Queue) : List (List Nat) × List Nat × List Nat :=
  (q.tasks.map shown,q.selection.state.bits.val.map (·.val),q.selection.order.val.map (·.2.val))

/-- A file that defines name 1, asks for names 2, 3 and 3 again, and asks for libraries 0 and 1 and bans library 2. -/
def file : bald_pe_extract_steps.Parsed :=
  { symbols := (⟨few [1#usize],few [2#usize,3#usize,3#usize],few [],⟨none⟩,false,false⟩ : bald_pe_extract_types.ArchiveSymbols)
    libraries := few [0#usize,1#usize], alternates := few [], anti_dependencies := few [], requests_unloaded := false, suppresses := few [2#usize] }

def read : Option (List (List Nat) × List Nat × List Nat) :=
  match (Queue.parse (σ := Unit) false start file none).match with
  | .ok (.Ok _,q) => some (seen q)
  | _ => none

def QueueDefined := read
def QueueSettled := read
def QueueLibrary := read

/-- The names of a library, by their places in its index: the second is the smaller one. -/
def spelled (_ : Unit) (at_ : Std.Usize × Std.Usize) : Result (Slice Std.U8) :=
  ok (if at_.2 = 0#usize then (Array.make 1#usize [98#u8]).to_slice else (Array.make 1#usize [97#u8]).to_slice)

def spelling : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (Slice Std.U8) :=
  ⟨⟨⟨spelled⟩,fun _ a => do let n ← spelled () a; ok (n,())⟩,spelled⟩

/-- A library that offers name 1, a name that has a definition, and name 5, which is asked for too. -/
def library : bald_pe_library_index.LibraryIndex :=
  { entries := few [(1#usize,(2#usize,60#u64)),(2#usize,(2#usize,70#u64)),(3#usize,(2#usize,80#u64)),(1#usize,(2#usize,90#u64)),(5#usize,(2#usize,50#u64))]
    positions := few [0#usize,0#usize,0#usize,0#usize,1#usize], pairs := few [] }

/-- The members to load, and who offers names 1, 2 and 3 in the end. -/
def offered : Option (List (List Nat) × List (Option (Nat × Nat))) :=
  let q := {start with selection := {start.selection with state := ⟨few [0#u8,2#u8,1#u8,0#u8,0#u8,2#u8,0#u8,0#u8],few []⟩}}
  match (Queue.read_library (σ := Unit) spelling q 2#usize library ()).match with
  | .ok q => some (q.tasks.map shown,[1#usize,2#usize,3#usize].map fun id =>
      match (bald_pe_extract_level.providers.Providers.provider q.selection.lazy id).match with
      | .ok (some m) => some (m.1.val,m.2.val)
      | _ => none)
  | _ => none

def QueueOffer := offered
def QueueOrder := offered

/-- Whether a member that was taken before is loaded, and one that was not, with the order after each. -/
def QueueAgain : List (Option (Bool × List Nat)) := [(0#usize,30#u64),(0#usize,40#u64)].map fun m =>
  match (Selection.begin_member start.selection m 3#usize ⟨[]⟩).match with
  | .ok (b,s) => some (b,s.order.val.map (·.2.val))
  | _ => none

/-- What the queue needs to run, where no member is loaded. -/
def drain : Drain Unit Unit Unit :=
  { par := .alone, load := (), lookups := ((),()), banned := ⟨[]⟩, late_exports := ⟨[]⟩
    inputs := ⟨few [],few [],few [],few [],(few [],few [],false)⟩, checkpoint := none, tried := false }

def loading : Load Unit Unit := ⟨⟨fun _ => fail .panic⟩,fun _ _ _ _ => fail .panic,fun _ _ _ => fail .panic⟩
/-- No library has an index. -/
def indexes : core.ops.function.Fn Unit Std.Usize (Option bald_pe_library_index.LibraryIndex) :=
  ⟨⟨⟨fun _ _ => ok none⟩,fun _ _ => ok (none,())⟩,fun _ _ => ok none⟩

/-- The order after a queue ran that has a member of a library which is loaded whole. -/
def QueueWhole : Option (List Nat) :=
  match (Drain.run (Clause0_Loaded := Unit) loading indexes spelling drain {start with tasks := [.Loaded (1#usize,20#u64) file]} none).match with
  | .ok (.Ok _,_,_,q) => some (q.selection.order.val.map (·.2.val))
  | _ => none

/-- A round over the fallbacks 1 to 2, 5 to 1 and 0 to 2, where a member is on its way for name 0, with the optional roots 3 and 6:
the queue, the names that took their fallbacks, and whether that found and left something. -/
def round : Option (List (List Nat) × List Nat × Bool × Bool) :=
  let spelling_ (b : Std.U8) : Slice Std.U8 := (Array.make 1#usize [b]).to_slice
  let q := {start with
    tasks := [.Member (0#usize,40#u64) 0#usize]
    selection := {start.selection with
      state := ⟨few [2#u8,2#u8,1#u8,0#u8,0#u8,2#u8,0#u8,0#u8],few []⟩
      declared := few [(spelling_ 97#u8,(1#usize,2#usize)),(spelling_ 98#u8,(5#usize,1#usize)),(spelling_ 99#u8,(0#usize,2#usize))] }}
  match (fallback_round (σ := Unit) q ⟨[]⟩ (true,(Array.make 2#usize [3#usize,6#usize]).to_slice)
      ⟨few [],few [],few [],false⟩).match with
  | .ok (.Ok r,q,aliased,_) => some (q.tasks.map shown,aliased.keys.map (·.val),r.discovered,r.pending)
  | _ => none

def RoundOrder := round

/-- The names that took their fallbacks after all rounds. Name 5 has to wait for its fallback 1, which gets one of its own later in the first round. -/
def RoundLast : Option (List Nat) :=
  let spelling_ (b : Std.U8) : Slice Std.U8 := (Array.make 1#usize [b]).to_slice
  let q := {start with
    selection := {start.selection with
      state := ⟨few [0#u8,2#u8,1#u8,0#u8,0#u8,2#u8,0#u8,0#u8],few []⟩
      declared := few [(spelling_ 98#u8,(1#usize,2#usize)),(spelling_ 97#u8,(5#usize,1#usize))] }}
  match (Drain.settle (Clause0_Loaded := Unit) loading indexes spelling drain q ⟨[]⟩ (true,(Array.make 0#usize []).to_slice) (0#usize,none)).match with
  | .ok (.Ok _,_,_,_,aliased) => some (aliased.keys.map (·.val))
  | _ => none

/-- The names that took their fallbacks because a chain leads to a name that is there: 1 over 5 to 2. Name 0 leads nowhere, 6 to itself,
and a library has 3. -/
def followed : Option (List Nat) :=
  let spelling_ (b : Std.U8) : Slice Std.U8 := (Array.make 1#usize [b]).to_slice
  let q := {start with
    selection := {start.selection with
      state := ⟨few [2#u8,2#u8,1#u8,2#u8,0#u8,0#u8,2#u8,0#u8],few []⟩
      declared := few [(spelling_ 97#u8,(1#usize,5#usize)),(spelling_ 98#u8,(5#usize,2#usize)),(spelling_ 99#u8,(6#usize,6#usize)),
        (spelling_ 100#u8,(0#usize,7#usize)),(spelling_ 101#u8,(3#usize,2#usize))] }}
  match (Drain.follow_chains (Clause0_Loaded := Unit) loading indexes spelling drain q ⟨[]⟩ (Array.make 0#usize []).to_slice).match with
  | .ok (.Ok _,_,_,_,aliased) => some (aliased.keys.map (·.val))
  | _ => none

def ChainNowhere := followed
def ChainThere := followed
def ChainCycle := followed
def ChainAll := followed
def ChainWaits := followed

/-- The libraries that count as read once the command line is queued. -/
def FillRead : Option (List Nat) :=
  match (fill start (few [.Library 2#usize]) (few [])).match with
  | .ok q => some (q.selection.read.keys.map (·.val))
  | _ => none

/-- Those read in the first stage, where library 2 is a default library. -/
def StageLibraries : Option (List Nat) :=
  match (Drain.first_stage (Clause0_Loaded := Unit) loading indexes spelling drain start (Array.make 1#usize [2#usize]).to_slice).match with
  | .ok (.Ok _,_,_,q) => some (q.selection.read.keys.map (·.val))
  | _ => none

/-- The bits of the names in the end, if name 7 is a late root. -/
def StageLate : Option (List Nat) :=
  match (Drain.later_rounds (Clause0_Loaded := Unit) loading indexes spelling drain start (Array.make 1#usize [7#usize]).to_slice
      (true,(Array.make 0#usize []).to_slice) none).match with
  | .ok (.Ok _,_,_,q) => some (q.selection.state.bits.val.map (·.val))
  | _ => none

/-! Many tasks together -/

/-- A file that asks for name 3, and for library 1. -/
def asks : bald_pe_extract_steps.Parsed :=
  { symbols := (⟨few [],few [3#usize],few [],⟨none⟩,false,false⟩ : bald_pe_extract_types.ArchiveSymbols)
    libraries := few [1#usize], alternates := few [], anti_dependencies := few [], requests_unloaded := false, suppresses := few [] }

/-- One that defines name 3. -/
def has : bald_pe_extract_steps.Parsed :=
  { symbols := (⟨few [3#usize],few [],few [],⟨none⟩,false,false⟩ : bald_pe_extract_types.ArchiveSymbols)
    libraries := few [], alternates := few [], anti_dependencies := few [], requests_unloaded := false, suppresses := few [] }

/-- The members that come next: one that was taken before, one twice, and another. -/
def next : List Task := [.Member (0#usize,30#u64) 3#usize,.Member (0#usize,40#u64) 4#usize,.Member (0#usize,40#u64) 5#usize,.Member (0#usize,50#u64) 6#usize,.Library 1#usize]

/-- The new ones, how many jobs those are, and the members that count as taken, before and after the last one is given back. -/
def group : Option (List Nat × Nat × List Nat × Nat × List Nat) :=
  let taken (s : std.collections.hash.set.HashSet (Std.Usize × Std.U64)) := s.keys.map (·.2.val)
  match (do
    let (a,s) ← Run.of next ⟨[(0#usize,30#u64)]⟩ ⟨[]⟩
    let (b,t) ← Run.cut a 1#usize s
    ok (a.members.val.map (fun m : (Std.Usize × Std.U64) × Std.Usize => m.1.2.val),a.tasks.val,taken s,b.tasks.val,taken t)).match with
  | .ok r => some r
  | _ => none

def ManyOnce := group
def ManyCut := group

def loads : Slice Loaded × Slice Loaded :=
  ((few [(⟨asks,none⟩ : Loaded),(⟨has,none⟩ : Loaded)]).deref,(few [(⟨has,none⟩ : Loaded),(⟨asks,none⟩ : Loaded)]).deref)

/-- The queue and the order after members 40 and 50 were loaded together, where the first asks for name 3 and a library and the second defines name 3. -/
def together : Option (List (List Nat) × List Nat) :=
  match (do
    let (a,_) ← Run.of next ⟨[(0#usize,30#u64)]⟩ ⟨[]⟩
    take_loaded {start with tasks := next} .alone a loads.1 ⟨[]⟩).match with
  | .ok q => some (q.tasks.map shown,q.selection.order.val.map (·.2.val))
  | _ => none

def ManyOrder := together
def ManyTasks := together
def ManyEnds := together
def LevelDefine : Option (List (List Nat) × List Nat) :=
  match (do
    let (a,_) ← Run.of next ⟨[(0#usize,30#u64)]⟩ ⟨[]⟩
    take_loaded {start with tasks := next} .alone a loads.2 ⟨[]⟩).match with
  | .ok q => some (q.tasks.map shown,q.selection.order.val.map (·.2.val))
  | _ => none

/-- Two libraries. The first has one entry. -/
def shelves : Slice (Std.Usize × bald_pe_library_index.LibraryIndex) :=
  let one : bald_pe_library_index.LibraryIndex := {entries := few [(6#usize,(1#usize,10#u64))], positions := few [], pairs := few []}
  let two : bald_pe_library_index.LibraryIndex := {entries := few [(7#usize,(2#usize,20#u64)),(5#usize,(2#usize,30#u64))], positions := few [], pairs := few []}
  alloc.vec.Vec.deref (.from [(1#usize,one),(2#usize,two)] (by scalar_tac))

/-- The places at which the two begin among all entries. -/
def ShelvesStarts : Option (List Nat) :=
  match (entries_of shelves).match with
  | .ok (_,starts,_) => some (starts.val.map (·.val))
  | _ => none

/-- The members that come into the queue if the first and the last entry are to be fetched. -/
def ShelvesPlaces : Option (List (List Nat)) :=
  match (queue_fetches spelling start shelves (few [0#usize,1#usize]).deref (few [(0#u32,6#usize),(2#u32,5#usize)]).deref ()).match with
  | .ok q => some (q.tasks.map shown)
  | _ => none

/-- The members of entries 0 to 2. -/
def entries : core.ops.function.Fn Unit Std.U32 (Std.Usize × Std.U64) :=
  let f := fun (_ : Unit) (e : Std.U32) => (ok (2#usize,if e = 0#u32 then 10#u64 else 20#u64) : Result (Std.Usize × Std.U64))
  ⟨⟨⟨f⟩,fun c e => do let m ← f c e; ok (m,c)⟩,f⟩

/-- Name 1 is asked for. -/
def wanted : core.ops.function.Fn Unit Std.Usize Bool :=
  let f := fun (_ : Unit) (id : Std.Usize) => (ok (decide (id = 1#usize)) : Result Bool)
  ⟨⟨⟨f⟩,fun c e => do let m ← f c e; ok (m,c)⟩,f⟩

/-- The words of names 0 to 2 where the first two get a member, and what is fetched. -/
def GiveWanted : Option (List Nat × List (Nat × Nat)) :=
  match (bald_pe_extract_level.providers.provide_part entries wanted (few [0x7fffffffffffffff#u64,0x7fffffffffffffff#u64,0x7fffffffffffffff#u64]).deref
      (few [0#u32,1#u32,4294967295#u32]).deref 0#usize () ()).match with
  | .ok (fetches,words) => some (words.val.map (·.val),fetches.val.map fun x => (x.1.val,x.2.val))
  | _ => none

/-- What is new of a file that defines names 0 and 1 and refers to 2 and 3, where it is the first to define name 1 and to refer to name 3. -/
def AheadFirst : Option (List Nat × List Nat) :=
  let none_ := 4294967295#u32
  match (bald_pe_extract_fresh.Fresh.of_object (⟨few [0#usize,1#usize],few [2#usize,3#usize],few [],⟨none⟩,false,false⟩ : bald_pe_extract_types.ArchiveSymbols)
      ((few [0#u32,2#u32,none_,none_]).deref,(few [none_,none_,0#u32,1#u32]).deref) (2#usize,1#usize)).match with
  | .ok f => some (f.defined.val.map (·.val),f.undefined.val.map (·.val))
  | _ => none

/-- The fallbacks to go through again after the second of three changed something. The first and the last have a name in common with it. -/
def QuietEarlier : Option (List Nat) :=
  let spelling_ : Slice Std.U8 := (Array.make 0#usize []).to_slice
  match (bald_pe_extract_fresh.rounds.before (few [(spelling_,(1#usize,2#usize)),(spelling_,(2#usize,3#usize)),(spelling_,(4#usize,3#usize))]).deref
      (few [(1#usize,0#usize),(2#usize,0#usize),(2#usize,1#usize),(3#usize,1#usize),(3#usize,2#usize),(4#usize,2#usize)]).deref (few [1#usize]).deref).match with
  | .ok w => some (List.map (fun x : Std.Usize => x.val) w)
  | _ => none

def RoundFetching := round
def RoundAliased := round
def RoundOptional := round
def RoundPending := round

end PeQueueCases
