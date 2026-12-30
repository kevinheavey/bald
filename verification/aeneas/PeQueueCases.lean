import PeExtractQueue

/-! Small queues for `lld-link`: what reading a file, reading a library, taking a member and the rounds over the fallbacks do to them. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueCases

instance : Foreign Unit := by constructor <;> first | exact Unit | exact fun _ => Unit
/-- No shortcut is taken, and nothing else runs. -/
instance : Calls Unit := by
  constructor <;> intros <;> first | (rename_i d q n; exact ok (false,d,id,q,n)) | exact fail .panic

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
      ⟨few [],few [],⟨[]⟩,false⟩).match with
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

def RoundFetching := round
def RoundAliased := round
def RoundOptional := round
def RoundPending := round

end PeQueueCases
