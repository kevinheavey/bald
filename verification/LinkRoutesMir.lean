import LinkRoutes

/-!
What Bald's ELF driver calls in a fresh link: the words of each of its
functions, as `aeneas/control/DriverPaths` reads them from the compiled code.
-/

namespace LinkRoutes

/-- When the driver marks live sections. -/
inductive Marking where
  /-- Without collection. -/
  | off
  /-- Once every name is bound. -/
  | after
  /-- While it binds them. -/
  | early
  deriving DecidableEq, Repr

/-- What the driver has already prepared for a round of layout. -/
inductive Ready where
  | nothing | classes | sections
  deriving DecidableEq, Repr

/-- The functions of the driver, in the order in which a link reaches them.
Some have a version for each route, since they test again what an earlier
function has decided. -/
inductive Fn where
  | link | linkInner | runFull | scopeFull | full | fullExpanded | twoStage | expand | twoStageExpanded
  | expanded | expandedRun | expandedScope | prepare | raw | loaded | population | select | selectBeside
  | finish (m : Marking) (r : Ready)
  | comdat | beside (m : Marking) | globals | edges (m : Marking)
  | run (m : Marking) (r : Ready)
  | resolve (m : Marking) | classify (r : Ready) | bind | bindBeside | drain
  | layout (r : Ready) | headed (r : Ready) | compute (r : Ready) | farRound
  | once (r : Ready) | settleTypes (r : Ready) | planned (r : Ready) | rounds (r : Ready) | settle | settleRound | relayout
  /-- For `-z pack-relative-relocs`: the part of a round before addresses, the rest of it, and what `settle` gets in place of `relayout`. -/
  | opening (r : Ready) | closing | repacked
  | round (r : Ready) | prepareBase (r : Ready) | binning (r : Ready) | references | placing | scanning
  | assign
  | write | writeWide | replan | retaining
  /-- The flag says that the driver hashes the file while it writes it. The headers then come first. -/
  | writeFile (h : Bool) | scoped (h : Bool) | threads (h : Bool) | image (h : Bool)
  | sectionsBeside | edits | sections | contentSerial | contentShared | contentSide | bothSerial | bothShared
  | dynamicSerial | dynamicShared | dynamicSide | unwindSerial | unwindShared | unwindSide | tables
  deriving DecidableEq, Repr

/-! ## Words -/
section Table
open LinkSchedule
abbrev Step := LinkSchedule.Event Call Fn
abbrev Path := LinkSchedule.Word Call Fn

def did (c : Call) : Step := .call c (some true)

/-- One thing that a function does next: how it can fail, how it succeeds,
and whether something that belongs to no stage can fail after it. -/
structure Move where
  bad : List Step
  good : Step
  loose : Bool := false

def can (c : Call) : Move := ⟨[.call c (some false)],did c,false⟩
/-- A call that cannot fail. -/
def will (c : Call) : Move := ⟨[],did c,false⟩
def enter (f : Fn) : Move := ⟨[.enter f (some false)],.enter f (some true),false⟩
/-- Both run at the same time. The function looks at the first result first. -/
def both (f g : Fn) : Move := ⟨[.fork f (some false) g none,.fork f (some true) g (some false)],.fork f (some true) g (some true),false⟩
/-- The second one cannot fail, and nobody asks. -/
def beside (f g : Fn) : Move := ⟨[.fork f (some false) g (some true)],.fork f (some true) g (some true),false⟩
def rounds (f : Fn) : Move := ⟨[],.loop f (some true),false⟩
def Move.then_ (m : Move) : Move := { m with loose := true }

/-- The words that begin with these steps and do the moves in turn. Each error ends the function. -/
def chain (before : List Step) : List Move → List Path
  | [] => [⟨before,true⟩]
  | m :: ms => m.bad.map (fun e => ⟨before ++ [e],false⟩) ++ (if m.loose then [⟨before ++ [m.good,.foreign],false⟩] else []) ++
      chain (before ++ [m.good]) ms

/-- Something else can fail before the first move. -/
def after_ (ps : List Path) : List Path := ⟨[.foreign],false⟩ :: ps

/-- A function that returns the results of all its calls side by side. -/
def pairs (f g : Fn) : List Path := [true,false].flatMap fun a => [true,false].map fun b => ⟨[.fork f (some a) g (some b)],a && b⟩

def markings (m : Marking) : Bool := m != .off

def table : Fn → List Path
  | .link => chain [] [enter .linkInner]
  | .linkInner => after_ (chain [] [enter .runFull] ++ chain [] [enter .scopeFull] ++ chain [] [enter .twoStage])
  | .runFull => chain [] [enter .full]
  | .scopeFull => chain [] [enter .runFull]
  | .full => after_ (chain [] [(can .openInputs).then_,enter .fullExpanded])
  | .fullExpanded | .twoStageExpanded => chain [] [enter .expanded]
  | .twoStage => after_ (chain [] [(enter .expand).then_,enter .twoStageExpanded])
  | .expand => chain [] [can .openInputs]
  | .expanded => ⟨[.enter .expandedScope none,.foreign],false⟩ :: (chain [] [enter .expandedRun] ++ chain [] [enter .expandedScope])
  | .expandedScope => chain [] [enter .expandedRun]
  | .expandedRun => [Marking.off,.after,.early].flatMap fun m => [Ready.nothing,.classes,.sections].flatMap fun r =>
      chain [] [enter .prepare,enter (.finish m r)]
  | .prepare => after_ (chain [] [(enter .raw).then_] ++ chain [] [(enter .loaded).then_])
  | .raw | .loaded => chain [] [enter .population]
  | .population => chain [] [(enter .select).then_,(can .parse).then_] ++ chain [] [(enter .selectBeside).then_,(can .parse).then_]
  | .select => chain [] [can .select]
  | .selectBeside => chain [] [enter .select]
  | .finish m r => after_ ([Fn.write,.writeWide].flatMap fun w =>
      chain [] [(both .comdat (.beside m)).then_,(enter (.run m r)).then_,(enter (.layout r)).then_,(enter w).then_])
  | .comdat => chain [] [can .comdat]
  | .beside m => pairs .globals (.edges m)
  | .globals => chain [] [can .globals]
  | .edges m => if markings m then after_ (chain [] [can .edges]) else chain [] []
  | .run m r =>
    let marks := match m with
      | .off => [(enter .bind).then_,(will .keepAll).then_]
      | .after => [(enter .bind).then_,(can .collect).then_]
      | .early => [(can .finishMarks).then_]
    let first := both (.resolve m) (.classify r)
    chain [] ([if m == .early then first.then_ else first] ++ marks ++ [(can .undefined).then_])
  | .resolve m =>
    let early := chain [did .winners,did .markEarly] [beside .bindBeside .drain]
    match m with
    | .off => chain [did .winners] []
    | .after => chain [did .winners] [] ++ early.filter (!·.ok)
    | .early => early
  | .classify r => (chain [] [(can .classify).then_,can .binEarly]).filter (fun w => !w.ok || r == .sections) ++
      (if r == .sections then [] else chain [did .classify] [])
  | .bind => after_ (chain [] [(can .bind).then_])
  | .bindBeside => chain [] [enter .bind]
  | .drain => chain [] [will .drain]
  | .layout r => chain [] [enter (.headed r)]
  | .headed r => chain [] [enter (.compute r)]
  | .compute r => chain [] [enter (.once r),(rounds .farRound).then_,will .settled] ++
      (chain [.enter (.once r) (some true),.loop .farRound (some true),did .again] [enter (.once .nothing)]).filter (!·.ok)
  | .farRound => chain [did .again,.enter (.once .nothing) (some true)] []
  | .once r => chain [] [enter (.settleTypes r)]
  | .settleTypes r => after_ (chain [] [enter (.planned r)])
  | .planned r => chain [] [enter (.rounds r)]
  | .rounds r => chain [] [enter (.round r),enter .settle] ++ chain [] [enter (.opening r),enter .closing,enter .settle] ++
      -- The planner finds the size of `.relr.dyn` that a first round would lead to. The second round then has the same parts, apart from this size.
      chain [] ([enter (.opening r),can .assign] ++ [Call.again,.bin,.references,.scan,.place,.shape,.frames].map will ++ [enter .closing,enter .settle])
  | .opening r => chain [] [enter (.prepareBase r),can .frames]
  | .closing => chain [] [enter .assign]
  | .settle => after_ (chain [] [(rounds .settleRound).then_] ++
      (chain [.loop .settleRound (some true),did .again] [(enter .relayout).then_]).filter (!·.ok))
  | .settleRound => chain [did .again,.enter .relayout (some true)] []
  | .relayout | .repacked => chain [] [enter (.round .nothing)]
  | .round r => chain [] [enter (.prepareBase r),can .frames,enter .assign] ++
      chain [did .bin,did .references,did .scan,did .place,did .shape] [can .frames,enter .assign]
  | .prepareBase r => after_ (chain [] [(both (.binning r) .references).then_,both .placing .scanning,can .shape] ++
      chain [did .bin,did .place] [(can .references).then_,can .scan,can .shape])
  | .binning r => (if r == .sections then chain [] [will .takeBin] else []) ++ chain [] [can .bin]
  | .references => chain [] [can .references]
  | .placing => chain [] [can .place]
  | .scanning => chain [] [can .scan]
  | .assign => after_ (chain [] [(can .assign).then_])
  | .write => chain [] [enter .replan]
  | .writeWide => chain [] [enter .write]
  | .replan => chain [] [enter .retaining]
  | .retaining => chain [] [enter (.writeFile false)] ++ chain [] [enter (.writeFile true)]
  | .writeFile h => after_ (chain [did .extent] ([(enter (.scoped h)).then_] ++ (if h then [] else [(can .headers).then_]) ++
      [(will .identify).then_]) ++ [⟨[did .extent,.foreign],false⟩,⟨[did .extent,.enter (.scoped h) none,.foreign],false⟩])
  | .scoped h => chain [] [(enter (.threads h)).then_]
  | .threads h => chain [] [both (.image h) .tables]
  | .image h =>
    let first := (chain [] [enter .sections]) ++ pairs .sectionsBeside .edits
    let more := if h then first.flatMap fun w => [true,false].map fun b => ⟨w.events ++ [.call .headers (some b)],w.ok && b⟩ else []
    let whole := first ++ more
    (whole.filter fun w => !w.ok || !h || more.contains w) ++ (whole.filter (·.ok)).map fun w => ⟨w.events ++ [.foreign],false⟩
  | .sectionsBeside => chain [] [enter .sections]
  | .edits => chain [] []
  | .sections => pairs .contentSerial .bothSerial ++ pairs .contentShared .bothShared ++
      [true,false].map fun b => ⟨[.enter .contentSide (some b),did .dynamic,did .unwind],b⟩
  | .contentSerial | .contentShared => chain [] [enter .contentSide]
  | .bothSerial => pairs .dynamicSerial .unwindSerial
  | .bothShared => pairs .dynamicShared .unwindShared ++ [true,false].flatMap fun b =>
      [⟨[did .dynamic,.enter .unwindShared (some b)],b⟩,⟨[.enter .dynamicShared (some b),did .unwind],b⟩]
  | .dynamicSerial | .dynamicShared => chain [] [enter .dynamicSide]
  | .unwindSerial | .unwindShared => chain [] [enter .unwindSide]
  | .contentSide => chain [] [can .contents]
  | .dynamicSide => chain [] [can .dynamic]
  | .unwindSide => chain [] [can .unwind]
  | .tables => chain [] [can .tables]

/-! ## Contracts -/

/-- Needs, gives, and whether nothing starts the layout again. -/
def contract (f : Fn) : Contract :=
  let c (needs gives : List Call) (calm := true) : Contract := ⟨Call.set needs,Call.set gives,calm⟩
  let edges (m : Marking) : List Call := if markings m then [.edges] else []
  let front : List Call := [.openInputs,.parse]
  let program : List Call := front ++ [.comdat,.bind,.collect,.undefined,.classify]
  let ready (r : Ready) : List Call := program ++ (if r == .sections then [.binEarly] else [])
  let laid : List Call := program ++ [.frames,.assign]
  let image : List Call := front ++ [.bind,.frames,.assign,.extent]
  match f with
  | .link | .linkInner | .runFull | .scopeFull | .full | .twoStage => c [] [.undefined,.identify] false
  | .fullExpanded | .twoStageExpanded | .expanded | .expandedRun | .expandedScope => c [.openInputs] [.undefined,.identify] false
  | .expand => c [] [.openInputs]
  | .prepare | .raw | .loaded | .population => c [.openInputs] [.parse]
  | .select | .selectBeside => c [.openInputs] [.select]
  | .finish _ _ => c front [.undefined,.identify] false
  | .comdat => c front [.comdat]
  | .globals => c front [.globals]
  | .edges m => c front (edges m)
  | .beside m => c front (.globals :: edges m)
  | .run m r => c (front ++ [.comdat,.globals] ++ edges m) (ready r)
  | .resolve .early => c (front ++ [.comdat,.globals,.edges]) [.winners,.bind,.drain]
  | .resolve .after => c (front ++ [.comdat,.globals,.edges]) [.winners]
  | .resolve .off => c (front ++ [.comdat,.globals]) [.winners]
  | .classify r => c (front ++ [.comdat]) (.classify :: if r == .sections then [.binEarly] else [])
  | .bind | .bindBeside => c (front ++ [.comdat,.winners]) [.bind]
  | .drain => c (front ++ [.markEarly]) [.drain]
  | .layout r | .headed r | .compute r => c (ready r) (laid ++ [.settled]) false
  | .once r | .settleTypes r | .planned r | .rounds r => c (ready r) laid false
  | .farRound | .settle | .settleRound => c laid laid false
  | .relayout | .repacked => c (ready .nothing) [.frames,.assign]
  | .round r => c (ready r) [.frames,.assign]
  | .opening r => c (ready r) [.frames]
  | .prepareBase r => c (ready r) [.shape]
  | .binning r => c (ready r) [.bin]
  | .references => c program [.references]
  | .placing => c (program ++ [.bin]) [.place]
  | .scanning => c (program ++ [.bin,.references]) [.scan]
  | .assign | .closing => c (program ++ [.frames]) [.assign]
  | .write | .writeWide | .replan | .retaining | .writeFile _ => c (laid ++ [.settled]) [.identify]
  | .scoped h | .threads h => c image ([.contents,.dynamic,.unwind,.tables] ++ if h then [.headers] else [])
  | .image h => c image ([.contents,.dynamic,.unwind] ++ if h then [.headers] else [])
  | .sectionsBeside | .sections => c image [.contents,.dynamic,.unwind]
  | .edits => c [] []
  | .contentSerial | .contentShared | .contentSide => c image [.contents]
  | .bothSerial | .bothShared => c image [.dynamic,.unwind]
  | .dynamicSerial | .dynamicShared | .dynamicSide => c image [.dynamic]
  | .unwindSerial | .unwindShared | .unwindSide => c image [.unwind]
  | .tables => c image [.tables]

/-- Every function keeps its contract, so no call starts before the calls that it needs. -/
theorem order (f : Fn) : keeps Call.rules table contract f = true := by
  cases f <;> (try rename_i a <;> cases a) <;> (try rename_i a <;> cases a) <;> decide

/-- No function hides an error. -/
theorem honest (f : Fn) : ∀ w ∈ table f, w.honest = true := by
  cases f <;> (try rename_i a <;> cases a) <;> (try rename_i a <;> cases a) <;> decide

/-- Where the driver leaves the links that the tables cover. -/
def exits : List String := [
  "the last output can be repaired","the last selection can be repeated","bitcode","-r","--zero-to-bss","--discard-section",
  "edited inputs","a second layout without room for patches","compressed sections","--oformat","split debug information",
  "an import library","an image without a header, or a script","a script whose symbols change type",
  "another architecture, or --optimize-bb-jumps","several TOCs","--branch-to-branch",
  "--noinhibit-exec","script strings past 4 GiB","sections without classes"]

/-- Every run of Bald's driver gives what the stages give in their order. -/
theorem driver {T : Types} {c : Calls T} {files : T.Files} {args : T.Args} {mix : Nat → List Stores → ByteArray}
    (faith : Faithful c files args) (threads : Threads mix) {r : Bool} {as : List (Atom Call)} {s : State T}
    (run : Returns table .link r as) (does : Does c mix files args (start c) as s) :
    (r = true → ∃ b, s.out = some b ∧ Stage.link c files args = some b) ∧
      (r = false → .foreign ∉ as → Stage.link c files args = none) :=
  result order ⟨by decide,by decide,by decide⟩ honest faith threads run does

/-- In every run, each call starts after the calls that it needs have succeeded. -/
theorem starts {r : Bool} {as : List (Atom Call)} (run : Returns table .link r as) :
    ∃ e, Call.rules.follow 0 as = some e :=
  let ⟨e,eq,_⟩ := (ordered order _ _ _ run).2 0 (by decide)
  ⟨e,eq⟩

#print axioms driver
#print axioms starts
end Table
end LinkRoutes
