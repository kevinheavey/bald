import DynDemand

/-! Demand is keyed by the original lookup spelling. Rank fallback for
forced archive roots uses file and DSO indices. Regular history has
a different fallback, position zero. -/
namespace Relr.Dynamic.Dso
open Select

inductive Def where
  | missing | weak | deferred | section (file : Nat) | common | linker | absolute | discarded
  | dynamic (provider : Option Nat)
  deriving DecidableEq, Repr

structure Order where
  files : List Nat
  libs : List Nat

structure Lib where
  lib : Library
  archive : Bool
  checked : Bool
  weak : Nat → Bool
  nobits : Nat → Bool
  common : Nat → Bool

def exports (d : Lib) (n : NameBytes) := d.lib.defs.any (fun e => e.1 == n)

def displaces (d : Lib) (s : Export) :=
  !d.weak s.ordinal && ![2,10,6].contains s.kind && !d.common s.ordinal &&
    (s.size == 0 || !d.nobits s.ordinal)

def commonDemand (ds : List Lib) (n : NameBytes) (visible : Bool) (defn : Def) :=
  ds.any fun d => !d.checked && d.lib.defs.any fun e => e.1 == n && displaces d e.2 &&
    visible && defn == .common

theorem commonReason (ds : List Lib) (n : NameBytes) (visible : Bool) (defn : Def) :
    commonDemand ds n visible defn ↔ ∃ d ∈ ds, d.checked = false ∧
      ∃ e ∈ d.lib.defs, e.1 = n ∧ d.weak e.2.ordinal = false ∧ e.2.kind ∉ [2,10,6] ∧
        d.common e.2.ordinal = false ∧ (e.2.size = 0 ∨ d.nobits e.2.ordinal = false) ∧
        visible ∧ defn = .common := by
  simp [commonDemand,displaces,List.any_eq_true,and_assoc]

def prior (history : List NameBytes) (n : NameBytes) (defn : Def) :=
  if history.contains n then match defn with
    | .dynamic p => p
    | _ => none
  else none

theorem pinned (history : List NameBytes) (n : NameBytes) (defn : Def) (i : Nat) :
    prior history n defn = some i ↔ n ∈ history ∧ defn = .dynamic (some i) := by
  cases defn <;> simp [prior] <;> split <;> simp_all

def archiveRoot (o : Order) (forced : Bool) (defn : Def) (id : Nat) :=
  forced && match defn with
  | .dynamic _ => true
  | .section file => (o.libs[id]?).getD id < (o.files[file]?).getD file
  | _ => false

def archiveDemand (o : Order) (ds : List Lib) (n : NameBytes) (forced : Bool) (defn : Def) :=
  ds.any fun d => d.archive && exports d n && archiveRoot o forced defn d.lib.id

theorem archiveReason (o : Order) (ds : List Lib) (n : NameBytes) (forced : Bool) (defn : Def) :
    archiveDemand o ds n forced defn ↔
      ∃ d ∈ ds, d.archive ∧ (∃ e ∈ d.lib.defs, e.1 = n) ∧ forced ∧
        ((∃ p, defn = .dynamic p) ∨ ∃ f, defn = .section f ∧
          (o.libs[d.lib.id]?).getD d.lib.id < (o.files[f]?).getD f) := by
  cases defn <;> simp [archiveDemand,exports,archiveRoot,List.any_eq_true,and_assoc]

def request (positional wrapped : Bool) (ds : List Lib) (n : NameBytes) (defn : Def) :=
  if wrapped then (false,false) else
  if positional then (defn != .missing,false) else
  (false,(match defn with | .missing | .dynamic (some _) => true | _ => false) &&
    ds.any (fun d => exports d n))

def scheduled (ds : List Lib) (names : List NameBytes) (positional : Bool)
    (wrapper : NameBytes → Bool) (definition : NameBytes → Def) :=
  (names.filter fun n => (request positional (wrapper n) ds n (definition n)).1).map
    fun n => (0,n)

theorem schedule (ds : List Lib) (names : List NameBytes) (positional : Bool)
    (wrapper : NameBytes → Bool) (definition : NameBytes → Def) (i : Nat) (n : NameBytes) :
    (i,n) ∈ scheduled ds names positional wrapper definition ↔
      i = 0 ∧ n ∈ names ∧ positional ∧ wrapper n = false ∧ definition n ≠ .missing := by
  cases positional <;> cases h : wrapper n <;> simp [scheduled,request,List.mem_map,h]
  exact and_comm.trans (and_congr eq_comm Iff.rfl)

/-- An object that defines a requested name answers from its own position,
once for each name. -/
def answered (o : Order) (names : List NameBytes) (positional : Bool)
    (wrapper : NameBytes → Bool) (definition : NameBytes → Def) : List (Nat × NameBytes) :=
  names.eraseDups.filterMap fun n =>
    if positional && !wrapper n then match definition n with
      | .section f => some ((o.files[f]?).getD 0,n)
      | _ => none
    else none

theorem answer (o : Order) (names : List NameBytes) (positional : Bool)
    (wrapper : NameBytes → Bool) (definition : NameBytes → Def) (i : Nat) (n : NameBytes) :
    (i,n) ∈ answered o names positional wrapper definition ↔
      n ∈ names ∧ positional ∧ wrapper n = false ∧
        ∃ f, definition n = .section f ∧ i = (o.files[f]?).getD 0 := by
  simp only [answered,List.mem_filterMap,List.mem_eraseDups]
  constructor
  · rintro ⟨m,hm,h⟩
    split at h
    · rename_i on
      split at h
      · rename_i f hf
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp at on
        exact ⟨hm,on.1,on.2,f,hf,rfl⟩
      · simp at h
    · simp at h
  · rintro ⟨hm,hp,hw,f,hf,rfl⟩
    exact ⟨n,hm,by simp [hp,hw,hf]⟩

theorem requested (ds : List Lib) (n : NameBytes) (defn : Def) (positional wrapped : Bool) :
    (request positional wrapped ds n defn).2 ↔
      positional = false ∧ wrapped = false ∧
      (defn = .missing ∨ ∃ i, defn = .dynamic (some i)) ∧
      ∃ d ∈ ds, ∃ e ∈ d.lib.defs, e.1 = n := by
  cases positional <;> cases wrapped <;> cases defn <;>
    simp [request,List.any_eq_true,exports]
  case false.false.dynamic p => cases p <;> simp

/-- Check retained exports, including those from a replacement DSO. -/
def satisfies (ds : List Lib) (n : NameBytes) (auto : Bool) : Def → Bool
  | .dynamic _ => ds.any (fun d => exports d n)
  | .weak | .deferred | .missing => false
  | .linker => !auto
  | _ => true

def report (ok : NameBytes → Bool) (keep : Bool) (names : List NameBytes) :=
  names.reverse.foldl (fun r n =>
    if ok n then r else (keep,r.2 ++ [n])) (true,[])

private theorem visit (ok : NameBytes → Bool) (keep : Bool) (xs : List NameBytes)
    (accept : Bool) (ys : List NameBytes) :
    xs.foldl (fun r n => if ok n then r else (keep,r.2 ++ [n])) (accept,ys) =
      (if xs.all ok then accept else keep,ys ++ xs.filter (fun n => !ok n)) := by
  induction xs generalizing accept ys with
  | nil => simp
  | cons n xs ih => cases h : ok n <;> simp [h,ih]

theorem requirements (ok : NameBytes → Bool) (keep : Bool) (names : List NameBytes) :
    (report ok keep names).2 = (names.filter (fun n => !ok n)).reverse ∧
    ((report ok keep names).1 ↔ keep ∨ ∀ n ∈ names, ok n) := by
  rw [report,visit]
  simp [List.all_eq_true,List.filter_reverse]
  exact or_comm

structure Flags where
  regular : Bool := false
  archive : Bool := false
  dso : Bool := false
  common : Bool := false
  diagnostic : Bool := false
  deriving DecidableEq

structure State where
  flags : Flags := {}
  available : Bool := false
  strong : Bool := false
  deriving DecidableEq

inductive Event where
  | demand (diag : Bool)
  | strong | weak | script | common
  deriving DecidableEq

def arrive (defined displaced : Bool) (s : State) : Event → State
  | .demand diag => if s.available || defined then s else
      {s with flags := {s.flags with regular := true, diagnostic := s.flags.diagnostic || diag}}
  | .weak => ⟨{},true,s.strong⟩
  | .strong | .script => ⟨{},true,true⟩
  | .common =>
      if s.strong then s else
      ⟨if displaced then {} else {archive := s.flags.archive, common := true},true,false⟩

def answers (f : Flags) (provider : Option Nat) (available : Bool) (d : Lib) (s : Export) :=
  (f.regular && provider.all (fun i => i == d.lib.id)) ||
  (f.dso && !available) || (f.common && displaces d s) || (f.archive && d.archive)

def firstAnswer (f : Flags) (provider : Option Nat) (available : Lib → Bool)
    (n : NameBytes) (ds : List Lib) :=
  ds.find? (fun d => (definition d.lib n).any (answers f provider (available d) d))

theorem precedence (f : Flags) (provider : Option Nat) (available : Lib → Bool)
    (n : NameBytes) (ds : List Lib) (d : Lib) (hit : firstAnswer f provider available n ds = some d) :
    (∃ s, definition d.lib n = some s ∧
      ((f.regular ∧ (provider = none ∨ provider = some d.lib.id)) ∨
       (f.dso ∧ available d = false) ∨ (f.common ∧ displaces d s) ∨ (f.archive ∧ d.archive))) ∧
    ∃ pre post, ds = pre ++ d :: post ∧ ∀ x ∈ pre, ∀ s, definition x.lib n = some s →
      answers f provider (available x) x s = false := by
  obtain ⟨hd,pre,post,eq,miss⟩ := List.find?_eq_some_iff_append.mp hit
  constructor
  · cases h : definition d.lib n with
    | none => simp [h] at hd
    | some s =>
      refine ⟨s,rfl,?_⟩
      cases provider <;> simpa [h,answers,or_assoc] using hd
  · refine ⟨pre,post,eq,?_⟩
    intro x hx s found
    have m := miss x hx
    simpa [found] using m

theorem settled (defined displaced : Bool) (es : List Event) :
    es.foldl (arrive defined displaced) ⟨{},true,true⟩ = ⟨{},true,true⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> exact ih

theorem strongWins (defined displaced : Bool) (before after : List Event) (s : State) :
    (before ++ .strong :: after).foldl (arrive defined displaced) s = ⟨{},true,true⟩ := by
  rw [List.foldl_append,List.foldl_cons]
  exact settled defined displaced after

theorem weakCommon (defined : Bool) (s : State) (h : s.strong = false) :
    ([Event.weak,.common].foldl (arrive defined false) s).flags = {common := true} := by
  simp [arrive,h]

def due (limit : Option Nat) (x : Nat × Event) :=
  limit.all fun bound => x.1 < bound || (x.1 == bound && x.2 == .script)

def advance (limit : Option Nat) (defined displaced : Bool) (s : State) :
    List (Nat × Event) → State × List (Nat × Event)
  | [] => (s,[])
  | x::xs => if due limit x then advance limit defined displaced (arrive defined displaced s x.2) xs
    else (s,x::xs)

theorem boundary (limit : Option Nat) (defined displaced : Bool) (s : State)
    (xs : List (Nat × Event)) :
    advance limit defined displaced s xs =
      (((xs.takeWhile (due limit)).map Prod.snd).foldl (arrive defined displaced) s,
       xs.dropWhile (due limit)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases h : due limit x <;> simp [advance,h,ih]

theorem samePosition (time : Nat) (defined displaced : Bool) (s : State)
    (e : Event) (xs : List (Nat × Event)) :
    advance (some time) defined displaced s ((time,e)::xs) =
      if e = .script then advance (some time) defined displaced ⟨{},true,true⟩ xs
      else (s,(time,e)::xs) := by
  cases e <;> simp [advance,due,arrive]

theorem ordinary (ds : List Lib) (q : Query) (available : Lib → Bool) :
    (firstAnswer {regular := true} none available q.name ds).map Lib.lib =
      (Select.resolve (ds.map Lib.lib) q).map Prod.fst := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold firstAnswer Select.resolve at ih ⊢
    cases h : definition d.lib q.name <;>
      simp [h,answers,ih]

theorem physicalWinner (f : Flags) (provider : Option Nat) (available : Lib → Bool)
    (n : NameBytes) (ds : List Lib) (d : Lib) (hit : firstAnswer f provider available n ds = some d)
    (img : Mixed.Image) (id : Nat) (used : Bool) (origin : d.lib = library img id used) :
    ∃ s, definition d.lib n = some s ∧ Physical img s ∧ answers f provider (available d) d s := by
  have test := List.find?_some hit
  cases found : definition d.lib n with
  | none => simp [found] at test
  | some s =>
    refine ⟨s,rfl,physical (n := n) (id := id) (used := used) (origin ▸ found),?_⟩
    simpa [found] using test

/-- One regular object and one provider, with an unrelated object first.
GNU schedules requests from rank zero. In this family the history collector
sees only COMMON. A final section definition is an event only when the
name was requested. -/
def initial (d : Lib) (n : NameBytes) (k : Option Archive.Kind) (lld forced after : Bool) :=
  let idx := if after then 3 else 2
  let rank := if after then 2 else 3
  let defn := match k with
    | some .strongData | some .strongCode | some .weakDef => Def.section 0
    | _ => .dynamic (some d.lib.id)
  let order : Order := ⟨[idx],[rank]⟩
  let root := request (!lld) false [d] n defn
  let arch := archiveDemand order [d] n forced defn
  let start : State := { flags := { archive := arch, regular := (forced && root.2) ||
    (lld && k == some .strongRef) } }
  let requested := if forced && root.1 then [(0,Event.demand false)] else []
  let found := if forced then
    (answered order [n] (!lld) (fun _ => false) (fun _ => defn)).map (fun e => (e.1,Event.strong))
    else []
  let regular := if lld then [] else match k with
    | some .common => [(idx,Event.common)]
    | some .strongRef => [(idx,Event.demand true)]
    | _ => []
  (advance (some rank) false false start (requested ++ found ++ regular)).1

theorem single (d : Lib) (f : Flags) (n : NameBytes) :
    firstAnswer f none (fun _ => false) n [d] = some d ↔
      ∃ s, definition d.lib n = some s ∧
       (f.regular ∨ f.dso ∨ (f.common ∧ displaces d s) ∨ (f.archive ∧ d.archive)) := by
  cases h : definition d.lib n <;>
    simp [firstAnswer,List.find?_cons,h,answers]
  split <;> rename_i test <;> simp [or_assoc,and_assoc] at test ⊢ <;> exact test

theorem forcedSection (d : Lib) (n : NameBytes) (after : Bool) :
    (initial d n (some .strongData) true true after).flags.regular = false ∧
    (initial d n (some .strongData) false true after).flags.regular = after := by
  cases after <;> exact ⟨rfl,rfl⟩

def defer (rel : Bool) (names : List NameBytes) (ds : List Lib) :=
  !rel && (names.contains (Flow.Input.string "__ehdr_start") ||
    names.any (fun n => ds.any fun d => exports d n))

theorem late (rel : Bool) (names : List NameBytes) (ds : List Lib) :
    defer rel names ds ↔ rel = false ∧
      (Flow.Input.string "__ehdr_start" ∈ names ∨
       ∃ n ∈ names, ∃ d ∈ ds, ∃ e ∈ d.lib.defs, e.1 = n) := by
  simp [defer,exports,List.any_eq_true]

def checkNames (rel explicit keep : Bool) (ds used : List Lib) (definition : NameBytes → Def)
    (names : List NameBytes) :=
  let later := defer rel names ds
  let automatic := fun n => later && !explicit && n == Flow.Input.string "__ehdr_start"
  let ok := fun n => satisfies (if later then used else []) n (automatic n) (definition n)
  (if later then [] else names, later,report ok keep names)

theorem dynamicRequirement (rel explicit keep : Bool) (ds used : List Lib)
    (definition : NameBytes → Def) (names : List NameBytes) (n : NameBytes)
    (input : n ∈ names) (p : Option Nat) (dynamic : definition n = .dynamic p) :
    n ∉ (checkNames rel explicit keep ds used definition names).2.2.2 ↔
      defer rel names ds ∧ ∃ d ∈ used, ∃ e ∈ d.lib.defs, e.1 = n := by
  unfold checkNames
  dsimp only
  rw [(requirements ..).1]
  cases defer rel names ds <;>
    simp [input,dynamic,satisfies,exports,List.any_eq_true]

end Relr.Dynamic.Dso
