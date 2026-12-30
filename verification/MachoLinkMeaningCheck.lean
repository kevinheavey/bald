import MachoLinkMeaning

/-! Decide whether one choice of addresses explains a finished image. -/
namespace MachoLink.Meaning
open CoreLink
open Std

theorem label_ok {path : String} {r : Result α} {a : α} (h : label path r = .ok a) : r = .ok a := by
  cases r with
  | error => simp [label,Except.mapError] at h
  | ok => simpa [label,Except.mapError] using h

/-- Run a check on every member of a list and keep the proofs. -/
def checkEach (l : List α) (p : α → Prop) (test : ∀ a, Result (PLift (p a))) : Result (PLift (∀ a ∈ l, p a)) :=
  match l with
  | [] => .ok ⟨by simp⟩
  | a :: rest => do
    let ⟨h⟩ ← test a
    let ⟨t⟩ ← checkEach rest p test
    return ⟨fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h
      · exact t b hb⟩

/-! ### No overlaps -/

/-- A place in memory: where it starts, its size, its piece, and whether it may be shared. -/
structure Span where
  start : Nat
  size : Nat
  piece : Nat
  constant : Bool
  deriving Inhabited, Repr

/-- Two spans have no byte in common, or both may be shared. -/
def Span.Clear (s t : Span) : Prop := s.start+s.size ≤ t.start ∨ s.constant = true ∧ t.constant = true

/-- Sweep over spans in the order of their starts. `all` and `own` are the highest ends so far, of
all spans and of those that are not shared. -/
def sweep : Nat → Nat → List Span → Bool
  | _, _, [] => true
  | all, own, s :: rest =>
    if s.constant then own ≤ s.start && sweep (max all (s.start+s.size)) own rest
    else all ≤ s.start && sweep (max all (s.start+s.size)) (max own (s.start+s.size)) rest

theorem sweep_clear : ∀ {l : List Span} {all own : Nat}, sweep all own l = true →
    (∀ s ∈ l, (s.constant = true → own ≤ s.start) ∧ (s.constant = false → all ≤ s.start)) ∧ l.Pairwise Span.Clear
  | [], _, _, _ => ⟨by simp,.nil⟩
  | s :: rest, all, own, h => by
    unfold sweep at h
    split at h
    · rename_i shared
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨bound,pairs⟩ := sweep_clear h.2
      refine ⟨fun t ht => ?_,List.pairwise_cons.mpr ⟨fun t ht => ?_,pairs⟩⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨fun _ => h.1,fun no => by simp [shared] at no⟩
        · exact ⟨(bound t ht).1,fun no => by have := (bound t ht).2 no; omega⟩
      · cases c : t.constant with
        | true => exact .inr ⟨shared,c⟩
        | false => exact .inl (by have := (bound t ht).2 c; omega)
    · rename_i whole
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨bound,pairs⟩ := sweep_clear h.2
      refine ⟨fun t ht => ?_,List.pairwise_cons.mpr ⟨fun t ht => ?_,pairs⟩⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨fun yes => absurd yes whole,fun _ => h.1⟩
        · exact ⟨fun yes => by have := (bound t ht).1 yes; omega,fun no => by have := (bound t ht).2 no; omega⟩
      · refine .inl ?_
        cases c : t.constant with
        | true => have := (bound t ht).1 c; omega
        | false => have := (bound t ht).2 c; omega

namespace Link
variable (l : Link)

/-- The places of all pieces that take up memory. -/
def spans (im : Image) : List Span :=
  (List.range im.place.size).filterMap fun i => (im.at i).bind fun a =>
    let p := l.pieces.all[i]!
    if p.size = 0 then none else some ⟨a,p.size,i,l.shares i⟩

theorem spans_mem {im : Image} {i a : Nat} (h : im.at i = some a) (big : l.pieces.all[i]!.size ≠ 0) :
    (⟨a,l.pieces.all[i]!.size,i,l.shares i⟩ : Span) ∈ l.spans im := by
  refine List.mem_filterMap.mpr ⟨i,List.mem_range.mpr ?_,by simp [h,big]⟩
  by_cases lt : i < im.place.size
  · exact lt
  · simp [Image.at,Array.getElem?_eq_none (Nat.le_of_not_lt lt)] at h

/-- A piece, for messages. -/
def show_ (i : Nat) : String :=
  let p := l.pieces.all[i]!
  let file := p.file.elim "common" fun f => ((l.files[f]?).elim "" (·.path))
  let names := match p.file with
    | some f => p.symbols.toList.filterMap fun k => (l.files[f]?).bind fun f => (f.symbols[k]?).map fun (s : Symbol) => s.name
    | none => []
  s!"{file}: {p.segment},{p.name}+{p.start} ({", ".intercalate (names.take 2)})"

def checkApart (im : Image) : Result (PLift (∀ i j a c, im.at i = some a → im.at j = some c → i ≠ j →
    l.May i j a c)) :=
  let spans := l.spans im
  let sorted := spans.mergeSort fun s t => s.start ≤ t.start
  if h : sweep 0 0 sorted = true then .ok ⟨by
    have pairs := (sweep_clear h).2
    intro i j a c hi hj ne
    by_cases zi : l.pieces.all[i]!.size = 0
    · exact .inl (.inl zi)
    by_cases zj : l.pieces.all[j]!.size = 0
    · exact .inl (.inr (.inl zj))
    have mi : _ ∈ sorted := (List.mergeSort_perm spans _).mem_iff.mpr (l.spans_mem hi zi)
    have mj : _ ∈ sorted := (List.mergeSort_perm spans _).mem_iff.mpr (l.spans_mem hj zj)
    obtain ⟨m,lm,em⟩ := List.getElem_of_mem mi
    obtain ⟨n,ln,en⟩ := List.getElem_of_mem mj
    have all := List.pairwise_iff_getElem.mp pairs
    rcases Nat.lt_trichotomy m n with lt | eq | gt
    · have := all m n lm ln lt
      rw [em,en] at this
      rcases this with far | ⟨x,y⟩
      · exact .inl (.inr (.inr (.inl far)))
      · exact .inr ⟨x,y⟩
    · subst eq
      rw [em] at en
      exact absurd (congrArg Span.piece en) ne
    · have := all n m ln lm gt
      rw [em,en] at this
      rcases this with far | ⟨x,y⟩
      · exact .inl (.inr (.inr (.inr far)))
      · exact .inr ⟨y,x⟩⟩
  else .error <| ((sorted.zip (sorted.drop 1)).find? fun (s,t) => t.start < s.start+s.size && !(s.constant && t.constant)).elim
    "pieces overlap" fun (s,t) => s!"{l.show_ s.piece} and {l.show_ t.piece} overlap at {t.start}"

/-! ### Contents -/

/-- The addresses of pointers, by page. -/
structure Buckets (ps : List Pointer) where
  pages : HashMap Nat (List Nat)
  all : ∀ q ∈ ps, q.address ∈ pages.getD (q.address/4096) []

def buckets : (ps : List Pointer) → Buckets ps
  | [] => ⟨{},by simp⟩
  | p :: ps =>
    let ⟨m,h⟩ := buckets ps
    ⟨m.insert (p.address/4096) (p.address :: m.getD (p.address/4096) []),fun q hq => by
      rw [HashMap.getD_insert]
      rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · split
        · rename_i same
          exact List.mem_cons_of_mem _ (beq_iff_eq.mp same ▸ h q hq)
        · exact h q hq⟩

/-- Addresses of the pointers that take up any of `size` bytes from `a`. -/
def Buckets.near {ps : List Pointer} (b : Buckets ps) (a size : Nat) : List Nat :=
  ((List.range' ((a-7)/4096) ((a+size)/4096-(a-7)/4096+1)).flatMap fun k => b.pages.getD k []).filter fun q => a < q+8 && q < a+size

theorem Buckets.near_all {ps : List Pointer} (b : Buckets ps) {a size : Nat} {q : Pointer} (hq : q ∈ ps) (low : a < q.address+8)
    (high : q.address < a+size) : q.address ∈ b.near a size := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨q.address/4096,List.mem_range'_1.mpr ⟨?_,?_⟩,b.all q hq⟩,by simp [low,high]⟩
  · exact Nat.div_le_div_right (by omega)
  · have : q.address/4096 ≤ (a+size)/4096 := Nat.div_le_div_right (by omega)
    omega

/-- Where the file does not have the bytes of a piece, for messages. -/
def differs (x : Seen) (im : Image) (i a : Nat) (outs : List Reloc.Output) (d : ByteArray) : String :=
  let p := l.pieces.all[i]!
  let hints := (l.hints[i]?).getD []
  match x.view.position a p.size with
  | none => "nothing is stored there"
  | some at_ =>
    let free := (filled outs).map (·,8) ++ (hints.flatMap (·.2)).map (·,4)
    let b := Patch.wipe (x.bytes.extract at_ (at_+p.size)) free
    let w := Patch.wipe d free
    match (List.range p.size).find? fun k => b.get! k != w.get! k with
    | some k => s!"the contents differ from {k}: {Relr.Elf.number b (k/4*4) 4}, not {Relr.Elf.number w (k/4*4) 4}"
    | none =>
      let want := fun o => Relr.Elf.number d o 4
      let have_ := fun o => Relr.Elf.number x.bytes (at_+o) 4
      let skipped := (im.skipped[i]?).getD []
      s!"wrong optimization: {hints.filterMap fun h => if h.2.all fun o => want o == have_ o then none else
        some (h.1,h.2.map fun o => (o,want o,have_ o))}, skipping {skipped}"

/-- The cells and stubs that the fields of a piece use. -/
def checkCells (x : Seen) (im : Image) (i : Nat) : Result (PLift (let p := l.pieces.all[i]!
    ∀ file ∈ p.file, ∀ y ∈ p.fixups.toList.zipIdx, (∀ t ∈ l.leadsTo p file y.1, (im.at t).isSome = true) ∧
      ∀ s ∈ symbolOf y.1, let c := im.choice i y.2
        Choice.Fits l x im (l.job.resolved.referent file s) (l.aliased c file s) (l.calls y.1) c)) :=
  let p := l.pieces.all[i]!
  match h : p.file with
  | none => .ok ⟨by simp only [show l.pieces.all[i]!.file = none from h]; intro _ no; cases no⟩
  | some file => do
    let ⟨ok⟩ ← needAll p.fixups.toList.zipIdx (fun y => (∀ t ∈ l.leadsTo p file y.1, (im.at t).isSome = true) ∧
      ∀ s ∈ symbolOf y.1, let c := im.choice i y.2
        Choice.Fits l x im (l.job.resolved.referent file s) (l.aliased c file s) (l.calls y.1) c) fun y =>
      s!"field at {y.1.offset}: {repr (im.choice i y.2)} does not lead to {repr ((symbolOf y.1).map (l.job.resolved.referent file))}, or {l.leadsTo p file y.1} are missing"
    return ⟨by
      simp only [show l.pieces.all[i]!.file = some file from h]
      intro _ e
      cases e
      exact ok⟩

instance (x : Seen) (i a : Nat) (outs : List Reloc.Output) (d : ByteArray) : Decidable (l.Holds x i a outs d) := by
  unfold Holds; infer_instance

/-- One piece at an address: its fields, pointers and bytes. -/
def checkPiece (x : Seen) (buckets : Buckets x.view.pointers.toList) (im : Image) (i a : Nat) :
    Result (PLift (∃ outs, l.outputs x im i a = .ok outs ∧ l.Filled x im l.pieces.all[i]! a outs ∧
      ∃ d, patched l.pieces.all[i]!.data outs = .ok d ∧ l.Holds x i a outs d ∧ ∀ at_ ∈ x.view.position a l.pieces.all[i]!.size,
        Loosened (fixed x) ((l.hints[i]?).getD []) a (fun o => Relr.Elf.number d o 4) (fun o => Relr.Elf.number x.bytes (at_+o) 4)
          ((im.skipped[i]?).getD []))) :=
  let p := l.pieces.all[i]!
  match l.outputs x im i a with
  | .error e => .error e
  | .ok outs => (match hd : patched p.data outs with
    | .error e => .error e
    | .ok d => do
      let ⟨pointers⟩ ← needAll (p.fixups.toList.zip outs) (fun y => ∀ file ∈ p.file, ∀ ws ∈ l.wanted im x.view.base file y.2,
        x.words (a+y.1.offset) ∈ ws) fun y => s!"field at {y.1.offset}: dyld stores {repr (x.words (a+y.1.offset))}, not {
          repr (p.file.map fun file => l.wanted im x.view.base file y.2)}"
      let ⟨holds⟩ ← need (l.Holds x i a outs d) (l.differs x im i a outs d)
      let ⟨hinted⟩ ← need (∀ at_ ∈ x.view.position a p.size, Loosened (fixed x) ((l.hints[i]?).getD []) a (fun o => Relr.Elf.number d o 4)
        (fun o => Relr.Elf.number x.bytes (at_+o) 4) ((im.skipped[i]?).getD [])) (l.differs x im i a outs d)
      let ⟨alone⟩ ← need (∀ q ∈ buckets.near a p.size, ∃ o ∈ filled outs, q = a+o) "dyld changes other bytes"
      return ⟨outs,rfl,⟨pointers,fun _ hq low high => alone _ (buckets.near_all hq low high)⟩,d,hd,holds,hinted⟩)

/-! ### The rest -/

instance (ss : List OutputSection) (p : Piece) (a : Nat) : Decidable (Placed ss p a) :=
  decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.aligned,h.inside⟩⟩

instance (x : Seen) (im : Image) (f : Function) (start : Nat) (r : Runtime.Compact.Row) : Decidable (l.Unwinds x im f start r) :=
  have : Decidable (match f.frame with
    | none => r.found.encoding%2^28 = f.encoding ∧ r.found.program = none
    | some (_,program) => ∃ found ∈ r.found.program, Padded program found) := by split <;> infer_instance
  have : Decidable (match f.personality, r.found.personality with
    | none, none => True
    | some s, some a => l.Cell x im s a
    | _, _ => False) := by split <;> infer_instance
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,
    fun h => ⟨h.covers,h.rule,h.personality,h.lsda,h.there,h.start⟩⟩

/-- The last row that starts before an address or there, if the rows are in order. -/
def rowAt (rows : Array Runtime.Compact.Row) (a : Nat) : Option Runtime.Compact.Row :=
  rows[Read.lastBefore (rows[·]!.found.start) rows.size a]?

def checkFunction (x : Seen) (im : Image) (f : Function) :
    Result (PLift (f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∃ r ∈ x.rows, l.Unwinds x im f start r)) :=
  match h : im.spot (f.piece,f.offset) with
  | none => .ok ⟨fun _ _ no => by cases no⟩
  | some start =>
    if zero : f.length = 0 then .ok ⟨fun no => absurd zero no⟩ else
    match found : rowAt x.rows start with
    | none => .error s!"{l.show_ f.piece}: no unwind record"
    | some r =>
      if ok : l.Unwinds x im f start r then .ok ⟨fun _ s e => by
        cases e
        exact ⟨r,Array.mem_of_getElem? found,ok⟩⟩
      else .error s!"{l.show_ f.piece}: unwinds from {start} with encoding {r.found.encoding} from {r.found.start} to {r.stop}, not {f.encoding} for {f.length}; {r.found.lsda} for {f.lsda.bind im.spot}, {r.found.personality} for {repr f.personality}"

def checkStarting (x : Seen) (im : Image) : Result (PLift (l.Starting x im)) := do
  have : Decidable (match x.view.entry with
    | none => l.job.options.kind ≠ .program
    | some (.main a stack) => l.job.options.kind = .program ∧ stack = l.job.options.stack ∧
      l.Leads x im (l.job.resolved.named l.job.options.entry) 3 a
    | some (.thread _) => False) := by split <;> infer_instance
  let ⟨entry⟩ ← need _ s!"wrong entry point {repr x.view.entry}"
  let ⟨begins⟩ ← need _ s!"initializers run in another way: {repr (called x 9)}, not {repr ((l.runs 9).map (l.starts x im))}"
  let ⟨ends⟩ ← need _ "terminators run in another way"
  return ⟨entry,begins,ends⟩

theorem contains_mem [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {l : List α} {a : α} :
    (HashSet.ofList l).contains a = true ↔ a ∈ l := by
  rw [HashSet.contains_ofList,List.contains_iff_mem]

def checkExports (x : Seen) (im : Image) : Result (PLift (l.Exports x im)) := do
  let names := HashSet.ofList (x.view.exports.toList.map (·.name))
  let ⟨offered⟩ ← needAll l.job.resolved.table.globals.toList (fun g => l.job.visible g.name = true → ∀ e ∈ l.offer x im g,
    names.contains e.name = true ∨ x.view.kind = 2 ∧ (e.weak = false ∨ (e.target matches .absolute _) = true) ∧ View.mangled e.name = true ∨
      (e.target matches .absolute _) = true ∧ l.idle im g.name = true) fun g => s!"{g.name} is not exported"
  let ⟨true_⟩ ← needAll x.view.exports.toList (fun e => l.passes x e ∨
    (e.name = headerName ∧ x.view.kind = 2 ∧ e.target = .regular x.view.base) ∨
    ∃ g ∈ l.job.resolved.table.find? e.name, l.job.perhaps g.name = true ∧ ∃ o ∈ l.offer x im g, Same o e) fun e =>
      s!"the export {repr e} is not {repr ((l.job.resolved.table.find? e.name).bind (l.offer x im))}"
  let ⟨passed⟩ ← needAll l.job.reexports (fun r => names.contains r.1 = true) fun r => s!"{r.1} is not passed on"
  let ⟨replaces⟩ ← needAll x.view.exports.toList (fun e => e.weak = false → isPassed e = false →
    (l.job.resolved.offered[e.name]?).any (·.provider.weak) = true → Image.bit x.view.flags 15 = true ∧
      (x.view.tables.toList.any (·.name == "chained fixups") = true ∨ e.name ∈ x.view.strong)) fun e =>
        s!"dyld does not learn that {e.name} replaces a weak definition"
  have named : ∀ n, names.contains n = true → ∃ f ∈ x.view.exports.toList, f.name = n := fun _ h =>
    List.mem_map.mp (contains_mem.mp h)
  return ⟨{
    offered := fun g hg v e he => (offered g hg v e he).imp_left (named _)
    true_
    passed := fun r hr => named _ (passed r hr)
    replaces }⟩

def checkAsked (x : Seen) : Result (PLift (l.Asked x)) := do
  let ⟨arch⟩ ← need _ "wrong architecture"
  let ⟨kind⟩ ← need _ "wrong file type"
  let ⟨platforms⟩ ← need _ s!"wrong platforms {repr x.view.platforms}"
  let ⟨loader⟩ ← need _ "wrong loader"
  let ⟨install⟩ ← need _ s!"wrong install name {repr x.view.install}"
  let ⟨runpaths⟩ ← need _ "wrong run paths"
  let ⟨open_⟩ ← need _ "wrong clients"
  let ⟨flags⟩ ← need _ s!"wrong flags {x.view.flags}"
  let ⟨uuid⟩ ← need _ "no UUID"
  let ⟨signed⟩ ← need _ "a signature is missing, or nobody asked for it"
  return ⟨⟨arch,kind,platforms,loader,install,runpaths,open_,flags,uuid,signed⟩⟩

def checkLibraries (x : Seen) : Result (PLift (l.Libraries x)) := do
  let ⟨known⟩ ← needAll _ _ fun (d : Dependency) => s!"wrong library {repr d}"
  let ⟨needed⟩ ← needAll l.job.linked.toList (fun y => l.loads y = true → ∃ d ∈ x.view.dependencies.toList, d.installName = y.library.installName ∨ d.installName ∈ y.older) fun y =>
    s!"{y.library.installName} is not loaded"
  let ⟨optional⟩ ← needAll l.job.linked.toList _ fun y => s!"{y.library.installName} may be missing, or may not, against its uses"
  let ⟨order⟩ ← need _ "libraries are not in the order of the command"
  return ⟨⟨known,needed,optional,order⟩⟩

def checkChosen : Result (PLift l.Chosen) := do
  let ⟨strong⟩ ← needAll (List.range l.files.size) (fun f => ∀ k < l.files[f]!.symbols.size, let s := l.files[f]!.symbols[k]!
    s.strong = true → ∃ c ∈ l.job.resolved.chosen s.name, c.file = f ∧ c.symbol = k) fun f =>
      s!"{l.files[f]!.path}: a name has another definition"
  let ⟨honest⟩ ← needAll l.job.resolved.table.globals.toList l.job.resolved.Honest fun g => s!"{g.name} has the wrong definition"
  let ⟨follows⟩ ← needAll l.job.resolved.table.globals.toList l.job.resolved.Follows fun g => s!"{g.name} is not its target"
  return ⟨fun f k s found yes => by
    obtain ⟨o,ho,hs⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨lf,rfl⟩ := Array.getElem?_eq_some_iff.mp ho
    obtain ⟨lk,rfl⟩ := Array.getElem?_eq_some_iff.mp hs
    have := strong f (List.mem_range.mpr lf) k
    simp only [files] at this
    rw [getElem!_pos l.job.resolved.files f lf,getElem!_pos l.job.resolved.files[f].symbols k lk] at this
    exact this lk yes,honest,follows⟩

def checkUsed (x : Seen) (im : Image) : Result (PLift (∀ q ∈ x.view.pointers.toList, ∀ o name addend, q.word = .bind o name addend false →
    q.stage.rank ≠ 1 → name ∈ l.uses im ∨ name = "dyld_stub_binder" ∧ ∃ p ∈ x.view.pointers.toList, p.stage.rank = 2)) := do
  let used := HashSet.ofList (l.uses im)
  let lazy := x.view.pointers.toList.any (·.stage.rank == 2)
  let ⟨ok⟩ ← needAll x.view.pointers.toList (fun q => (match q.word with
    | .bind _ name _ false => q.stage.rank == 1 || used.contains name || name == "dyld_stub_binder" && lazy
    | _ => true) = true) fun q => s!"dyld needs {repr q.word} at {q.address}, but nothing uses it"
  return ⟨fun q hq o name addend is start => by
    have := ok q hq
    rw [is] at this
    simpa only [used,lazy,beq_iff_eq,start,Bool.or_eq_true,false_or,Bool.and_eq_true,HashSet.contains_ofList,List.contains_iff_mem,
      List.any_eq_true,or_assoc] using this⟩

/-- Check one way to explain an image. -/
def check (x : Seen) (im : Image) : Result (PLift (l.Explains x im)) := do
  let ⟨chosen⟩ ← l.checkChosen
  let pieces := List.range l.pieces.all.size
  let ⟨size⟩ ← need (im.place.size = l.pieces.all.size) "wrong number of pieces"
  let places := pieces.filterMap fun i => (im.at i).map (i,·)
  have known : ∀ i, (im.at i).isSome = true → i < l.pieces.all.size := fun i h => by
    by_cases lt : i < im.place.size
    · omega
    · simp [Image.at,Array.getElem?_eq_none (Nat.le_of_not_lt lt)] at h
  have listed : ∀ i a, im.at i = some a → (i,a) ∈ places := fun i a h =>
    List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (known i (by simp [h])),by simp [h]⟩
  let ⟨asked⟩ ← l.checkAsked x
  let ⟨libraries⟩ ← l.checkLibraries x
  let ⟨named⟩ ← needAll (l.job.asked l.pieces) (fun i => (im.at i).isSome = true) fun i => s!"{l.show_ i} is missing, but the command asks for it"
  let ⟨roots⟩ ← needAll pieces (fun i => l.root l.pieces.all[i]! = true → (im.at i).isSome = true) fun i => s!"{l.show_ i} is missing"
  let ⟨supports⟩ ← needAll pieces (fun i => l.pieces.all[i]!.flags &&& 0x8000000 ≠ 0 → l.pieces.all[i]!.isFrame = false →
    l.job.lost l.pieces.all[i]! = false → ∀ t ∈ l.job.targets l.pieces l.pieces.all[i]!, (im.at t).isSome = true → (im.at i).isSome = true)
      fun i => s!"{l.show_ i} is missing, but supports something"
  let ⟨placed⟩ ← needAll places (fun y => Placed x.view.sections.toList l.pieces.all[y.1]! y.2) fun y =>
    s!"{l.show_ y.1} is misplaced at {y.2} in {(x.around y.2).map fun s => (s.segment,s.name,s.flags)}"
  let ⟨apart⟩ ← l.checkApart im
  let ⟨cells⟩ ← checkEach places _ fun y => label s!"{l.show_ y.1} at {y.2}" (l.checkCells x im y.1)
  let buckets := buckets x.view.pointers.toList
  let ⟨contents⟩ ← checkEach places _ fun y => label s!"{l.show_ y.1} at {y.2}" (l.checkPiece x buckets im y.1 y.2)
  let ⟨used⟩ ← l.checkUsed x im
  let ⟨unwinding⟩ ← checkEach l.pieces.functions.toList _ (l.checkFunction x im)
  let ⟨starting⟩ ← l.checkStarting x im
  let ⟨exports⟩ ← l.checkExports x im
  have cells : l.Cells x im := fun i a h => cells _ (listed i a h)
  have unwinding : l.Unwinding x im := fun f hf => unwinding f (Array.mem_toList_iff.mpr hf)
  return ⟨{
    chosen
    keeps := {
      known
      asked := named
      roots := fun i lt => roots i (List.mem_range.mpr lt)
      fields := fun i h file hf q hq t ht => by
        obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem hq
        exact (cells i a ha file hf (_,k) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt))).1 t ht
      unwinds := fun f hf big h t ht => by
        obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨_,_,u⟩ := unwinding f hf big (a+f.offset) (by simp [Image.spot,ha])
        exact u.there t ht
      supports := fun i lt => supports i (List.mem_range.mpr lt) }
    places := ⟨fun _ => .rfl,fun i a h => placed _ (listed i a h),apart⟩
    cells
    fields := fun i a h => let ⟨outs,ok,_⟩ := contents _ (listed i a h); ⟨outs,ok⟩
    pointers := ⟨fun i a outs h ok => by
      obtain ⟨_,again,filled,_⟩ := contents _ (listed i a h)
      cases ok.symm.trans again
      exact filled,used⟩
    bytes := fun i a outs h ok => by
      obtain ⟨_,again,_,d,hd,bytes,_⟩ := contents _ (listed i a h)
      cases ok.symm.trans again
      exact ⟨d,hd,bytes⟩
    hinted := fun i a outs d at_ h ok hd there => by
      obtain ⟨_,again,_,_,hd',_,hinted⟩ := contents _ (listed i a h)
      cases ok.symm.trans again
      cases hd.symm.trans hd'
      exact hinted at_ there
    unwinding, starting, exports, asked, libraries }⟩

/-- Check a file, given a way to find an explanation, which is not trusted. -/
def audit (find : Seen → Result Image) (b : ByteArray) : Result (PLift (l.Right b)) :=
  match read : MachoLink.check b with
  | .error e => .error s!"not a valid image: {e}"
  | .ok v => match Runtime.check b (v.pointers.toList.filter (·.stage == .start)) with
    | .error e => .error s!"a wrong table: {e}"
    | .ok ⟨c,valid⟩ => do
      let im ← find (seen b v c)
      let ⟨ok⟩ ← l.check (seen b v c) im
      return ⟨v,c,im,(check_sound read).1,(check_sound read).2,valid,ok⟩

end Link
end MachoLink.Meaning
