import PeLinkMeaning

/-! Decide `Preserves` for given addresses. Each check returns a proof of what it
found, so an accepted file does preserve its inputs. -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr
open Std

/-- Keep a value with where it came from. -/
def keep (r : Result α) : Result {y // r = .ok y} :=
  match r with
  | .ok y => .ok ⟨y,rfl⟩
  | .error e => .error e

def keep? (o : Option α) (reason : String) : Result {y // o = some y} :=
  match o with
  | some y => .ok ⟨y,rfl⟩
  | none => .error reason

namespace Link
variable (l : Link) (x : Output) (im : Image)

def checkRelocated (f n : Nat) (s : Section) (a : Nat) (d : ByteArray) : Result (PLift (Relocated l x im f n s a d)) := do
  let size ← rule (d.size = s.data.size) "contents have the wrong size"
  let ⟨fs,h⟩ ← keep (l.fields x im f s)
  let copied ← rule ((wipe d (fs.map (·.span) ++ l.completed f n s)).data = (wipe s.data (fs.map (·.span) ++ l.completed f n s)).data)
    "contents were changed"
  let far ← apart (fs.map (·.span)) "relocated fields overlap"
  let ok ← every (fun q : Field => label s!"field at {q.offset}" do
    let inside ← rule (q.offset+q.rule.field.width ≤ d.size) "outside the section"
    let w := Elf.number d q.offset q.rule.field.width
    let holds ← rule (q.Holds x a w) s!"holds {w}, which is not {repr q.rule.formula} of {repr q.target} + {q.addend}"
    let moves ← rule (q.Moves x a) "the loader moves it when it should not, or the reverse"
    let corrected ← rule ((q.correction.all fun slot => im.corrections.contains (slot,a+q.offset,8*q.rule.field.width)) = true)
      "the startup code does not know that this is in a DLL"
    return ⟨inside.down,holds.down,moves.down,corrected.down⟩) fs
  return ⟨size.down,fs,h,copied.down,far.down,ok.down⟩

def checkHeld (f n : Nat) (s : Section) (a : Nat) : Result (PLift (Held l x im f n s a)) := do
  let aligned ← rule (l.align s ∣ a) s!"address {a} is not aligned to {l.align s}"
  if z : s.size = 0 then
    let empty ← rule (s.fixups.size = 0) "an empty section has relocated fields"
    return ⟨aligned.down,fun h => absurd z h,fun _ => empty.down⟩
  else
    let ⟨r,region⟩ ← keep? (x.mapped.region a s.size) s!"address {a} is outside every section"
    let fits ← rule (s.data.size ≤ s.size) "more contents than room"
    let access ← rule (allows (l.flags s) r = true) "wrong memory protection"
    let stored ← rule (s.data.size = 0 ∨ a-r.address+s.data.size ≤ r.stored) "contents are not in the file"
    let d := x.bytes.extract (r.offset+(a-r.address)) (r.offset+(a-r.address)+s.data.size)
    let contents ← l.checkRelocated x im f n s a d
    have size : d.size = s.data.size := contents.down.size
    have small := fits.down
    let zeros ← rule (Zeros x.bytes (r.offset+(a-r.address)+d.size) (r.offset+min (a-r.address+s.size) r.stored)) "zeros were changed"
    return ⟨aligned.down,fun _ => ⟨r,d,⟨region,by rw [size]; exact small,by rw [size]; exact stored.down,by rw [size],zeros.down⟩,access.down,contents.down⟩,
      fun h => absurd h z⟩

def checkPlaced (t : Thing) (a : Nat) : Result (PLift (l.Placed x im t a)) :=
  match t with
  | .part f n =>
    if h : ((l.pointer? f n).any fun slot => im.at slot == some a) = true then .ok ⟨.inl h⟩ else do
      let ⟨s,hs⟩ ← keep? (l.section? f n) "no such section"
      let ok ← l.checkHeld x im f n s a
      return ⟨.inr ⟨s,hs,ok.down⟩⟩
  | .slot f n => do
    let ⟨(library,source),hs⟩ ← keep? (l.slotOf f n) "not an import"
    let bound ← rule (((x.imports[a]?).any fun i => i.1 == library && i.2.1 == l.options.delayed.contains library && sameSource (l.options.delayed.contains library) source i.2.2) = true)
      s!"the slot at {a} is for {repr x.imports[a]?} instead of {repr (library,l.options.delayed.contains library,source)}"
    if late : l.options.delayed.contains library = true then
      let ⟨(row,helper),hl⟩ ← keep? (x.late a) "the first contents of a delayed slot do not load it"
      let known ← rule ((x.delays.any fun d => d.1 == row && d.2.slots.any (·.1 == a)) = true) "loads another DLL"
      let ⟨to,ht⟩ ← keep (l.named l.options.helper)
      match to, ht with
      | .place t offset, ht => do
        let right ← rule (im.reach t offset = some helper) s!"does not call {l.options.helper}"
        return ⟨library,source,hs,bound.down,fun _ => ⟨row,helper,hl,known.down,t,offset,ht,right.down⟩⟩
      | _, _ => throw s!"{l.options.helper} has no address"
    else return ⟨library,source,hs,bound.down,fun h => absurd h late⟩
  | .jump f => do
    let ⟨slot,hs⟩ ← keep? (im.at (.slot f 0)) "the slot has no address"
    let through ← rule (x.through a = some slot) s!"the code at {a} does not jump through the slot at {slot}"
    return ⟨slot,hs,through.down⟩
  | .made name => do
    let ok ← rule (l.Made x im name a) s!"{name} is not at {a}, or unsupported"
    return ⟨ok.down⟩

/-! ## Storage -/

/-- Spans in order of their start, given where all spans of each use so far end. -/
def clear (alone shared system : Nat) : List Span → Bool
  | [] => true
  | s :: rest =>
    let stop := s.start+s.size
    decide (alone ≤ s.start) && match s.use with
    | .alone => decide (shared ≤ s.start ∧ system ≤ s.start) && clear (max alone stop) shared system rest
    | .shared => decide (system ≤ s.start) && clear alone (max shared stop) system rest
    | .system => decide (shared ≤ s.start) && clear alone shared (max system stop) rest

theorem clear_exact : ∀ {l : List Span} {a b c : Nat}, clear a b c l = true → l.Pairwise (fun s t => s.start ≤ t.start) →
    (∀ s ∈ l, a ≤ s.start ∧ (s.use ≠ .shared → b ≤ s.start) ∧ (s.use ≠ .system → c ≤ s.start)) ∧ l.Pairwise Compatible
  | [], _, _, _, _, _ => by simp
  | s :: rest, a, b, c, h, sorted => by
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    simp only [clear,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ha,h⟩ := h
    split at h <;> rename_i hs <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at h <;>
      obtain ⟨hb,h⟩ := h <;> obtain ⟨each,apart⟩ := clear_exact h sorted <;>
      refine ⟨fun t ht => ?_,List.pairwise_cons.mpr ⟨fun t ht => ?_,apart⟩⟩
    all_goals
      first
      | (rcases List.mem_cons.mp ht with rfl | ht
         · simp_all
         · obtain ⟨p,q,r⟩ := each t ht
           refine ⟨by omega,fun u => ?_,fun u => ?_⟩
           · have := q u; omega
           · have := r u; omega)
      | (obtain ⟨p,q,r⟩ := each t ht
         cases ht' : t.use <;> simp only [ht',ne_eq,reduceCtorEq,not_false_eq_true,not_true_eq_false,forall_const,false_implies] at q r <;>
           simp only [Compatible,hs,ht',ne_eq,reduceCtorEq,not_false_eq_true,not_true_eq_false,and_true,and_false,or_false,or_true] <;> omega)

theorem Compatible.symm {s t : Span} : Compatible s t → Compatible t s
  | .inl h => .inr (.inl h)
  | .inr (.inl h) => .inl h
  | .inr (.inr h) => .inr (.inr ⟨h.1.symm,h.1 ▸ h.2⟩)

/-- The first spans that are in each other's way. -/
def clash : List Span → String
  | s :: t :: rest => if t.start < s.start+s.size && (s.use == .alone || s.use != t.use) then s!"{repr s} and {repr t}" else clash (t :: rest)
  | _ => ""

def checkSpans (spans : List Span) : Result (PLift (spans.Pairwise Compatible)) := do
  let sorted := spans.mergeSort fun s t => decide (s.start ≤ t.start)
  let ok ← rule (clear 0 0 0 sorted = true) s!"two things share memory: {clash sorted}"
  have order : sorted.Pairwise fun s t : Span => s.start ≤ t.start :=
    (List.pairwise_mergeSort (le := fun s t : Span => decide (s.start ≤ t.start))
      (fun a b c h k => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) spans).imp fun h => by simpa using h
  return ⟨(clear_exact ok.down order).2.perm (List.mergeSort_perm spans _) fun h => Compatible.symm h⟩

/-! ## Tables -/

def checkFollows (space : Bool) (a : Nat) : (ps : List (Member × Nat)) → Result (PLift (l.Follows x space a ps))
  | [] => .ok ⟨trivial⟩
  | (m,b) :: rest => do
    let rest ← checkFollows space (b+m.section_.size) rest
    if h : b = up (l.align m.section_) a then return ⟨.inl h,rest.down⟩ else do
      let _ ← rule (space = true ∧ a ≤ b) s!"{m.section_.name} of file {m.file} is at {b}, and what comes before ends at {a}"
      let ok ← rule (space = true ∧ a ≤ b) "a gap in a table"
      let ⟨r,hr⟩ ← keep? (x.mapped.region a (b-a)) "outside every section"
      let zeros ← rule (Zeros x.bytes (r.offset+(a-r.address)) (r.offset+min (a-r.address+(b-a)) r.stored)) "a gap in a table is not empty"
      return ⟨.inr ⟨ok.down.1,ok.down.2,r,.empty,⟨hr,Nat.zero_le _,.inl rfl,by
        apply ByteArray.ext; simp,by simpa using zeros.down⟩,rfl⟩,rest.down⟩

private def checkChain (name : String) : (ps : List (Member × Nat)) → Result (PLift (l.Chain x name ps))
  | [] => .ok ⟨trivial⟩
  | (m,a) :: rest => l.checkFollows x (l.spaced name) (a+m.section_.size) rest

def checkListed (name : String) (ms : List Member) (ps : List (Member × Nat)) (own : ∀ p ∈ ps, p.1.Among ms) : Result (PLift (l.Listed x im name ms ps)) := do
  let known ← rule (∀ p ∈ ps, im.at (.part p.1.file p.1.number) = some p.2) "wrong address"
  let all ← every (fun m : Member => do
    let ⟨p,hp⟩ ← keep? (ps.find? fun p => p.1.file == m.file && p.1.number == m.number) s!"{m.section_.name} of file {m.file} is not there"
    let at_ ← rule (im.at (.part m.file m.number) = some p.2) "wrong address"
    have h := List.find?_some hp
    return ⟨p,List.mem_of_find?_eq_some hp,by simp at h; exact h.1,by simp at h; exact h.2,at_.down⟩) ms
  let ordered ← rule ((ps.map (·.1)).Pairwise fun p q => l.kind name p.section_ = l.kind name q.section_ → l.before name p q = true) "out of order"
  let follows ← every (fun kind => l.checkChain x name (ps.filter fun p => l.kind name p.1.section_ == kind)) (ps.map fun p => l.kind name p.1.section_).eraseDups
  return ⟨fun p mem => ⟨own p mem,known.down p mem⟩,all.down,ordered.down,fun kind => by
    by_cases some_ : ∃ p ∈ ps, l.kind name p.1.section_ = kind
    · obtain ⟨p,hp,is⟩ := some_
      exact follows.down kind (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p,hp,is⟩))
    · have none_ : (ps.filter fun p => l.kind name p.1.section_ == kind) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp e => some_ ⟨p,hp,eq_of_beq e⟩
      rw [none_]
      trivial⟩

/-! ## The whole file -/

private def checkEntry : Result (PLift (match l.entry with
    | none => x.view.entry = none
    | some name => ∃ t offset, l.named name = .ok (.place t offset) ∧ (im.reach t offset).isSome = true ∧ im.reach t offset = x.view.entry)) :=
  match l.entry with
  | none => rule _ "there should be no entry point"
  | some name => do
    let ⟨to,ht⟩ ← keep (l.named name)
    match to, ht with
    | .place t offset, ht => do
      let ok ← rule ((im.reach t offset).isSome = true ∧ im.reach t offset = x.view.entry) s!"the entry point is not {name}"
      return ⟨t,offset,ht,ok.down⟩
    | _, _ => throw s!"{name} has no address"

/-- Check a file with the addresses that `describe` can name in messages. -/
def check (describe : Thing → String) : Result (PLift (Preserves l x im)) := do
  let headed ← rule (l.Headed x) (s!"the headers do not say what was asked for: " ++
    toString (repr (x.view.machine,x.view.library,x.view.base,x.view.subsystem,x.view.protections,x.view.fixed,x.view.stack,x.view.heap,x.version,x.view.characteristics)) ++ " instead of " ++
    toString (repr (l.options.machine,l.options.library,l.options.job.base,l.options.job.subsystem,l.options.job.protections,l.options.job.fixed,l.options.job.stack,l.options.job.heap,l.options.job.version,l.options.job.large)))
  let guarded ← rule (l.Guarded x) "the program can write to its code"
  let titled ← rule (l.Titled x) s!"the export table says {repr x.view.exportName} instead of {repr l.title}"
  let entry ← l.checkEntry x im
  let placed ← every (P := fun p : Thing × Nat => l.Placed x im p.1 p.2)
    (fun p => label (describe p.1) (l.checkPlaced x im p.1 p.2)) im.place.toList
  let routed ← every (fun p : (Nat × Nat × Nat) × Nat => rule (l.Routed x im p.1 p.2)
    s!"the code at {p.2} does not jump to where {describe (.part p.1.1 p.1.2.1)} was moved") im.routes.toList
  let corrected ← rule (im.corrections ≠ [] → (im.at (.made (l.options.machine.decorate listStart))).isSome = true)
    "nothing finds the list of corrections"
  let once ← apart (im.corrections.map fun c => (c.2.1,c.2.2/8)) "a field is corrected twice"
  let ⟨rows,hr⟩ ← keep (l.rows x im)
  let listed ← every (fun r : Nat × Nat × Nat => rule (x.rows.contains r = true) s!"the function at {r.1} lost its exception row {repr r}") rows
  let spans ← checkSpans (im.place.toList.filterMap (l.span? im) ++ im.jumps x.view.machine ++ l.strays x im rows)
  let tables ← every (P := fun t : String × List Member => (∃ m ∈ t.2, (im.at (.part m.file m.number)).isSome = true) →
      ∃ places, l.Listed x im t.1 t.2 places) (fun t => label s!"table {t.1}" do
    if h : ∃ m ∈ t.2, (im.at (.part m.file m.number)).isSome = true then
      let places := (t.2.filterMap fun m => (im.at (.part m.file m.number)).map (m,·)).mergeSort fun p q =>
        if l.loose t.1 then decide (p.2 ≤ q.2) else
          if p.1.section_.name != q.1.section_.name then l.earlier p.1.section_.name q.1.section_.name else
          decide (l.rank p.1 < l.rank q.1) || l.rank p.1 == l.rank q.1 &&
            (decide (p.1.file < q.1.file) || p.1.file == q.1.file && decide (p.2 ≤ q.2))
      have own : ∀ p ∈ places, p.1.Among t.2 := by
        intro p mem
        obtain ⟨m,hm,is⟩ := List.mem_filterMap.mp (List.mem_mergeSort.mp mem)
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp is
        exact ⟨m,hm,rfl,rfl,rfl⟩
      let ok ← l.checkListed x im t.1 t.2 places own
      return ⟨fun _ => ⟨places,ok.down⟩⟩
    else return ⟨fun k => absurd k h⟩) (l.tables im).toList
  let threaded ← rule (l.threadless = false → ∀ p ∈ im.places ((l.tables im).getD ".tls" []), l.within ((l.tables im).getD ".tls" []) p.1 = true → l.Threaded x p)
    "the template of thread-local storage is incomplete or not aligned"
  let handled ← rule (l.Handled x im) "Windows refuses an exception handler"
  let threads ← rule (l.Directed x im 9 l.threads) s!"the directory of thread-local storage is not {l.threads}"
  let config ← rule (l.Directed x im 10 l.config ∨ l.unconfigured = true ∧ (x.view.directory 10).1 = 0) "the load configuration is not _load_config_used"
  let ⟨all,ha⟩ ← keep l.resources
  let resources ← rule (l.Stocks all x.resources) "the resources are not those of the inputs"
  let present ← every (fun a : Ask => rule (∃ e ∈ x.view.exports.toList, l.Serves im e a) s!"{a.name} is not exported, or leads elsewhere") l.asked
  let asked ← every (fun e : Export => rule (l.Asked im e) s!"export {e.names} was not asked for, or leads elsewhere") x.view.exports.toList
  return ⟨headed.down,guarded.down,titled.down,entry.down,fun t a h => placed.down (t,a) (HashMap.mem_toList_iff_getElem?_eq_some.mpr h),routed.down,corrected.down,
    once.down,⟨rows,hr,listed.down,spans.down⟩,tables.down,threaded.down,handled.down,threads.down,config.down,⟨all,ha,resources.down⟩,present.down,asked.down⟩

end Link
end PeLink.Meaning
