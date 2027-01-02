import RunForward
import MachoLiveStage
import MachoLinkTwoFiles

/-! All that `kept_all` assumes holds for a link of two files. The walk starts at `_g`, whose name the command asks for, and reaches the function that it calls. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_live RunForward MachoLiveStep MachoLiveRun
open MachoLink MachoLink.Meaning MachoLink.Bald
open PeWalkMarks (Mark)
open MachoLiveStage
open MachoLink.TwoFiles (partsA partsB)
namespace MachoLiveStageExample

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h
def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨.from l h⟩

instance types : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
/-- No section has frames or unwind records, and there are no literals. -/
instance calls : Calls Unit where
  function0 _ _ := ok none
  function1 _ _ := ok false
  function2 _ _ _ _ := ok none
  function3 _ _ _ _ := ok none
  function4 _ _ _ := ok none

def symbol (desc : Std.U16) : bald_macho_types.Nlist64 := ⟨0#u32, 15#u8, 1#u8, desc, 0#u64⟩
def atom (relocs : alloc.vec.Vec bald_macho_types.RelocationInfo) : bald_macho_input.MachoSection (σ := Unit) :=
  ⟨(), (), 0#u64, 4#u64, 0#u32, 2#u32, 0#u64, 0#u32, 0#u32, relocs, none⟩
/-- A call of symbol 1. -/
def call : bald_macho_types.RelocationInfo := ⟨0#i32, 754974721#u32⟩

def object (sections : alloc.vec.Vec (bald_macho_input.MachoSection (σ := Unit))) (symbols : alloc.vec.Vec bald_macho_types.Nlist64) (homes : alloc.vec.Vec Std.U32) :
    bald_macho_input.MachoObject (σ := Unit) where
  copy_hashes := none
  «name» := ""
  data := slice []
  cputype := 16777228#i32
  cpusubtype := 0#i32
  flags := 0#u32
  layout_order := 0#u32
  platform := 0#u8
  minimum_os := 0#u32
  has_weak_definitions := false
  lto_generated := false
  lto_mtime := 0#u32
  lto_weak_losers := none
  outranked := false
  sections
  symbols
  references := ()
  has_indirect_symbols := false
  sym_name_lens := slice []
  sym_name_starts := slice []
  sym_name_hashes := slice []
  linker_options := vec []
  optimization_hints := vec []
  data_in_code := (0#u32, 0#u32)
  sym_sect := homes
  strtab_off := 0#usize
  strtab_len := 0#usize
def objectA := object (vec [atom (vec [])]) (vec [symbol 128#u16]) (vec [0#u32])
def objectB := object (vec [atom (vec [call]), atom (vec [])]) (vec [symbol 0#u16, symbol 0#u16]) (vec [0#u32, 1#u32])

def callee : Ref := ⟨1#u32, 1#u32⟩
def caller : Ref := ⟨1#u32, 0#u32⟩
/-- Names 0, 1 and 2 are `_f`, `_g` and `_h`. Another name has no definition. -/
def graph_ : graph.Graph (σ := Unit) where
  objects := slice [objectA, objectB]
  lookups := slice [(), ()]
  names := ⟨vec [0#usize, 1#usize, 3#usize], vec [0#u32, 1#u32, 0#u32]⟩
  definitions := ⟨vec [some (callee, false), some (caller, false), some (callee, false), none]⟩
  edges := { «local» := ⟨slice [0#usize, 1#usize, 3#usize], vec [vec [], vec [], vec []]⟩, named := ⟨vec []⟩ }

/-- Marks of one thread. What was asked of them is all that they have. -/
def was (s : Asked) (o n : Nat) : Bool := s.any fun
  | (.node m, true) => UScalar.val m.object == o && UScalar.val m.section == n
  | _ => false
def named (s : Asked) (k : Nat) : Bool := s.any fun
  | (.name m, true) => UScalar.val m == k
  | _ => false
def marks : graph.Marks Asked where
  reach s n := let new := !was s (UScalar.val n.object) (UScalar.val n.section); ok (new, s ++ [(.node n, new)])
  «name» s k := let new := !named s (UScalar.val k); ok (new, s ++ [(.name k, new)])

theorem paired (s : Slice bald_macho_types.RelocationInfo) : bald_macho_read.pairs.paired_relocations s 16777228#i32 = ok ⟨s, 0#usize, .Arm64, false⟩ := rfl

theorem whole {b : Bool} {h} (arm64 : b = true) : bald_macho_reloc_target.liveness.has_implicit_addend b (num .U8 2 h) = ok false := by subst arm64; rfl

/-! ## The walk -/

theorem logged : Logged marks id where
  reach s n b s' h := by have h := (Prod.mk.inj (Result.ok_injective h)); rw [← h.2, ← h.1]; rfl
  «name» s k b s' h := by have h := (Prod.mk.inj (Result.ok_injective h)); rw [← h.2, ← h.1]; rfl

/-- The numbers of names. -/
def ids (s : String) : Name := if s = "_f" then 0#u32 else if s = "_g" then 1#u32 else if s = "_h" then 2#u32 else 3#u32
/-- What Bald's tables say. -/
noncomputable def leads (k : Name) : Option Ref := match (bald_macho_live_definitions.Definitions.leads graph_.definitions k).match with
  | .ok r => r
  | _ => none
noncomputable def called (o i : Std.U32) : Name := match (bald_macho_names.ObjectNames.get graph_.names ⟨o, i⟩).match with
  | .ok k => k
  | _ => 3#u32
noncomputable def setting : Setting Unit := ⟨graph_, leads, called⟩
theorem good : setting.Good where
  names := ⟨
    fun k r h => by change bald_macho_live_definitions.Definitions.leads graph_.definitions k = ok r at h; show leads k = r; unfold leads; rw [h, Result.match.ok],
    fun o i k h => by change bald_macho_names.ObjectNames.get graph_.names ⟨o, i⟩ = ok k at h; show called o i = k; unfold called; rw [h, Result.match.ok]⟩
  wide x mem := by
    have : x ∈ [objectA, objectB] := by simpa [setting, graph_, slice, Slice.from_val] using mem
    rcases List.mem_cons.mp this with rfl | this
    · decide
    · rw [List.mem_singleton.mp this]; decide

theorem leads_g : setting.leads 1#u32 = some caller := good.names.leads _ _ (by forward [setting, graph_, vec, caller, callee])
theorem leads_f : setting.leads 0#u32 = some callee := good.names.leads _ _ (by forward [setting, graph_, vec, caller, callee])
theorem leads_h : setting.leads 2#u32 = some callee := good.names.leads _ _ (by forward [setting, graph_, vec, caller, callee])
theorem leads_no : setting.leads 3#u32 = none := good.names.leads _ _ (by forward [setting, graph_, vec, caller, callee])
theorem called_a : setting.called 0#u32 0#u32 = 0#u32 := good.names.called _ _ _ (by forward [setting, graph_, vec, caller, callee])
theorem called_g : setting.called 1#u32 0#u32 = 1#u32 := good.names.called _ _ _ (by forward [setting, graph_, vec, caller, callee])
theorem called_f : setting.called 1#u32 1#u32 = 0#u32 := good.names.called _ _ _ (by forward [setting, graph_, vec, caller, callee])

/-- One worker that keeps all its work. -/
def habit : Habit Asked := ⟨fun _ => ok false, fun s => ok (s, .new _)⟩
/-- What it was told: the call leads to the callee, which it finds twice. -/
def news : Asked := [(.node callee, true), (.name 0#u32, true), (.node callee, false)]
def first_ : Asked := [(.node caller, true)]
def job : Job Asked := ⟨first_, vec [caller], first_ ++ news, [], habit⟩

/-- A worker with fewer atoms doesn't share its work. With and without overflow checks. -/
theorem batches {two : Std.Usize} (is : two.val = 2) : two * walk.BATCH = ok (num .Usize 128 (below_two (by decide))) ∧
    Std.Usize.wrapping_mul two walk.BATCH = num .Usize 128 (below_two (by decide)) := by
  have batch : walk.BATCH.val = 64 := by rw [walk.BATCH]; rfl
  obtain ⟨n, run, wraps, value⟩ := Straight.timesSize two walk.BATCH (by rw [is, batch]; scalar_tac)
  rw [is, batch] at value
  have : n = num .Usize 128 (below_two (by decide)) := UScalar.eq_of_val_eq (by rw [value, UScalar.ofNatCore_val_eq])
  exact ⟨by rw [run, this], by rw [wraps, this]⟩

theorem shifts {a : Nat} {ha} {i : Std.I32} (h : 0 ≤ i.val ∧ i.val < 32) : (num .U32 a ha >>> i : Result Std.U32) =
    ok (num .U32 (a / 2^i.val.toNat) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m, run, is, -⟩ := Straight.result (UScalar.ShiftRight_IScalar_spec (num .U32 a ha) i h.1 h.2)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.shiftRight_eq_div_pow]))

theorem visits : walk.visit (worker setting marks habit) (first_, []) (vec [caller]) = ok (first_ ++ news, []) := by
  set_option maxRecDepth 100000 in
  forward [worker, habit, setting, first_, news, graph_, caller, callee, marks, was, named, objectB, objectA, object, slice, vec, atom, call, symbol, paired, ↓whole,
    bald_macho_types.ARM64_RELOC_ADDEND, bald_macho_types.ARM64_RELOC_SUBTRACTOR, bald_macho_types.N_EXT, bald_macho_types.N_SECT, bald_macho_types.N_TYPE,
    bald_macho_types.N_WEAK_DEF, bald_macho_types.CPU_TYPE_X86_64, bald_macho_types.CPU_TYPE_ARM, batches, shifts]

/-- The command asks for `_g`. -/
def taken (k : Name) : Prop := k = 1#u32

theorem walked_ : Walk setting marks id [caller] taken [job] where
  ran j mem := by
    rw [List.mem_singleton.mp mem]
    exact ⟨fun s s' more h => by rw [← (Prod.mk.inj (Result.ok_injective h)).1], visits⟩
  started n mem := ⟨job, List.mem_singleton_self _, by rw [show job.work.val = [caller] from Slice.from_val _ _]; exact mem⟩
  spawned i j at_ b mem := by
    match i with
    | 0 => cases at_; cases mem
    | i+1 => cases at_
  asked j mem := by
    rw [List.mem_singleton.mp mem]
    refine ⟨news, rfl, fun m none_ => .inl ⟨job, List.mem_singleton_self _, news, rfl, ?_⟩⟩
    have : m = .node callee := by simpa [news] using none_
    rw [this]; exact List.mem_cons_self
  known k h n to_ := by
    rw [show k = 1#u32 from h, leads_g] at to_
    cases to_; exact List.mem_singleton_self _

/-- Before the first round, or after it. -/
abbrev State := Bool
def jobs (t : State) : List (Job Asked) := if t then [job] else []
noncomputable def told (p : Prop) : Bool := @decide p (Classical.propDecidable p)
theorem told_iff {p : Prop} : told p = true ↔ p := @decide_eq_true_iff p (Classical.propDecidable p)
theorem told_no {p : Prop} (h : ¬p) : told p = false := Bool.eq_false_iff.mpr fun yes => h (told_iff.mp yes)

/-- `supported` asks as Bald does. The second round never comes. -/
noncomputable def rounds : walk.Rounds State where
  run t new _ := if told (t = false ∧ new.val = [caller]) then ok true else fail .panic
  is_marked t a := ok (told (Reached id [caller] (jobs t) a))
  supported t a := do
    let (seen, _) ← graph.Graph.refer asking graph_ a ⟨[], by simp⟩ (.new _)
    ok (told (seen.live (Reached id [caller] (jobs t)) (Referred id taken (jobs t))))
  mark _ _ := fail .panic

theorem runs : Runs setting marks id taken rounds (fun _ => [caller]) jobs where
  run t new support t' h _ _ := by
    unfold rounds at h
    dsimp only at h
    split at h
    · rename_i e
      obtain ⟨rfl, _⟩ := told_iff.mp e
      cases Result.ok_injective h
      exact ⟨rfl, walked_, List.nil_prefix⟩
    · simp at h
  is_marked t a b h := by
    cases Result.ok_injective h; exact told_iff
  supported t a b h := by
    obtain ⟨⟨seen, stack⟩, asked, h⟩ := PartialLoop.bound h
    cases Result.ok_injective h
    exact ⟨seen, stack, asked, told_iff⟩
  mark t a t' h := by simp [rounds] at h

/-- The weak `_f`, whose section has S_ATTR_LIVE_SUPPORT. -/
def other : Ref := ⟨0#u32, 0#u32⟩

theorem sets (m : Mark Ref Name) : Sets id [job] m ↔ m = .node callee ∨ m = .name 0#u32 := by
  constructor
  · rintro ⟨j, mem, new, h, asked⟩
    rw [List.mem_singleton.mp mem] at h
    rw [← List.append_cancel_left h] at asked
    simpa [news] using asked
  · intro h
    refine ⟨job, List.mem_singleton_self _, news, rfl, ?_⟩
    rcases h with rfl | rfl <;> simp [news]

theorem apart_ : ¬Reached id [caller] [job] other := by
  unfold Reached
  rw [sets]
  simp [other, caller, callee]

theorem vec_is {α : Type} {l : List α} {h} : (vec l h).val = l := Slice.from_val _ _

theorem settles : walk.settle rounds false (vec [caller]) (vec [other]) = ok true := by
  have marked : rounds.is_marked true other = ok false := congrArg ok (told_no apart_)
  have lives : rounds.supported true other = ok false := by
    have asks : graph.Graph.refer asking graph_ other ⟨[], by simp⟩ (.new _) = ok (⟨[], by simp⟩, .new _) := by
      forward [graph_, other, caller, callee, asking, objectB, objectA, object, slice, vec, atom, call, symbol, paired]
    unfold rounds
    dsimp only
    refine (first_ok asks).trans ?_
    exact congrArg ok (told_no (by simp [Questions.live]))
  have ran : rounds.run false (vec [caller]) = fun _ => ok true := by
    funext s; simp [rounds, vec_is, told_iff]
  forward [marked, lives, ran, vec_is]

/-! ## What the walk says of the link -/

open MachoLink.TwoFiles (r link selected)
abbrev l : Link := link

theorem sameA : at_ caller 1 0 ∧ at_ callee 1 1 ∧ at_ other 0 0 := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

def parts (o : Nat) : Option Parts := if o = 0 then some partsA else if o = 1 then some partsB else none
theorem parts_are {o : Nat} {q : Parts} (h : parts o = some q) : o = 0 ∧ q = partsA ∨ o = 1 ∧ q = partsB := by
  match o with
  | 0 => cases h; exact .inl ⟨rfl, rfl⟩
  | 1 => cases h; exact .inr ⟨rfl, rfl⟩
  | o+2 => cases h

theorem showsA : Shows objectA partsA where
  arch := by decide
  arm _ := by decide
  sections := rfl
  records n rs h := by
    obtain ⟨rfl, rfl⟩ := MachoLink.TwoFiles.one h
    exact ⟨_, rfl, rfl⟩
  rows k y h := by
    obtain ⟨rfl, rfl⟩ := MachoLink.TwoFiles.one h
    exact ⟨_, rfl, rfl, rfl⟩
  home := rfl
  frames _ _ _ _ _ _ _ := ⟨rfl, rfl⟩
theorem showsB : Shows objectB partsB where
  arch := by decide
  arm _ := by decide
  sections := rfl
  records n rs h := by
    rcases MachoLink.TwoFiles.two h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl⟩
  rows k y h := by
    rcases MachoLink.TwoFiles.two h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl, rfl⟩
  home := rfl
  frames _ _ _ _ _ _ _ := ⟨rfl, rfl⟩

theorem knows : Knows setting parts ids where
  objects o q h := by
    rcases parts_are h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨objectA, rfl, showsA⟩
    · exact ⟨objectB, rfl, showsB⟩
  names o k q y h at' := by
    rcases parts_are h with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨e', rfl⟩ := MachoLink.TwoFiles.one at'
      rw [show o = 0#u32 from UScalar.eq_of_val_eq e, show k = 0#u32 from UScalar.eq_of_val_eq e', called_a]; rfl
    · rcases MachoLink.TwoFiles.two at' with ⟨e', rfl⟩ | ⟨e', rfl⟩
      · rw [show o = 1#u32 from UScalar.eq_of_val_eq e, show k = 0#u32 from UScalar.eq_of_val_eq e', called_g]; rfl
      · rw [show o = 1#u32 from UScalar.eq_of_val_eq e, show k = 1#u32 from UScalar.eq_of_val_eq e', called_f]; rfl

noncomputable def w : Walked := walked setting parts ids (Reached id [caller] (jobs true)) (Referred id taken (jobs true))

theorem reads : w.Reads l selected where
  files f o g ob hg := by
    obtain ⟨lt, rfl⟩ := MachoLink.TwoFiles.object ob
    match o with
    | 0 => cases hg; exact ⟨_, rfl, MachoLink.TwoFiles.readsA⟩
    | 1 => cases hg; exact ⟨_, rfl, MachoLink.TwoFiles.readsB⟩
    | o+2 => omega
  own _ _ _ h := by cases h
  aliases f o g i s t ob hg hs loc := by
    obtain ⟨lt, rfl⟩ := MachoLink.TwoFiles.object ob
    match o, i with
    | 0, 0 => cases hg; cases hs; cases loc
    | 0, i+1 => cases hg; cases hs
    | 1, 0 => cases hg; cases hs; cases loc
    | 1, 1 => cases hg; cases hs; cases loc
    | 1, i+2 => cases hg; cases hs
    | o+2, _ => omega
  sound := MachoLink.TwoFiles.sound
  lsda f mem := by rw [show l.pieces.functions = #[] from MachoLink.TwoFiles.functions] at mem; simp at mem
  apart i needed := by
    have lists := Pieces.make_lists (show Pieces.make l.job.resolved = .ok l.pieces from MachoLink.TwoFiles.made)
    have lt := (needs_keeps lists fun f mem => by rw [show l.pieces.functions = #[] from MachoLink.TwoFiles.functions] at mem; simp at mem).known i needed
    exact MachoLink.TwoFiles.ordinary i (MachoLink.TwoFiles.size ▸ lt)

/-- There is no other object to go through. -/
theorem straight {i j : Nat} (lt : i < 3) (h : Through l selected i j) : i = j := by
  induction h with
  | here => rfl
  | @made i f q t j own none_ mem =>
    obtain ⟨a, b, c⟩ := MachoLink.TwoFiles.owners
    have : selected.object f ≠ none := by
      match i with
      | 0 => cases a.symm.trans own; decide
      | 1 => cases b.symm.trans own; decide
      | 2 => cases c.symm.trans own; decide
    exact absurd none_ this

theorem leads_to {n : String} {f k a : Nat} (h : r.home (r.named n) = .inside f k a) :
    f = 1 ∧ ((n = "_f" ∨ n = "_h") ∧ k = 1 ∧ a = 4 ∧ w.leads n = some (1,1) ∨ n = "_g" ∧ k = 0 ∧ a = 0 ∧ w.leads n = some (1,0)) := by
  rcases MachoLink.TwoFiles.homes (n := n) with ⟨e, is⟩ | ⟨e, rfl⟩ | e | e
  · cases e.symm.trans h
    refine ⟨rfl, .inl ⟨is, rfl, rfl, ?_⟩⟩
    show (setting.leads (ids n)).map _ = _
    rcases is with rfl | rfl
    · rw [show ids "_f" = 0#u32 from rfl, leads_f]; rfl
    · rw [show ids "_h" = 2#u32 from rfl, leads_h]; rfl
  · cases e.symm.trans h
    refine ⟨rfl, .inr ⟨rfl, rfl, rfl, ?_⟩⟩
    show (setting.leads (ids "_g")).map _ = _
    rw [show ids "_g" = 1#u32 from rfl, leads_g]; rfl
  · cases e.symm.trans h
  · cases e.symm.trans h

theorem no_common {n c : String} : r.home (r.named n) ≠ .common c := by
  intro h
  rcases MachoLink.TwoFiles.homes (n := n) with ⟨e, _⟩ | ⟨e, _⟩ | e | e <;> cases e.symm.trans h

theorem agrees : w.Agrees l selected where
  leads n f k a o _ home ob := by
    obtain ⟨rfl, is⟩ := leads_to home
    obtain ⟨_, rfl⟩ := MachoLink.TwoFiles.object ob
    rcases is with ⟨_, rfl, rfl, to_⟩ | ⟨_, rfl, rfl, to_⟩
    · refine ⟨1, to_, fun g q s ps hg hq hs hps => ?_⟩
      cases hg; cases hq; cases hs; cases hps
      exact ⟨0, 4, by decide, by decide, .inl (by decide), .inl (by decide)⟩
    · refine ⟨0, to_, fun g q s ps hg hq hs hps => ?_⟩
      cases hg; cases hq; cases hs; cases hps
      exact ⟨0, 4, by decide, by decide, .inl (by decide), .inl (by decide)⟩
  common _ _ _ h := absurd h no_common
  made n f k a t off _ home none_ := by
    obtain ⟨rfl, _⟩ := leads_to home
    cases none_
  crosses i p f o n t e y at' own _ _ _ mem end_ crosses := by
    obtain ⟨a, b, c⟩ := MachoLink.TwoFiles.owners
    obtain ⟨a', b', c'⟩ := MachoLink.TwoFiles.refers
    obtain ⟨rfl, cases_⟩ := MachoLink.TwoFiles.piece at'
    rcases cases_ with rfl | rfl | rfl
    · rw [a'] at mem; simp at mem
    · rw [b'] at mem
      cases b.symm.trans own
      obtain rfl : y = MachoLink.TwoFiles.call := by simpa using mem
      obtain ⟨i, is, there⟩ := crosses
      rw [show l.job.resolved = r from rfl, MachoLink.TwoFiles.goes] at end_
      cases List.mem_singleton.mp end_
      cases is
      cases (congrArg (Option.map (·.1)) MachoLink.TwoFiles.apart).symm.trans there
    · rw [c'] at mem; simp at mem

theorem starts : w.Starts l selected where
  asked i mem j h := by
    rw [MachoLink.TwoFiles.asked] at mem
    cases List.mem_singleton.mp mem
    obtain rfl := straight (by decide) h
    show match l.pieces.all[1]!.file with | none => _ | some f => _
    rw [show l.pieces.all[1]!.file = _ from MachoLink.TwoFiles.owners.2.1]
    dsimp only
    exact ⟨0, ⟨1, partsB, [(0,4,0)], 0, 4, MachoLink.TwoFiles.owners.2.1, rfl, rfl, by decide +kernel, List.mem_cons_self, by decide +kernel, by decide +kernel⟩, caller,
       ⟨rfl, rfl⟩, .inl (List.mem_singleton_self _)⟩
  roots i lt h := by
    exact absurd ((MachoLink.TwoFiles.roots (MachoLink.TwoFiles.size ▸ lt)).symm.trans h) (by decide)
  handlers f mem := by rw [show l.pieces.functions = #[] from MachoLink.TwoFiles.functions] at mem; simp at mem

theorem plain : w.Plain l selected where
  files i p f at' _ own := by
    obtain ⟨a, b, c⟩ := MachoLink.TwoFiles.owners
    obtain ⟨rfl, cases_⟩ := MachoLink.TwoFiles.piece at'
    rcases cases_ with rfl | rfl | rfl
    · cases a.symm.trans own; exact ⟨0, rfl⟩
    · cases b.symm.trans own; exact ⟨1, rfl⟩
    · cases c.symm.trans own; exact ⟨1, rfl⟩
  reasons i p t p' f _ _ _ at' own := by
    obtain ⟨a, b, c⟩ := MachoLink.TwoFiles.owners
    obtain ⟨rfl, cases_⟩ := MachoLink.TwoFiles.piece at'
    rcases cases_ with rfl | rfl | rfl
    · cases a.symm.trans own; exact ⟨0, rfl⟩
    · cases b.symm.trans own; exact ⟨1, rfl⟩
    · cases c.symm.trans own; exact ⟨1, rfl⟩
  aliases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := absurd h no_common

/-- **All that `kept_all` assumes holds here.** So Bald keeps the function that `_g` calls, whose atom the claim needs. -/
theorem holds : l.Keeps (Needs l) ∧ w.Keeps l selected 2 := by
  obtain ⟨keeps, kept⟩ := kept_all (l := l) (x := selected) runs good logged (Slice.from_val _ _).symm (fun k h n to_ => by
    rw [show k = 1#u32 from h, leads_g] at to_
    cases to_; exact (congrArg (caller ∈ ·) (Slice.from_val _ _)).mpr (List.mem_singleton_self _)) settles knows (fun o q n s h at' flag _ => by
      rcases parts_are h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := MachoLink.TwoFiles.one at'
        exact ⟨other, ⟨rfl, rfl⟩, .inl (by rw [vec_is]; exact List.mem_singleton_self _)⟩
      · rcases MachoLink.TwoFiles.two at' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl flag) MachoLink.TwoFiles.made agrees reads starts plain
  refine ⟨keeps, kept 2 (.field (i := 1) (file := 1) (q := MachoLink.TwoFiles.call) (.asked ?_) MachoLink.TwoFiles.owners.2.1 ?_ ?_)⟩
  · rw [MachoLink.TwoFiles.asked]; exact List.mem_singleton_self _
  · rw [show l.pieces.all[1]!.fixups = _ from MachoLink.TwoFiles.refers.2.1]; exact List.mem_singleton_self _
  · exact MachoLink.TwoFiles.leads ▸ List.mem_singleton_self _

#print axioms holds
end MachoLiveStageExample
