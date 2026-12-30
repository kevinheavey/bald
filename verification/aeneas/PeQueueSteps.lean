import PeQueueProvide
import PeQueue

/-! Bald's queue for `lld-link` does the steps of the model in `PeQueue`. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_pe_extract_level.providers (Providers)

/-- The names that a list of numbers stands for. -/
def names (l : List Std.Usize) : List Nat := l.map (·.val)

/-- The pairs of a list of fallbacks. -/
def pairs (l : List (Slice Std.U8 × (Std.Usize × Std.Usize))) : List (Nat × Nat) := l.map fun x => (x.2.1.val,x.2.2.val)

/-- What Bald's record of a file says to do. If a file was parsed ahead, `fresh` has the names of it that were new. -/
def readsOf (p : bald_pe_extract_steps.Parsed) (fresh : Option bald_pe_extract_fresh.Fresh) : PeQueue.Reads :=
  let known : bald_pe_extract_types.ArchiveSymbols := p.symbols
  let weak := (known.weak_ids.value.map fun v => names v.val).getD []
  let symbols := match fresh with
    | none => (names known.defined.val,names known.undefined.val)
    | some f => (f.defined.val.map fun x : Std.U32 => x.val,f.undefined.val.map fun x : Std.U32 => x.val)
  ⟨symbols.1 ++ weak,symbols.2,names p.libraries.val,names p.suppresses.val,pairs p.alternates.val⟩

/-- The work that Bald's tasks are compared with: what each file and library is, and which member of a library that is loaded whole a file is. -/
structure Place where
  w : PeQueue.World
  whole : Nat → Option PeQueue.Member
  /-- The bytes of each name. -/
  key : Nat → List Nat
  /-- What may be left to do of a file that was parsed ahead (`PeQueue.News`). -/
  news : Nat → PeQueue.Reads → Prop

/-- A member as the model has it. -/
def plainly (m : Std.Usize × Std.U64) : PeQueue.Member := (m.1.val,m.2.val)

/-- What Bald knows of a file. Weak names that only stand in for a definition (`IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY`) are for ARM64EC. -/
structure Record (key : Nat → List Nat) (p : bald_pe_extract_steps.Parsed) (r : PeQueue.Reads) : Prop where
  reads : readsOf p none = r
  plain : p.anti_dependencies.val = []
  spelt : ∀ x ∈ p.alternates.val, x.1.val.map (·.val) = key x.2.1.val

/-- What a task of Bald's queue stands for. -/
inductive Stands (spot : Place) : PeQueue.Job → Task → Prop
  | object {i p fresh} (reads : Record spot.key p (spot.w.file i)) (alone : spot.whole i = none)
      (new : ∀ f, fresh = some f → spot.news i (readsOf p (some f))) : Stands spot (.file i) (.Object p fresh)
  | imports {i p} (reads : Record spot.key p (spot.w.file i)) (alone : spot.whole i = none) : Stands spot (.file i) (.Imports p)
  | loaded {i m p} (reads : Record spot.key p (spot.w.file i)) (whole : spot.whole i = some (plainly m)) : Stands spot (.file i) (.Loaded m p)
  | library (l : Std.Usize) : Stands spot (.library l.val) (.Library l)
  | member (m : Std.Usize × Std.U64) (reason : Std.Usize) : Stands spot (.member (plainly m) reason.val) (.Member m reason)

theorem push_ {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {a : α} {b : β} (one : R a b) :
    List.Forall₂ R (l ++ [a]) (l' ++ [b]) := by
  induction h with
  | nil => exact .cons one .nil
  | cons h _ ih => exact .cons h ih

/-- The member that a piece of work loads. -/
def Place.member (spot : Place) : PeQueue.Job → Option PeQueue.Member
  | .member m _ => some m
  | .file i => spot.whole i
  | .library _ => none

/-- The fallbacks that Bald has noted, and no exports for the next round. -/
structure Noted (key : Nat → List Nat) (declared : List (Slice Std.U8 × (Std.Usize × Std.Usize))) (declares : List Std.Usize) (exports : List Std.Usize)
    (known : List (Nat × Nat)) : Prop where
  same : known = pairs declared
  first : ∀ id : Std.Usize, known.any (·.1 = id.val) = decide (id ∈ declares)
  spelt : ∀ x ∈ declared, x.1.val.map (·.val) = key x.2.1.val
  exports : exports = []

/-- What Bald's queue knows, as the model has it. -/
structure Shows (spot : Place) (q : Queue) (s : PeQueue.State) : Prop where
  defined : ∀ id, s.defined id = decide (bits q.selection.state.bits.val id &&& 1 ≠ 0)
  needed : ∀ id, s.needed id = decide (bits q.selection.state.bits.val id &&& 2 ≠ 0)
  provider : ∀ id, s.provider id = offers q.selection.lazy id
  settled : ∀ id, s.settled id = settledAt q.selection.lazy id
  queue : List.Forall₂ (Stands spot) s.queue q.tasks
  read : ∀ l : Std.Usize, (s.read l.val || s.barred l.val) = decide (l ∈ q.selection.read.keys)
  sound : Sound q.selection.lazy
  /-- Not an ARM64EC link. -/
  plain : ∀ id o, std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize q.selection.ec_functions id = ok o → o = none
  pulled : ∀ m, s.pulled (plainly m) = decide (m ∈ q.selection.pulled.keys)
  order : q.selection.order.val.map plainly = s.loaded.filterMap spot.member
  anti : q.selection.anti_dependencies.keys = []
  noted : Noted spot.key q.selection.declared.val q.selection.declares.keys q.selection.exports.val s.declared

/-- What setting the bit for a reference changes. -/
theorem referenced_bits {v w : List Std.U8} {id : Nat} (here : bits w id = bits v id ||| 2) (others : ∀ a, a ≠ id → bits w a = bits v a) (a : Nat) :
    decide (bits w a &&& 1 ≠ 0) = decide (bits v a &&& 1 ≠ 0) ∧ decide (bits w a &&& 2 ≠ 0) = (decide (a = id) || decide (bits v a &&& 2 ≠ 0)) := by
  by_cases e : a = id
  · subst e
    rw [here,Nat.and_or_distrib_right,Nat.and_or_distrib_right]
    refine ⟨by rw [show (2 : Nat) &&& 1 = 0 from rfl,Nat.or_zero],?_⟩
    simp
  · simp [others a e,e]

theorem reference_ok (wide : System.Platform.numBits = 64) {spot} {q r : Queue} {s : PeQueue.State} {id : Std.Usize} {u}
    (h : Queue.reference q id = ok (.Ok u,r)) (shows : Shows spot q s) : Shows spot r (s.refer id.val) := by
  rw [Queue.reference] at h
  obtain ⟨b,is,h⟩ := bind_ok.mp h
  have is := is_defined_ok is
  rw [← shows.defined] at is
  unfold PeQueue.State.refer
  split at h
  · rename_i yes
    cases same h
    rw [ite_eq_left (is ▸ yes)]
    exact shows
  rename_i no
  rw [ite_eq_right (is ▸ no)]
  obtain ⟨⟨r1,st⟩,ref,h⟩ := bind_ok.mp h
  unfold bald_archive_extract.IdState.reference at ref
  obtain ⟨⟨r2,v⟩,marked,ref⟩ := bind_ok.mp ref
  cases same ref
  cases r1 with
  | Err e =>
    exfalso
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok b2 =>
  obtain ⟨cf,go,h⟩ := bind_ok.mp h
  cases same go
  obtain ⟨here,others⟩ := mark_ok marked
  have bitsAt := referenced_bits here others
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨p,grow,h⟩ := bind_ok.mp h
  obtain ⟨spill,words,_⟩ := grow_ok grow
  have offersAt : ∀ a, offers p a = offers q.selection.lazy a := fun a => by simp only [offers,spill,words]
  have settledAt_ : ∀ a, settledAt p a = settledAt q.selection.lazy a := fun a => by simp only [settledAt,words]
  have providedAt : ∀ a, provided p a = provided q.selection.lazy a := fun a => by simp only [provided,words]
  obtain ⟨b1,set_,h⟩ := bind_ok.mp h
  have set_ : b1 = settledAt p id.val := by
    obtain ⟨w,at_,e⟩ := settled_bit set_
    simp only [settledAt,word,at_,Option.map_some,Option.getD_some,e]
  -- What the state shows once the reference is noted.
  have noted : ∀ (q' : Queue), q'.selection.state.bits = v → q'.tasks = q.tasks → q'.selection.ec_functions = q.selection.ec_functions →
      q'.selection.read = q.selection.read → q'.selection.pulled = q.selection.pulled → q'.selection.order = q.selection.order →
      q'.selection.anti_dependencies = q.selection.anti_dependencies → q'.selection.declared = q.selection.declared →
      q'.selection.declares = q.selection.declares → q'.selection.exports = q.selection.exports →
      (∀ a, offers q'.selection.lazy a = offers q.selection.lazy a) → (∀ a, settledAt q'.selection.lazy a = settledAt q.selection.lazy a) →
      (∀ a, provided q'.selection.lazy a = provided q.selection.lazy a) →
      Shows spot q' {s with needed := PeQueue.mark s.needed id.val} := fun q' e1 e2 e3 e6 e8 e9 e10 e11 e12 e13 e4 e5 e7 =>
    ⟨fun a => by rw [e1,(bitsAt a).1]; exact shows.defined a,fun a => by rw [e1,(bitsAt a).2,← shows.needed]; rfl,
      fun a => by rw [e4]; exact shows.provider a,fun a => by rw [e5]; exact shows.settled a,by rw [e2]; exact shows.queue,fun l => by rw [e6]; exact shows.read l,
      fun a => by rw [e4,e7]; exact shows.sound a,      fun a o => by rw [e3]; exact shows.plain a o,
      fun a => by rw [e8]; exact shows.pulled a,by rw [e9]; exact shows.order,by rw [e10]; exact shows.anti,by rw [e11,e12,e13]; exact shows.noted⟩
  dsimp only
  rw [shows.settled,← settledAt_,← set_]
  split at h
  · rename_i yes
    cases same h
    rw [ite_eq_left yes]
    exact noted _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl offersAt settledAt_ providedAt
  rename_i no'
  rw [ite_eq_right no']
  obtain ⟨o,look,h⟩ := bind_ok.mp h
  have look := provider_ok wide look
  rw [shows.provider,← offersAt,← look]
  cases o with
  | none =>
    obtain ⟨o1,ec,h⟩ := bind_ok.mp h
    cases shows.plain _ _ ec
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h
    exact noted _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl offersAt settledAt_ providedAt
  | some m =>
    obtain ⟨p1,settle,h⟩ := bind_ok.mp h
    obtain ⟨o1,o2⟩ := settle_offers settle
    obtain ⟨q1,fetch,h⟩ := bind_ok.mp h
    cases same h
    unfold Queue.fetch at fetch
    obtain ⟨_,_,fetch⟩ := bind_ok.mp fetch
    obtain ⟨_,push,fetch⟩ := bind_ok.mp fetch
    cases same push
    cases same fetch
    refine ⟨fun a => ?_,fun a => ?_,fun a => ?_,fun a => ?_,?_,shows.read,settle_sound settle fun a => by rw [offersAt,providedAt]; exact shows.sound a,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
    · exact (shows.defined a).trans (bitsAt a).1.symm
    · exact ((bitsAt a).2.trans (by rw [← shows.needed]; rfl)).symm
    · exact (shows.provider a).trans ((offersAt a).symm.trans (o1 a).symm)
    · show PeQueue.mark s.settled id.val a = _
      rw [o2,settledAt_,← shows.settled]; rfl
    · exact push_ shows.queue (.member m id)
#print axioms reference_ok

end PeQueueRust
