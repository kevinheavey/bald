import PeQueuePart
import CountSort

/-! What some files do to the names, listed for the workers (`bald_pe_extract_level::list`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeLevelRust
open PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open bald_pe_extract_level (What Job Turn)
open PeLevel (Act)

/-- Something that happens to a name, before it has a place. -/
abbrev Raw := Nat × Act

/-- What happens, with the places after `n` of a job. -/
def placed (job n : Nat) (raws : List Raw) : List PeLevel.Event := (raws.zipIdx (n+1)).map fun x => ⟨(job,x.2),x.1.1,x.1.2⟩

theorem placed_append (job n : Nat) (a b : List Raw) : placed job n (a ++ b) = placed job n a ++ placed job (n+a.length) b := by
  simp [placed,List.zipIdx_append]; congr 2; omega

/-- What is listed: nothing that cannot matter. -/
def keep (known : Nat → Bool) (e : PeLevel.Event) : Bool := decide (e.act = .load) || (decide (e.act ≠ .done) && !known e.id)

/-- What was listed so far, as long as all numbers are short. -/
structure Noted' (known : Nat → Bool) (raws : List Raw) (at_ last : Std.Usize) (events : List bald_pe_extract_level.Event) : Prop where
  count : at_.val = min Std.Usize.max raws.length
  last : ∀ r ∈ raws, r.1 ≤ last.val
  events : raws.length < 2^32 → (∀ r ∈ raws, r.1 < 2^32) → ∀ job, events.map (eventOf job) = (placed job 0 raws).filter (keep known)

deriving instance DecidableEq for bald_pe_extract_level.What

theorem what_eq (a b : What) : bald_pe_extract_level.What.Insts.CoreCmpPartialEqWhat.eq a b = ok (decide (a = b)) := by
  unfold bald_pe_extract_level.What.Insts.CoreCmpPartialEqWhat.eq
  cases a <;> cases b <;> simp [Discriminant.read_discriminant,bald_pe_extract_level.What.read_discriminant]

theorem short32 {x : Std.Usize} (h : x.val < 2^32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)

theorem cast_long (wide : System.Platform.numBits = 64) (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt ?_
  have : x.val < 2^32 := by simpa using x.hBounds
  simp only [UScalarTy.numBits,wide]; omega

theorem saturates (x y : Std.Usize) : (core.num.Usize.saturating_add x y).val = min Std.Usize.max (x.val + y.val) := by
  change (BitVec.ofNat _ (min (UScalar.max .Usize) (x.val + y.val))).toNat = _
  rw [BitVec.toNat_ofNat]
  have : UScalar.max .Usize = Std.Usize.max := by scalar_tac
  rw [this]
  refine Nat.mod_eq_of_lt ?_
  have : Std.Usize.max < 2^UScalarTy.Usize.numBits := by simp [Std.Usize.max,Std.Usize.numBits]
  omega

theorem larger (x y : Std.Usize) : (core.cmp.impls.OrdUsize.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdUsize.max
  split <;> scalar_tac

/-- **`List::note`** -/
theorem note_ok {l l' : bald_pe_extract_level.List} {id : Std.Usize} {what : What} (h : bald_pe_extract_level.List.note l id what = ok l')
    {known : Nat → Bool} (is : ∀ id, known id = decide (bits l.state.bits.val id &&& 1 ≠ 0)) {raws : _root_.List Raw}
    (sofar : Noted' known raws l.at l.last l.events.val) :
    l'.state = l.state ∧ Noted' known (raws ++ [(id.val,actOf what)]) l'.at l'.last l'.events.val := by
  unfold bald_pe_extract_level.List.note at h
  obtain ⟨n,sat,h⟩ := bind_ok.mp h
  obtain ⟨m,top,h⟩ := bind_ok.mp h
  have n_ : n.val = min Std.Usize.max (raws ++ [(id.val,actOf what)]).length := by
    cases same sat
    have one := saturates l.at 1#usize
    rw [one,sofar.count]
    simp only [List.length_append,List.length_singleton]
    rw [show (1#usize : Std.Usize).val = 1 from rfl]
    omega
  have m_ : ∀ r ∈ raws ++ [(id.val,actOf what)], r.1 ≤ m.val := by
    have : m.val = max l.last.val id.val := by
      cases same top
      exact larger ..
    intro r at_
    rcases List.mem_append.mp at_ with a | a
    · have := sofar.last r a; omega
    · simp at a; subst a; dsimp only; omega
  have pushed : ∀ {v : alloc.vec.Vec bald_pe_extract_level.Event}, alloc.vec.Vec.push l.events ⟨UScalar.cast .U32 id,UScalar.cast .U32 n,what⟩ = ok v →
      keep known ⟨(0,0),id.val,actOf what⟩ = true → Noted' known (raws ++ [(id.val,actOf what)]) n m v.val := by
    intro v push yes
    refine ⟨n_,m_,fun few small job => ?_⟩
    have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
    have few' : (raws ++ [(id.val,actOf what)]).length = raws.length + 1 := by simp
    rw [PartialLoop.pushed _ push,List.map_append,sofar.events (by omega) (fun r m => small r (List.mem_append_left _ m)) job,placed_append,
      List.filter_append]
    congr 1
    have a := short32 (small (id.val,actOf what) (by simp))
    have b : (UScalar.cast .U32 n).val = raws.length + 1 := by rw [short32 (by omega)]; omega
    simp only [List.map_cons,List.map_nil,eventOf,a,b,placed,List.zipIdx_cons,List.zipIdx_nil,Nat.zero_add]
    rw [List.filter_cons_of_pos]
    · rfl
    · simpa [keep] using yes
  have left_out : keep known ⟨(0,0),id.val,actOf what⟩ = false → Noted' known (raws ++ [(id.val,actOf what)]) n m l.events.val := by
    intro no
    refine ⟨n_,m_,fun few small job => ?_⟩
    have few' : (raws ++ [(id.val,actOf what)]).length = raws.length + 1 := by simp
    rw [sofar.events (by omega) (fun r m => small r (List.mem_append_left _ m)) job,placed_append,List.filter_append]
    simp only [placed,List.zipIdx_cons,List.zipIdx_nil,Nat.zero_add,List.map_cons,List.map_nil]
    rw [List.filter_cons_of_neg]
    · simp
    · simpa [keep] using no
  obtain ⟨b,load,h⟩ := bind_ok.mp h
  rw [what_eq] at load
  cases same load
  split at h
  · rename_i yes
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    obtain ⟨v,push,h⟩ := bind_ok.mp h
    cases same h
    have yes : what = .Load := by simpa using yes
    subst yes
    exact ⟨rfl,pushed push rfl⟩
  · rename_i no
    have no : what ≠ .Load := by simpa using no
    obtain ⟨b1,end_,h⟩ := bind_ok.mp h
    have end_ : b1 = decide (what ≠ .End) := by
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at end_
      obtain ⟨_,c,end_⟩ := bind_ok.mp end_
      cases same ((what_eq _ _).symm.trans c)
      cases same end_
      simp
    subst end_
    split at h
    · rename_i go
      have go : what ≠ .End := by simpa using go
      obtain ⟨b2,def_,h⟩ := bind_ok.mp h
      have def_ := is_defined_ok def_
      rw [← is] at def_
      split at h
      · rename_i yes
        cases same h
        exact ⟨rfl,left_out (by cases what <;> simp_all [keep,actOf])⟩
      · rename_i not_
        obtain ⟨_,c,h⟩ := bind_ok.mp h
        cases same c
        obtain ⟨_,c,h⟩ := bind_ok.mp h
        cases same c
        obtain ⟨v,push,h⟩ := bind_ok.mp h
        cases same h
        exact ⟨rfl,pushed push (by cases what <;> simp_all [keep,actOf])⟩
    · rename_i last
      have last : what = .End := by simpa using last
      cases same h
      subst last
      exact ⟨rfl,left_out rfl⟩

/-- The names of a list of Bald's. -/
def namesOf : bald_pe_extract_level.Names → List Nat
  | .All ids => ids.val.map (·.val)
  | .New ids => ids.val.map (·.val)

/-- **`List::names`** -/
theorem names_ok (wide : System.Platform.numBits = 64) {l l' : bald_pe_extract_level.List} {ids : bald_pe_extract_level.Names} {what : What}
    (h : bald_pe_extract_level.List.names l ids what = ok l') {known : Nat → Bool} (is : ∀ id, known id = decide (bits l.state.bits.val id &&& 1 ≠ 0)) {raws : List Raw}
    (sofar : Noted' known raws l.at l.last l.events.val) :
    l'.state = l.state ∧ Noted' known (raws ++ (namesOf ids).map fun id => (id,actOf what)) l'.at l'.last l'.events.val := by
  unfold bald_pe_extract_level.List.names at h
  cases ids with
  | All ids =>
    dsimp only at h
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    obtain ⟨⟨t,v,n,m⟩,ran,h⟩ := bind_ok.mp h
    cases same h
    unfold bald_pe_extract_level.List.names_loop0 at ran
    have := ForLoops.over (rem := ForLoops.left)
      (inv := fun seen x => x.1 = l.state ∧ Noted' known (raws ++ seen.map fun id : Std.Usize => (id.val,actOf what)) x.2.2.1 x.2.2.2 x.2.1.val)
      (post := fun y => y.1 = l.state ∧ Noted' known (raws ++ ids.val.map fun id : Std.Usize => (id.val,actOf what)) y.2.2.1 y.2.2.2 y.2.1.val)
      ran ⟨rfl,by simpa using sofar⟩ ?_
    · simpa [namesOf,Function.comp_def] using this
    rintro seen jt ⟨st,w,a,b⟩ r cut ⟨rfl,here⟩ run
    unfold bald_pe_extract_level.List.names_loop0.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads _ _ _ next
    cases o with
    | none =>
      cases same run
      exact ⟨next,fun x => by simpa [ForLoops.left] using x⟩
    | some id =>
      obtain ⟨l2,note,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨st,n⟩ := note_ok note is here
      exact ⟨id,next,st,by simpa using n⟩
  | New ids =>
    dsimp only at h
    obtain ⟨_,c,h⟩ := bind_ok.mp h
    cases same c
    obtain ⟨⟨t,v,n,m⟩,ran,h⟩ := bind_ok.mp h
    cases same h
    unfold bald_pe_extract_level.List.names_loop1 at ran
    have := ForLoops.over (rem := ForLoops.left)
      (inv := fun seen x => x.1 = l.state ∧ Noted' known (raws ++ seen.map fun id : Std.U32 => (id.val,actOf what)) x.2.2.1 x.2.2.2 x.2.1.val)
      (post := fun y => y.1 = l.state ∧ Noted' known (raws ++ ids.val.map fun id : Std.U32 => (id.val,actOf what)) y.2.2.1 y.2.2.2 y.2.1.val)
      ran ⟨rfl,by simpa using sofar⟩ ?_
    · simpa [namesOf,Function.comp_def] using this
    rintro seen jt ⟨st,w,a,b⟩ r cut ⟨rfl,here⟩ run
    unfold bald_pe_extract_level.List.names_loop1.body at run
    obtain ⟨⟨o,it'⟩,next,run⟩ := bind_ok.mp run
    have next := ForLoops.reads _ _ _ next
    cases o with
    | none =>
      cases same run
      exact ⟨next,fun x => by simpa [ForLoops.left] using x⟩
    | some id =>
      obtain ⟨_,c,run⟩ := bind_ok.mp run
      cases same c
      obtain ⟨l2,note,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨st,n⟩ := note_ok note is here
      rw [cast_long wide] at n
      exact ⟨id,next,st,by simpa using n⟩

/-- What a file does to the names. -/
def doesOf (t : Turn) : List Raw :=
  ((namesOf t.defined ++ t.weak.val.map (·.val)).map fun id => (id,Act.define)) ++ (namesOf t.undefined).map fun id => (id,Act.refer)

/-- What is listed for a file. The last of it changes nothing. -/
def Turned (t : Turn) (raws : List Raw) : Prop :=
  ∃ front last, raws = front ++ doesOf t ++ [last] ∧ (∀ x ∈ front, x.2 = .load) ∧ (last.2 = .claim ∨ last.2 = .done)

/-- **`List::turn`** -/
theorem turn_ok (wide : System.Platform.numBits = 64) {l l' : bald_pe_extract_level.List} {t : Turn} {line : Slice Bool}
    (h : bald_pe_extract_level.List.turn l t line = ok l') {known : Nat → Bool} (is : ∀ id, known id = decide (bits l.state.bits.val id &&& 1 ≠ 0)) {raws : List Raw}
    (sofar : Noted' known raws l.at l.last l.events.val) :
    l'.state = l.state ∧ ∃ mine, Turned t mine ∧ Noted' known (raws ++ mine) l'.at l'.last l'.events.val := by
  unfold bald_pe_extract_level.List.turn at h
  obtain ⟨⟨st,v,a,m⟩,begun,h⟩ := bind_ok.mp h
  have : st = l.state ∧ ∃ front, (∀ x ∈ front, x.2 = Act.load) ∧ Noted' known (raws ++ front) a m v.val := by
    split at begun
    · cases same begun
      exact ⟨rfl,[],by simp,by simpa using sofar⟩
    · obtain ⟨_,_,begun⟩ := bind_ok.mp begun
      obtain ⟨b,_,begun⟩ := bind_ok.mp begun
      split at begun
      · obtain ⟨l1,note,begun⟩ := bind_ok.mp begun
        cases same begun
        obtain ⟨st,n⟩ := note_ok note is sofar
        exact ⟨st,_,by simp [actOf],n⟩
      · cases same begun
        exact ⟨rfl,[],by simp,by simpa using sofar⟩
  obtain ⟨rfl,front,loads,n0⟩ := this
  obtain ⟨l1,one,h⟩ := bind_ok.mp h
  obtain ⟨s1,n1⟩ := names_ok wide one is n0
  obtain ⟨l2,two,h⟩ := bind_ok.mp h
  obtain ⟨s2,n2⟩ := names_ok wide two (by rw [s1]; exact is) n1
  obtain ⟨l3,three,h⟩ := bind_ok.mp h
  obtain ⟨s3,n3⟩ := names_ok wide three (by rw [s2,s1]; exact is) n2
  have all : ∀ {id : Std.Usize} {what : What}, bald_pe_extract_level.List.note l3 id what = ok l' → actOf what = .claim ∨ actOf what = .done →
      l'.state = l.state ∧ ∃ mine, Turned t mine ∧ Noted' known (raws ++ mine) l'.at l'.last l'.events.val := by
    intro id what note kind
    obtain ⟨s4,n4⟩ := note_ok note (by rw [s3,s2,s1]; exact is) n3
    refine ⟨by rw [s4,s3,s2,s1],_,⟨front,(id.val,actOf what),rfl,loads,kind⟩,?_⟩
    simpa [doesOf,actOf,namesOf,List.append_assoc] using n4
  split at h
  · exact all h (.inr rfl)
  · exact all h (.inl rfl)

/-- What is listed for files one after another, and how much after each. What is between changes nothing. -/
inductive Listed : List Turn → List Raw → List Nat → Prop
  | nil : Listed [] [] []
  | snoc {ts raws ends t gap mine} (before : Listed ts raws ends) (idle : ∀ x ∈ gap, x.2 = Act.claim) (does_ : Turned t mine) :
      Listed (ts ++ [t]) (raws ++ gap ++ mine) (ends ++ [(raws ++ gap ++ mine).length])

end PeLevelRust
