import DynLtoMir

/-! Resolution for a single lookup key. An occurrence has its own ordinal
even when several definitions share the same canonical spelling. -/
namespace Relr.Dynamic.Lto

structure Place where
  index : Nat
  extracted : Nat := 0
  deriving Repr, DecidableEq

def Place.before (a b : Place) : Bool :=
  if a.extracted != 0 && b.extracted != 0 then a.extracted < b.extracted
  else a.index < b.index

structure Candidate where
  id : Nat
  place : Place
  probe : Bool
  rank : Nat
  size : Nat
  deriving Repr, DecidableEq

def prefer (a b : Candidate) : Bool :=
  if a.probe != b.probe then !a.probe
  else a.rank > b.rank || (a.rank == 2 && b.rank == 2 && a.size > b.size) ||
    (a.rank == b.rank && (a.rank != 2 || a.size == b.size) && (a.place.before b.place))

def step (a b : Candidate) := if prefer b a then b else a

def AtLeast (a b : Candidate) : Prop :=
  (a.probe = false ∧ b.probe = true) ∨
  (a.probe = b.probe ∧ (a.rank > b.rank ∨ (a.rank = b.rank ∧ (b.rank = 2 → a.size ≥ b.size))))

theorem reflexive (a : Candidate) : AtLeast a a := by simp [AtLeast]

theorem trans {a b c : Candidate} (ab : AtLeast a b) (bc : AtLeast b c) : AtLeast a c := by
  rcases ab with h|⟨p,r⟩ <;> rcases bc with k|⟨q,s⟩
  · simp_all
  · exact .inl ⟨h.1,q.symm.trans h.2⟩
  · exact .inl ⟨p.trans k.1,k.2⟩
  · exact .inr ⟨p.trans q,by omega⟩

theorem pair (a b : Candidate) : AtLeast (step a b) a ∧ AtLeast (step a b) b := by
  unfold step
  split
  · rename_i h
    refine ⟨?_,reflexive b⟩
    cases x : a.probe <;> cases y : b.probe <;>
      simp [prefer,AtLeast,x,y] at h ⊢ <;> omega
  · rename_i h
    refine ⟨reflexive a,?_⟩
    cases x : a.probe <;> cases y : b.probe <;>
      simp [prefer,AtLeast,x,y] at h ⊢ <;> omega

theorem strongest (a : Candidate) (xs : List Candidate) :
    let w := xs.foldl step a
    w ∈ a :: xs ∧ ∀ b ∈ a :: xs, AtLeast w b := by
  induction xs generalizing a with
  | nil => simp [reflexive]
  | cons b xs ih =>
    obtain ⟨mem,all⟩ := ih (step a b)
    have h := all _ (List.mem_cons_self)
    simp only [List.foldl_cons,List.mem_cons] at mem ⊢
    constructor
    · rcases mem with eq|tail
      · rw [eq]
        unfold step
        split <;> simp
      · exact .inr (.inr tail)
    · rintro c (rfl|rfl|hc)
      · exact trans h (pair ..).1
      · exact trans h (pair ..).2
      · exact all _ (List.mem_cons_of_mem _ hc)

theorem loaded (a : Candidate) (xs : List Candidate)
    (ha : ∃ b ∈ a::xs, b.probe = false) : (xs.foldl step a).probe = false := by
  obtain ⟨b,hb,eq⟩ := ha
  rcases (strongest a xs).2 b hb with h|h
  · exact h.1
  · exact h.1.trans eq

theorem tie (a b : Candidate) (p : a.probe = b.probe) (r : a.rank = b.rank)
    (s : a.rank = 2 → a.size = b.size) :
    step a b = if b.place.before a.place then b else a := by
  unfold step prefer
  by_cases e : a.rank = 2
  · simp [← p,← r,e,s e]
  · simp [← p,← r,e]

inductive Winner where
  | regular | shared | ir (id : Nat)
  deriving Repr, DecidableEq

structure Native where
  definition : Option (Nat × Place) := none
  localSymbol : Bool := false
  redefined : Bool := false
  dynamicCommon : Bool := false
  commonWinner : Option Winner := none
  uniqueWinner : Option Winner := none
  deriving Repr, DecidableEq

def regularWins (w : Candidate) (n : Native) :=
  n.definition.any fun (k,pos) =>
    w.probe || if k != w.rank || w.rank == 2 then k > w.rank else pos.before w.place

/-- For keys that passed duplicate diagnostics. Dedicated COMMON and
GNU unique histories supply an answer when present. -/
def settle (lld : Bool) (n : Native) (w : Candidate) : Option Winner :=
  if n.redefined then some .regular
  else n.commonWinner.orElse fun _ => n.uniqueWinner.orElse fun _ =>
    if regularWins w n then some .regular
    else if !lld && w.rank == 2 && !n.localSymbol && n.dynamicCommon then some .shared
    else if w.probe then none else some (.ir w.id)

def winner (lld : Bool) (n : Native) : List Candidate → Option Winner
  | [] => none
  | a::xs => settle lld n (xs.foldl step a)

theorem scriptWins (lld : Bool) (n : Native) (h : n.redefined) (w : Candidate) :
    settle lld n w = some .regular := by simp [settle,h]

theorem noProbe (lld : Bool) (n : Native) (w : Candidate)
    (c : n.commonWinner = none) (u : n.uniqueWinner = none) (h : w.probe) (id : Nat) :
    settle lld n w ≠ some (.ir id) := by
  simp [settle,c,u,h,Option.orElse]
  repeat' first | contradiction | split | simp

structure Facts where
  lld : Bool := false
  lost : Bool := false
  gcc : Bool := false
  probe : Bool := false
  foreign : Bool := false
  different : Bool := false
  versioned : Bool := false
  excluded : Bool := false
  owner : Option Bool := none
  visibility : Nat := 0
  scripted : Bool := true
  preserve : Bool := false
  exportAll : Bool := false
  listed : Bool := false
  nativeRef : Bool := false
  sharedLater : Bool := false
  native : Bool := false
  dynamic : Bool := false
  rawDynamic : Bool := false
  changed : Bool := false
  rawChanged : Bool := false
  absolute : Bool := false
  deriving Repr, DecidableEq

def visible (f : Facts) (k : Nat) :=
  Mir.exportable (Mir.exclude f.lld (k == 4) (f.owner.getD f.excluded) f.excluded)
    (Mir.hidden f.visibility) f.scripted

def prevail (f : Facts) (v : Bool) :=
  let rest := Mir.exports f.lld f.preserve v f.rawDynamic f.exportAll f.listed
  Mir.prevail rest f.lld f.preserve f.nativeRef v f.sharedLater f.native f.dynamic f.listed

def tag : Option Winner → Nat
  | some .regular => 0
  | some .shared => 1
  | some (.ir _) => 2
  | none => 0

def refResult (f : Facts) (w : Option Winner) (k : Nat) :=
  Mir.routeRef w.isSome.toNat (tag w) (Mir.noRef (k == 2) f.changed f.native f.dynamic) (Mir.irRef f.foreign)

def defResult (f : Facts) (w : Option Winner) (id k : Nat) :=
  let ir := Mir.irDef (prevail f (visible f k))
    (Mir.otherIR f.foreign f.lld (k == 4) f.different f.versioned) (w == some (.ir id))
  Mir.routeDef w.isSome.toNat (tag w) (Mir.noDef f.probe f.gcc f.dynamic) ir (Mir.nativeDef f.gcc)

def answer (f : Facts) (w : Option Winner) (id k : Nat) :=
  let loss := Mir.lost (Mir.defined k) f.lost
  let script := Mir.script (Mir.overrideRef (Mir.reference k) f.rawChanged f.absolute) f.lld
  if loss != 0 then loss else if script != 0 then script else
    Mir.route k (defResult f w id k) (refResult f w k)

def regularRoot (f : Facts) (v : Bool) :=
  (f.preserve && f.lld) || f.nativeRef || (!f.lld && v && f.sharedLater) || f.native ||
    (f.lld && v && (f.dynamic || f.listed))

def exportRoot (f : Facts) (v : Bool) :=
  (!f.lld && f.preserve) || (v && (f.rawDynamic || f.exportAll || (!f.lld && f.listed)))

private theorem regularEq (rest : Nat) (l p r v s n d x : Bool) :
    Mir.prevail rest l p r v s n d x =
      if (p && l) || r || (!l && v && s) || n || (l && v && (d || x)) then 2 else rest := by
  cases l <;> cases p <;> cases r <;> cases v <;> cases s <;> cases n <;> cases d <;> cases x <;> rfl

private theorem exportEq (l p v d e x : Bool) :
    Mir.exports l p v d e x =
      if (!l && p) || (v && (d || e || (!l && x))) then 9 else 3 := by
  revert l p v d e x
  decide

theorem preservation (f : Facts) (v : Bool) :
    prevail f v = if regularRoot f v then 2 else if exportRoot f v then 9 else 3 := by
  rw [prevail,regularEq,exportEq]
  rfl

theorem reference (f : Facts) (w : Option Winner) (k : Nat) :
    refResult f w k = match w with
      | some .regular => 7
      | some .shared => 8
      | some (.ir _) => if f.foreign then 7 else 6
      | none => if (k == 2 && f.changed) || f.native then 7 else if f.dynamic then 8 else 1 := by
  cases w with
  | none => cases s : k == 2 <;> cases h : f.changed <;> cases i : f.native <;> simp [refResult,Mir.noRef,s,h,i] <;> rfl
  | some w => cases w <;> rfl

theorem definition (f : Facts) (w : Option Winner) (id k : Nat) :
    defResult f w id k = match w with
      | some .regular => if f.gcc then 7 else 4
      | some .shared => 8
      | some (.ir i) =>
        if i == id then prevail f (visible f k)
        else if f.foreign then 4
        else if !f.lld && k == 4 && f.different && f.versioned then 6 else 5
      | none => if f.probe && (!f.gcc || f.dynamic) then 4 else if f.gcc then 1 else 5 := by
  cases w with
  | none =>
    change Mir.noDef f.probe f.gcc f.dynamic = _
    cases f.probe <;> cases f.gcc <;> cases f.dynamic <;> rfl
  | some w =>
    cases w with
    | regular => rfl
    | shared => rfl
    | ir i =>
      have e : (some (Winner.ir i) == some (.ir id)) = (i == id) := by apply Bool.eq_iff_iff.mpr; simp
      unfold defResult
      rw [e]
      dsimp only
      simp only [Mir.routeDef,Mir.winner,tag,Mir.irDef,Option.isSome, Bool.toNat]
      by_cases same : i = id
      · simp [same]
      · have other (a b c d e : Bool) : Mir.otherIR a b c d e =
            if a then 4 else if !b && c && d && e then 6 else 5 := by
          revert a b c d e
          decide
        simp [same,other]

theorem dispatch (f : Facts) (w : Option Winner) (id k : Nat) :
    answer f w id k =
    if k == 0 || k == 1 || k == 4 then
      if f.lost then 4 else defResult f w id k
    else if k == 2 || k == 3 then
      if f.lld && (f.rawChanged || f.absolute) then 1 else refResult f w k
    else 1 := by
  unfold answer Mir.defined Mir.reference Mir.route Mir.lost Mir.overrideRef Mir.script
  by_cases h : k = 0
  · subst k; cases f.lost <;> cases f.lld <;> rfl
  by_cases i : k = 1
  · subst k; cases f.lost <;> cases f.lld <;> rfl
  by_cases j : k = 4
  · subst k; cases f.lost <;> cases f.lld <;> rfl
  by_cases u : k = 2
  · subst k; cases f.lld <;> cases f.rawChanged <;> cases f.absolute <;> rfl
  by_cases v : k = 3
  · subst k; cases f.lld <;> cases f.rawChanged <;> cases f.absolute <;> rfl
  cases h' : f.lld <;> simp [h,i,j,u,v,Mir.LDPR_UNDEF]

end Relr.Dynamic.Lto
