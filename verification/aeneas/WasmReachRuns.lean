import WasmReachRecords
import WasmLinkReferent

/-! Which constructors run: what `constructor::runs` answers for one that a file lists, and that this is what the claim counts (`Link.lists` and
`Link.runs`). `constructors_running` in WasmLinkerOrder asks for that. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
open WasmLink.Meaning (Selected Held Link Thing)
namespace WasmReach
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a difference.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {F K : Type} {inst : core.ops.function.Fn F Ref Ref} {resolve : F} {look : core.ops.function.Fn K Str (Option Ref)} {kept : K}
  {objects : Slice Object} {res : Ref → Ref} {find : Str → Option Ref}

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- A function of the input that stays. -/
def Stays (objs : List Object) (code : Reachable) (r : Ref) : Prop :=
  ∃ n q, ((objs[r.1.val]?).bind fun o => (o.symbols.val[r.2.val]?).bind (standing o)) = some (.item .func n) ∧ row q = (r.1.val,n) ∧ held code q

/-- Flags for data mean nothing on a function. The reader of objects owes this. -/
def Tight (objs : List Object) : Prop := ∀ o ∈ objs, ∀ s ∈ o.symbols.val, s.kind.val = 0 → ¬Loose s

omit [Calls σ] in
theorem stays_ok {code : Reachable} {r : Ref} {b} (numbered : ∀ o ∈ objects.val, Numbered o) (tight : Tight objects.val) (good : Good code)
    (run : constructor.stays objects code r = ok b) : b = true ↔ Stays objects.val code r := by
  unfold constructor.stays at run
  obtain ⟨o,ho,run⟩ := unbind run
  obtain ⟨s,hs,run⟩ := unbind run
  have ho := index_ok ho
  have hs := vec_ok hs
  have mo := List.mem_of_getElem? ho
  have ms := List.mem_of_getElem? hs
  have means : ((objects.val[r.1.val]?).bind fun o => (o.symbols.val[r.2.val]?).bind (standing o)) = standing o s := by simp [ho,hs]
  unfold Stays
  rw [means]
  split at run
  case isFalse k =>
    have k : s.kind.val ≠ 0 := by simpa [UScalar.eq_equiv] using k
    cases equal run
    constructor
    · intro h; cases h
    · rintro ⟨n,q,h,_⟩
      exfalso
      unfold standing kindOf at h
      repeat' split at h
      all_goals first | (cases h; done) | exact absurd ‹s.kind.val = 0› k
  case isTrue k =>
  have k : s.kind.val = 0 := by simpa [UScalar.eq_equiv] using k
  obtain ⟨u,hu,run⟩ := unbind run
  have hu := undefined_ok hu
  split at run
  case isTrue u =>
    cases equal run
    have u := hu.mp u
    constructor
    · intro h; cases h
    · rintro ⟨n,q,h,_⟩
      unfold standing at h
      rw [ite_eq_left (show s.flags.val &&& 0x10 ≠ 0 from u)] at h
      cases h
  case isFalse u =>
  have u : ¬Undefined s := fun x => u (hu.mpr x)
  have loose := tight o mo s ms k
  obtain ⟨i2,cast,run⟩ := unbind run
  obtain ⟨i4,minus,run⟩ := unbind run
  have le := ((numbered o mo s ms u).2 loose).1 k
  have own := own_index (imports := o.imports.val) (n := alloc.vec.Vec.len o.imports) (by simp) le cast (by first | exact .inl minus | exact .inr minus)
  have item : standing o s = some (.item .func i4.val) := by
    unfold standing
    have l1 : ¬s.flags.val &&& 0x10 ≠ 0 := u
    have l2 : ¬s.flags.val &&& 0x200 ≠ 0 := fun x => loose (.inr x)
    have l3 : ¬s.flags.val &&& 3 = 3 := fun x => loose (.inl x)
    rw [ite_eq_right l1,ite_eq_right l2,ite_eq_right l3,k]
    simp only
    congr 2
    omega
  rw [item]
  constructor
  · rintro rfl
    exact ⟨_,(r.1,i4),rfl,rfl,contains_marked good run⟩
  · rintro ⟨n,q,h,at_,marked⟩
    cases h
    have : q = (r.1,i4) := Prod.ext (UScalar.eq_of_val_eq (Prod.mk.inj at_).1) (UScalar.eq_of_val_eq (Prod.mk.inj at_).2)
    subst this
    exact contains_held good run marked

/-- The function that a listed symbol stands for, whether or not it stays. -/
def StandsFor (o : Object) (s : Symbol) (p : Ref) (res : Ref → Ref) (find : Str → Option Ref) (a : Option Ref) : Prop :=
  (Dropped o s → s.flags.val &&& 3 = 2 → a = none) ∧ (Dropped o s → s.flags.val &&& 3 ≠ 2 → a = find s.«name») ∧ (¬Dropped o s → a = some (res p))

omit [Calls σ] in
theorem runs_ok {code : Reachable} {p : Ref} {live : Bool} {a} (numbered : ∀ o ∈ objects.val, Numbered o) (tight : Tight objects.val) (good : Good code)
    (resolves : ∀ r r', inst.call resolve r = ok r' → r' = res r) (finds : ∀ n r, look.call kept n = ok r → r = find n)
    (run : constructor.runs inst look objects code p live resolve kept = ok a) :
    ∃ o s c, objects.val[p.1.val]? = some o ∧ o.symbols.val[p.2.val]? = some s ∧ StandsFor o s p res find c ∧
      ∀ r, a = some r ↔ c = some r ∧ (live = true ∨ Stays objects.val code r) := by
  unfold constructor.runs at run
  obtain ⟨o,ho,run⟩ := unbind run
  obtain ⟨s,hs,run⟩ := unbind run
  have ho := index_ok ho
  have hs := vec_ok hs
  have mo := List.mem_of_getElem? ho
  have ms := List.mem_of_getElem? hs
  refine ⟨o,s,?_⟩
  obtain ⟨d,hd,run⟩ := unbind run
  have hd := discarded_ok (numbered o mo) ms hd
  -- What becomes of the function that was found.
  have rest : ∀ {f : Ref}, (if live = true then ok (some f) else do
      let b ← constructor.stays objects code f
      if b = true then ok (some f) else ok none : Result (Option Ref)) = ok a →
      ∀ r, a = some r ↔ some f = some r ∧ (live = true ∨ Stays objects.val code r) := by
    intro f run r
    split at run
    · rename_i l
      cases equal run
      simp [l]
    · rename_i l
      obtain ⟨b,hb,run⟩ := unbind run
      have hb := stays_ok numbered tight good hb
      split at run
      · rename_i b
        cases equal run
        constructor
        · intro h; cases h; exact ⟨rfl,.inr (hb.mp b)⟩
        · exact fun h => h.1
      · rename_i b
        cases equal run
        constructor
        · intro h; cases h
        · rintro ⟨h,l' | st⟩
          · exact absurd l' l
          · cases h; exact absurd (hb.mpr st) b
  split at run
  case isTrue dropped =>
    have dropped := hd.mp dropped
    obtain ⟨b1,hb1,run⟩ := unbind run
    have hb1 := local_ok hb1
    split at run
    case isTrue l =>
      have l := hb1.mp l
      cases equal run
      exact ⟨none,ho,hs,⟨fun _ _ => rfl,fun _ n => absurd l n,fun n => absurd dropped n⟩,fun r => by simp⟩
    case isFalse l =>
      have l : s.flags.val &&& 3 ≠ 2 := fun x => l (hb1.mpr x)
      obtain ⟨o1,called,run⟩ := unbind run
      have called := finds _ _ called
      refine ⟨o1,ho,hs,⟨fun _ x => absurd x l,fun _ _ => called,fun n => absurd dropped n⟩,?_⟩
      cases o1 with
      | none =>
        simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run
        intro r
        simp [← run]
      | some f =>
        rw [show core.option.Try.branch (some f) = ok (.Continue f) from rfl] at run
        simp only [bind_ok] at run
        exact rest run
  case isFalse dropped =>
    have dropped : ¬Dropped o s := fun x => dropped (hd.mpr x)
    obtain ⟨f,called,run⟩ := unbind run
    cases resolves _ _ called
    exact ⟨some (res p),ho,hs,⟨fun x => absurd x dropped,fun x => absurd x dropped,fun _ => rfl⟩,rest run⟩

/-- **What the reader of objects and selection owe for the constructors of a link.** Constructors are functions. -/
structure Sources (objs : List Object) (res : Ref → Ref) (find : Str → Option Ref) (l : Link) (object : Nat → Nat) (made : WasmLink.Meaning.Row → Option String) : Prop where
  fits : (selected objs res object made).Fits l
  counted : l.Counted
  chosen : WasmLink.Meaning.Chosen l
  /-- Bald's symbol for a listed one is local, or dropped, where the file's is. -/
  listed : ∀ f (p : Ref) o s, row p = (object f,p.2.val) → objs[p.1.val]? = some o → o.symbols.val[p.2.val]? = some s → (∃ c ∈ o.constructors.val, c.2 = p.2) →
    ∃ t, l.symbol? (f,p.2.val) = some t ∧ t.kind = .func ∧ (s.flags.val &&& 3 = 2 ↔ WasmLink.Meaning.Symbol.isLocal t = true) ∧
      (Dropped o s → l.defines (f,p.2.val) = false) ∧ (¬Dropped o s → s.flags.val &&& 3 = 2 → l.defines (f,p.2.val) = true) ∧
      (Dropped o s → s.flags.val &&& 3 ≠ 2 → ∃ c r, l.chosen[l.options.means t.name]? = some c ∧ find s.«name» = some r ∧ r.1.val = object c.1 ∧
        (selected objs res object made).symbol (row r) = (selected objs res object made).symbol (object c.1,c.2))
  /-- The linker's own definitions are no functions of an object. -/
  own : ∀ r label n, made r = some label → (selected objs res object made).symbol r ≠ some (.item .func n)

omit [Calls σ] in
/-- The function of file `g` that the walk marked with number `j`. -/
private theorem marked_iff {m : Marks} {l : Link} {object : Nat → Nat} {made} {live : List Nat} {g j n : Nat} {o : WasmLink.ObjectFile} (file : l.files[g]? = some o)
    (own : o.own .func j = some n) : ((marksOf m).marks (selected objects.val res object made) l live).has (.func g j) ↔ ∃ q, row q = (object g,n) ∧ held m.code q := by
  constructor
  · rintro ⟨o',n',file',own',h⟩
    cases file.symm.trans file'
    cases own.symm.trans own'
    exact h
  · exact fun h => ⟨o,n,file,own,h⟩

private theorem must_ok {α : Type} {x : Option α} {m : String} {y : α} (h : WasmLink.Meaning.must x m = .ok y) : x = some y := by
  cases x <;> cases h; rfl

omit [Calls σ] in
private theorem resolves_row {objs : List Object} {object : Nat → Nat} {made} (p : Ref) : (selected objs res object made).resolve (row p) = row (res p) := by
  have small : (row p).1 < 2^System.Platform.numBits ∧ (row p).2 < 2^System.Platform.numBits := ⟨p.1.hBounds,p.2.hBounds⟩
  have back : ((⟨BitVec.ofNat _ (row p).1⟩,⟨BitVec.ofNat _ (row p).2⟩) : Ref) = p :=
    Prod.ext (UScalar.eq_of_val_eq (Nat.mod_eq_of_lt small.1)) (UScalar.eq_of_val_eq (Nat.mod_eq_of_lt small.2))
  unfold selected
  dsimp only
  rw [ite_eq_left small]
  exact congrArg (fun q => row (res q)) back

omit [Calls σ] in
/-- A symbol of Bald's that stands for a definition in file `g` is a function that stays exactly if the definition is one that the module has. -/
private theorem stays_iff {m : Marks} {l : Link} {object : Nat → Nat} {made} {live : List Nat} (fits : (selected objects.val res object made).Fits l) (counted : l.Counted)
    {r : Ref} {g i : Nat} {d : WasmLink.Symbol} (sym : l.symbol? (g,i) = some d) (defines : l.defines (g,i) = true) (kind : d.kind ≠ .section_) (at_ : r.1.val = object g)
    (same : (selected objects.val res object made).symbol (row r) = (selected objects.val res object made).symbol (object g,i)) :
    Stays objects.val m.code r ↔ ∃ j offset, d.kind = .func ∧ l.definition g d = .ok (.thing (.func g j) offset) ∧
      ((marksOf m).marks (selected objects.val res object made) l live).has (.func g j) := by
  obtain ⟨o,file,sym'⟩ := Option.bind_eq_some_iff.mp sym
  have held_ := same.trans (fits.defined g i o d file sym' kind defines)
  change ((objects.val[r.1.val]?).bind fun o => (o.symbols.val[r.2.val]?).bind (standing o)) = _ at held_
  unfold Stays
  rw [held_,at_]
  constructor
  · rintro ⟨n,q,h,hq,marked⟩
    unfold WasmLink.ObjectFile.held at h
    split at h <;> try (cases h; done)
    rename_i n1 def_
    obtain ⟨n',own,e⟩ := Option.map_eq_some_iff.mp h
    injection e with kf e
    subst e
    rw [kf] at own
    refine ⟨n1,0,kf,?_,(marked_iff file own).mpr ⟨q,hq,marked⟩⟩
    unfold WasmLink.Meaning.Link.definition
    rw [kf,def_]
  · rintro ⟨j,off,kf,h,has⟩
    obtain ⟨_,def_,_⟩ := WasmLink.Meaning.Link.definition_func h
    obtain ⟨n,own⟩ := Option.isSome_iff_exists.mp (counted g o i d j file sym' def_)
    rw [kf] at own
    obtain ⟨q,hq,marked⟩ := (marked_iff file own).mp has
    exact ⟨n,q,by simp [WasmLink.ObjectFile.held,def_,kf,own],hq,marked⟩

omit [Calls σ] in
/-- **The constructors that Bald runs are those that the claim counts.** -/
theorem runs_counted {m : Marks} {l : Link} {object : Nat → Nat} {made} (src : Sources objects.val res find l object made) {live : List Nat} {f : Nat} {p : Ref}
    (file : row p = (object f,p.2.val)) (lists : ∀ o, objects.val[p.1.val]? = some o → ∃ c ∈ o.constructors.val, c.2 = p.2)
    {b : Bool} (alive : b = live.contains f) {a} (numbered : ∀ o ∈ objects.val, Numbered o) (tight : Tight objects.val) (good : Good m.code)
    (resolves : ∀ r r', inst.call resolve r = ok r' → r' = res r) (finds : ∀ n r, look.call kept n = ok r → r = find n)
    (run : constructor.runs inst look objects m.code p b resolve kept = ok a) :
    a.isSome = (l.lists (f,p.2.val) && l.runs live ((marksOf m).marks (selected objects.val res object made) l live).holds (f,p.2.val)) := by
  obtain ⟨o,s,c,ho,hs,listed,answer⟩ := runs_ok numbered tight good resolves finds run
  obtain ⟨t,sym,func,local_,gone,there,group⟩ := src.listed f p o s file ho hs (lists o ho)
  let x := selected objects.val res object made
  -- Where the symbol leads, and what the claim says that it means.
  -- By the name of a definition that the link chose.
  have by_name : ∀ {c' : WasmLink.Meaning.Row} {r : Ref}, WasmLink.Meaning.Symbol.isLocal t = false → l.chosen[l.options.means t.name]? = some c' →
      r.1.val = object c'.1 → x.symbol (row r) = x.symbol (object c'.1,c'.2) →
      (Stays objects.val m.code r ↔ ∃ g j offset, l.referent f p.2.val = .ok (.thing (.func g j) offset) ∧ ((marksOf m).marks x l live).has (.func g j)) := by
    intro c' r shared chosen at_ same
    have offered := src.chosen.offered _ _ chosen
    unfold WasmLink.Meaning.Link.offers at offered
    obtain ⟨d,sd⟩ : ∃ d, l.symbol? c' = some d := by
      cases h : l.symbol? c' with
      | none => simp [h] at offered
      | some d => exact ⟨d,rfl⟩
    simp only [sd,Option.any_some,Bool.and_eq_true,bne_iff_ne,ne_eq] at offered
    rw [stays_iff (live := live) src.fits src.counted sd offered.1 offered.2.2 at_ same]
    constructor
    · rintro ⟨j,off,kf,h,has⟩
      exact ⟨c'.1,j,off,(WasmLink.Meaning.Link.referent_chosen sym shared chosen sd).mpr ⟨kf.trans func.symm,h⟩,has⟩
    · rintro ⟨g,j,off,h,has⟩
      obtain ⟨_,h⟩ := (WasmLink.Meaning.Link.referent_chosen sym shared chosen sd).mp h
      obtain ⟨kf,_,rfl⟩ := WasmLink.Meaning.Link.definition_func h
      exact ⟨j,off,kf,h,has⟩
  have means : ∀ r, c = some r → (Stays objects.val m.code r ↔ ∃ g j offset, l.referent f p.2.val = .ok (.thing (.func g j) offset) ∧
      ((marksOf m).marks x l live).has (.func g j)) := by
    intro r is
    by_cases d : Dropped o s
    · by_cases l' : s.flags.val &&& 3 = 2
      · rw [listed.1 d l'] at is; cases is
      · obtain ⟨c',r',chosen,h,at_,same⟩ := group d l'
        have : r' = r := by rw [listed.2.1 d l',h] at is; exact Option.some.inj is
        subst this
        exact by_name (by simpa using mt local_.mpr l') chosen at_ same
    · have : res p = r := by rw [listed.2.2 d] at is; exact Option.some.inj is
      subst this
      have to_ : x.to f p.2.val = row (res p) := by
        show x.resolve (object f,p.2.val) = _
        rw [← file]
        exact resolves_row p
      have kind : t.kind ≠ .section_ := by rw [func]; nofun
      by_cases l' : WasmLink.Meaning.Symbol.isLocal t = true
      · have defines := there d (local_.mpr l')
        have self := src.fits.own f p.2.val t sym kind l'
        change x.to f p.2.val = _ at self
        rw [to_] at self
        rw [stays_iff (live := live) src.fits src.counted sym defines kind (Prod.mk.inj self).1 (congrArg x.symbol self)]
        constructor
        · rintro ⟨j,off,_,h,has⟩
          exact ⟨f,j,off,(WasmLink.Meaning.Link.referent_own sym l').mpr ⟨defines,h⟩,has⟩
        · rintro ⟨g,j,off,h,has⟩
          obtain ⟨_,h⟩ := (WasmLink.Meaning.Link.referent_own sym l').mp h
          obtain ⟨_,_,rfl⟩ := WasmLink.Meaning.Link.definition_func h
          exact ⟨j,off,func,h,has⟩
      · have shared : WasmLink.Meaning.Symbol.isLocal t = false := by simpa using l'
        cases chosen : l.chosen[l.options.means t.name]? with
        | some c' =>
          obtain ⟨at_,same,_⟩ := src.fits.chosen f p.2.val t c' sym kind shared chosen
          change (x.to f p.2.val).1 = _ at at_
          change x.symbol (x.to f p.2.val) = _ at same
          rw [to_] at at_ same
          exact by_name shared chosen at_ same
        | none =>
          have rest := src.fits.rest f p.2.val t sym kind shared chosen
          change x.symbol (x.to f p.2.val) = _ ∧ x.made (x.to f p.2.val) = _ ∨ x.made (x.to f p.2.val) = _ ∧ _ at rest
          rw [to_] at rest
          constructor
          · rintro ⟨n,_,h,_⟩
            change x.symbol (row (res p)) = _ at h
            rcases rest with ⟨e,_⟩ | ⟨e,_⟩
            · rw [e] at h; cases h
            · exact absurd h (src.own _ _ n e)
          · rintro ⟨g,j,off,h,_⟩
            exact absurd (WasmLink.Meaning.Link.referent_nowhere sym shared chosen h) (by simp [Thing.file?])
  have found : c.isSome = l.lists (f,p.2.val) := by
    unfold WasmLink.Meaning.Link.lists
    rw [sym]
    by_cases d : Dropped o s
    · by_cases l' : s.flags.val &&& 3 = 2
      · rw [listed.1 d l',gone d]
        simp [local_.mp l']
      · obtain ⟨_,r,_,h,_⟩ := group d l'
        rw [listed.2.1 d l',h]
        have : WasmLink.Meaning.Symbol.isLocal t = false := by simpa using mt local_.mpr l'
        simp [this]
    · rw [listed.2.2 d]
      by_cases l' : s.flags.val &&& 3 = 2
      · simp [there d l']
      · have : WasmLink.Meaning.Symbol.isLocal t = false := by simpa using mt local_.mpr l'
        simp [this]
  rw [← found]
  cases c with
  | none =>
    cases a with
    | none => rfl
    | some r => have := (answer r).mp rfl; simp at this
  | some r =>
    have : a.isSome = true ↔ b = true ∨ Stays objects.val m.code r := by
      constructor
      · intro h
        obtain ⟨r',e⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨same,h⟩ := (answer r').mp e
        cases same
        exact h
      · intro h; rw [(answer r).mpr ⟨rfl,h⟩]; rfl
    rw [Bool.eq_iff_iff,this,means r rfl,alive]
    unfold WasmLink.Meaning.Link.runs
    simp only [Option.isSome_some,Bool.true_and,Bool.or_eq_true]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨g,j,off,ref,h⟩
      rw [ref]
      simpa [WasmLink.Meaning.Marks.holds] using h
    · intro h
      split at h
      · rename_i g j off ref
        exact ⟨g,j,off,ref,by simpa [WasmLink.Meaning.Marks.holds] using h⟩
      · cases h

#print axioms runs_ok
#print axioms runs_counted

end WasmReach
