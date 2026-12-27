import DriverOnepassRouteMir

/-! Run python3 verification/driver_onepass_route.py. Normal MIR projection
of prepare_loaded through the selector. In particular .eligible means
stopping at eligible, not that a one-pass selection succeeded. -/
namespace DriverOnepassRoute
variable {A E S : Type}

theorem eager (o : A) :
    extractionView (.eager o) = .object o ∧ isLazy (.eager o) = false ∧
    lazyBytes (.eager o) = 0 := by
  exact ⟨rfl,rfl,rfl⟩

theorem noLazy (os : List A) :
    (os.map LoadedFile.eager).any isLazy = false ∧
    ((os.map LoadedFile.eager).map lazyBytes).sum = 0 := by
  induction os with
  | nil => exact ⟨rfl,rfl⟩
  | cons o os ih =>
    simp only [List.map_cons,List.any_cons,List.sum_cons,(eager o).2.1,(eager o).2.2,
      ih.1,ih.2,Bool.false_or,Nat.zero_add]
    exact ⟨trivial,trivial⟩

/-- Both exits return Option::None. Only simple=true calls Iterator::any. -/
theorem bypass (os : List A) (simple : Bool) :
    select (os.map LoadedFile.eager) simple = if simple then .scanned else .skipped := by
  simp [select,(noLazy os).1]

/-- The closure passes the same object slice and updated Roots, takes
the mutable reporting slot exactly once and preserves any glob boundary. -/
theorem operands (par storage : A) (os : List A) (roots : Roots A) (pre : Option A)
    (merge gc : Bool) (analyze : A) (why : Option A) (globs : Globs) :
    let simple := why.isNone && globs.isNone
    selector par storage (os.map LoadedFile.eager) roots pre merge gc analyze why globs =
      .engine simple (if simple then .scanned else .skipped)
        ⟨par,storage,os.map LoadedFile.eager,roots,pre,
          if merge || gc then some analyze else none,why,none,globs⟩ none := by
  dsimp only [selector]
  rw [bypass]
  cases merge <;> cases why <;> cases globs <;> rfl

/-- Either representation of an ordinary object. Origin bit 31 is the
native-name flag, independent of archive membership. -/
def Ordinary (w : UInt32) := w = 0 ∨ w = 0x80000000

theorem noReuse (word : A → UInt32) (os : List A)
    (ordinary : ∀ o ∈ os, Ordinary (word o)) :
    opensSession word (os.map LoadedFile.eager) = false := by
  have all : (os.map LoadedFile.eager).all (regular word) = true := by
    apply List.all_eq_true.mpr
    intro f mem
    obtain ⟨o,m,rfl⟩ := List.mem_map.mp mem
    have zero : archiveNameLen word (.eager o) = 0 := by
      dsimp only [archiveNameLen]
      rcases ordinary o m with h | h <;> rw [h] <;> rfl
    rw [regular,ite_eq_left zero]
    rfl
  simp [opensSession,all]

/-- The GNU operand expected by select_live_inputs. Only the undefined
slice gains the extraction-only names. The forced slice stays unchanged. -/
def gnuInputs (par storage : A) (os : List A) (o : Options A) (why : Option A) : Inputs A :=
  ⟨par,storage,os.map LoadedFile.eager,
    ⟨o.excludedLibraries,o.expressions,o.undefined ++ o.extractOnly,o.definitions,o.undefined,
      o.wrap,o.lto,false,o.recordLoadOrder,o.keepCommons,o.skipBackward,o.skipBackwardFromDsos⟩,
    none,none,why,none,none⟩

def report (o : Options A) (records : A) : Option A :=
  if o.whyExtract.isSome || (o.linkMap && !o.reportLld) || o.backrefs.isSome then some records else none

theorem routed (word : A → UInt32) (par storage records analyze : A) (o : Options A)
    (gnu : o.ldLld = false) (plain : o.patterns = []) (os : List A)
    (ordinary : ∀ file ∈ os, Ordinary (word file)) :
    let why := report o records
    prepareLoaded word par storage records analyze o (os.map LoadedFile.eager) =
      .engine why.isNone (if why.isNone then .scanned else .skipped)
        (gnuInputs par storage os o why) none := by
  have off : startsPre (os.map LoadedFile.eager) = false := by
    rw [startsPre,(noLazy os).2]
    decide
  have want : (if wantWhy o then some records else none) = report o records := by
    unfold wantWhy report
    cases o.whyExtract <;> cases o.linkMap <;> cases o.reportLld <;> rfl
  simp only [prepareLoaded,gnu,plain,off,noReuse word os ordinary,want]
  rw [operands]
  cases h : report o records <;> rfl

/-- A fresh PLANNED slot, with no intervening verifier publication.
A successful call checks live, while an error bypasses the mutex. -/
theorem freshPlan (live : S → List Bool) (result : Except E S) :
    consume live initial result = some (result, none) := by
  cases result <;> rfl

/-- The engine itself is external. No property of its selection or
error is required. The two occurrences may even be the same object. -/
theorem two (word : A → UInt32) (par storage records analyze a b : A) (o : Options A)
    (gnu : o.ldLld = false) (plain : o.patterns = []) (ha : Ordinary (word a))
    (hb : Ordinary (word b)) (engine : Inputs A → Except E S) (live : S → List Bool) :
    let why := report o records
    let args := gnuInputs par storage [a,b] o why
    let route := prepareLoaded word par storage records analyze o [.eager a,.eager b]
    route = .engine why.isNone (if why.isNone then .scanned else .skipped) args none ∧
    (match route with
     | .engine _ _ actual _ => consume live initial (engine actual)
     | _ => none) = some (engine args, none) := by
  have regular : ∀ file ∈ [a,b], Ordinary (word file) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro file (rfl | rfl)
    · exact ha
    · exact hb
  intro why args route
  have hit : route = .engine why.isNone (if why.isNone then .scanned else .skipped) args none :=
    routed word par storage records analyze o gnu plain [a,b] regular
  refine ⟨hit,?_⟩
  rw [hit]
  exact freshPlan ..

theorem controls :
    let o : Options Nat := { lto := 11, undefined := [2], extractOnly := [3] }
    let pair : List (LoadedFile Nat) := [.eager 4,.eager 5]
    prepareLoaded (fun _ => 0) 1 6 7 8 o pair =
      .engine true .scanned (gnuInputs 1 6 [4,5] o none) none ∧
    prepareLoaded (fun _ => 0x80000000) 1 6 7 8 {o with linkMap := true} pair =
      .engine false .skipped (gnuInputs 1 6 [4,5] o (some 7)) none ∧
    opensSession (fun _ => 1) pair = true ∧
    select [.eager 4,.member 5 32 1] true = .eligible ∧
    select [.eager 4,.member 5 32 1] false = .skipped ∧
    checkPlan (some [true,false]) [true,true] = false ∧
    checkPlan (some [true,true]) [true,true] = true := by
  decide

#print axioms eager
#print axioms noLazy
#print axioms bypass
#print axioms operands
#print axioms noReuse
#print axioms routed
#print axioms freshPlan
#print axioms two
#print axioms controls
end DriverOnepassRoute
