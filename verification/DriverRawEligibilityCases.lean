import DriverRawEligibilityBounds
import DriverGuardBoundCases

/-! Concrete witnesses for the three raw pairs. The readable-directory
check comes from the bytes of these particular inputs. It is deliberately
absent from Ordinary and is used only for the eager driver model. -/
namespace LinkReference.Equivalence.DriverRawEligibility
open CoreLink (Files)
open DriverGnuDomain DriverGuardBound DriverUnifiedScope DriverPositiveExample
open DriverFreshExits.Cases (cold)
open DriverProductionGuards
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

abbrev pairPaths := ["a.o","b.o"]

private theorem unmarkedInputs :
    Unmarked PC.first ∧ Unmarked LinkShared.second ∧ Unmarked MissingPair.first := by
  unfold Unmarked
  rw [← PC.one_is, ← LinkShared.Run.two_is, ← MissingPair.one_is]
  simp only [PC.one_bytes, LinkShared.Run.two_bytes, MissingPair.one_bytes]
  decide +kernel

theorem ordinaryScope {fs : Files} {xs : List String} (h : Scope fs xs) :
    xs = argv true pairPaths ∧ Ordinary fs pairPaths ∧ Extra fs pairPaths := by
  obtain ⟨words,raw,_⟩ := unified h
  refine ⟨words,⟨raw.domain,?_⟩,?_⟩
  · intro p mem b read
    simp only [pairPaths,List.mem_cons,List.not_mem_nil,or_false] at mem
    obtain ⟨_,a,ha,rfl⟩ := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases mem with rfl | rfl
    · cases Option.some.inj (show some a = some b from read)
      rcases ha with rfl | rfl | rfl
      · exact unmarkedInputs.1
      · exact unmarkedInputs.2.1
      · exact unmarkedInputs.2.2
    · cases Option.some.inj (show some LinkShared.second = some b from read)
      exact unmarkedInputs.2.1
  · intro p other b read
    obtain ⟨_,a,_,rfl⟩ := h
    simp [pairPaths] at other
    simp [pairFiles,other.1,other.2] at read

variable {k : InputKind} {disk : Files}

theorem pairOn (same : Agrees (snapshot k) disk pairPaths) :
    Ordinary disk pairPaths ∧ Raw disk pairPaths ∧
    images disk pairPaths = images (snapshot k) pairPaths ∧
    DriverUnifiedScope.classify disk = k := by
  have h := DriverUnifiedScope.inhabited k
  obtain ⟨ordinary,eq⟩ := (ordinaryScope h).2.1.extend same
  refine ⟨ordinary,⟨ordinary.domain,?_⟩,eq,?_⟩
  · intro p hp b read
    exact (unified h).2.1.readable p hp b ((same p hp).2.symm.trans read)
  · rw [← recognized k]
    unfold DriverUnifiedScope.classify
    rw [(same "a.o" (by simp [pairPaths])).2]

/-- No need to exclude any other files, including a file at the default
cache path. Only the separate fresh-output check needs an absent out. -/
theorem freshOn (same : Agrees (snapshot k) disk pairPaths)
    (s : DriverFreshExits.State) (off : s.cache = none)
    (policy : Cache.Policy) :
    let j := command pairPaths
    Raw disk pairPaths ∧ (Cold disk s ↔ disk.read "out" = none) ∧
    DriverFreshExits.Guards disk s j ∧
    (∀ pool, DriverFreshExits.branch disk s j pool = .proceed false) ∧
    (Cache.recorder disk s j args policy).1 = none ∧ gcSections args = false ∧
    ∀ a ∈ images disk pairPaths, Unmarked a ∧ a.size < 2^32 := by
  obtain ⟨ordinary,raw,_⟩ := pairOn same
  have miss : s.cache.bind disk.read = none := by rw [off]; rfl
  have guards_ := early raw miss
  obtain ⟨gc,_,_,_,recorder,_⟩ := ordinary.cacheFree s off policy false
  exact ⟨raw,⟨fun h => h.output,fun a => ⟨miss,a⟩⟩,guards_,
    DriverFreshExits.proceeds guards_,recorder,gc,ordinary.all.2⟩

def free : DriverFreshExits.State := {cold with cache := none}

theorem witnesses (k : InputKind) :
    let fs := snapshot k
    Scope fs args ∧ Ordinary fs pairPaths ∧
    (∀ p b, fs.read p = some b → Fits p b) ∧ CommandBounds args ∧
    Raw fs pairPaths ∧ Cold fs free ∧
    (∀ pool, DriverFreshExits.branch fs free (command pairPaths) pool = .proceed false) ∧
    ∀ policy, (Cache.recorder fs free (command pairPaths) args policy).1 = none := by
  have h := DriverUnifiedScope.inhabited k
  obtain ⟨_,ordinary,extra⟩ := ordinaryScope h
  have fresh : Cold (snapshot k) free := ⟨rfl,(unified h).2.2.output⟩
  have raw := (unified h).2.1
  exact ⟨h,ordinary,ordinary.disk extra,ordinary.words.2,raw,fresh,(exits raw fresh).1,
    fun policy => (ordinary.cacheFree free rfl policy false).2.2.2.2.1⟩

/-- Duplicate operands, through the maximum count. -/
theorem repeatedInputs (n : Nat) (pos : 0 < n) (few : n ≤ 64) :
    Ordinary many (List.replicate n "unit_1.o") ∧
    images many (List.replicate n "unit_1.o") = List.replicate n PC.first := by
  refine ⟨⟨(repeated n pos few).1.domain,?_⟩,?_⟩
  · intro p mem b read
    rw [List.eq_of_mem_replicate mem] at read
    cases Option.some.inj (show some PC.first = some b from read)
    exact unmarkedInputs.1
  · rw [images,List.map_replicate]; rfl

#print axioms ordinaryScope
#print axioms pairOn
#print axioms freshOn
#print axioms witnesses
#print axioms repeatedInputs
end LinkReference.Equivalence.DriverRawEligibility
