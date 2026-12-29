import DriverImageApart
import DriverScopeJoinMeaning

/-! Feed the placement fields from the returned tables into the image
obligation. The table and row projections are polymorphic so the nested
slice lookups need no copy of the placement vector. -/
namespace LinkReference.Equivalence.DriverImageApart
open SystemLink.Meaning DriverPositiveExample DriverProductionObserve
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Projections of Returned.placements and the two fields of Placement. -/
structure Tables (B S P : Type) where
  placements : B → List S
  entries : S → List P
  target : P → Nat
  offset : P → Nat

namespace Tables
variable {B S P : Type} (v : Tables B S P)

/-- The two nested reads and complement equation of DriverPcFinalBin.At. -/
def At (b : B) (file n id off : Nat) : Prop :=
  ∃ s p, (v.placements b)[file]? = some s ∧ (v.entries s)[n]? = some p ∧
    v.target p + id = 2^32 - 1 ∧ v.offset p = off

def Returned (b : B) : Prop :=
  v.At b 0 1 0 0 ∧ v.At b 0 3 1 0 ∧ v.At b 0 4 2 0 ∧
  v.At b 1 1 0 8 ∧ v.At b 1 2 1 1 ∧ v.At b 1 3 2 0

/-- DROPPED, EH_FRAME and MERGE do not name output sections. -/
def read (b : B) : Bin := fun file n => do
  let s ← (v.placements b)[file]?
  let p ← (v.entries s)[n]?
  guard (2 < v.target p && v.target p < 2^32)
  return (2^32 - 1 - v.target p,v.offset p)

theorem lookup {b : B} {file n id off : Nat} (h : v.At b file n id off) (small : id ≤ 2) :
    v.read b file n = some (id,off) := by
  obtain ⟨s,p,hs,hp,eq,e⟩ := h
  have lo : 2 < v.target p := by omega
  have hi : v.target p < 2^32 := by omega
  have dec : 2^32 - 1 - v.target p = id := by omega
  simp [read,hs,hp,lo,hi,guard,dec,e]

theorem six {b : B} (h : v.Returned b) : Six (v.read b) := by
  obtain ⟨a,c,d,e,f,g⟩ := h
  exact ⟨v.lookup a (by decide),v.lookup c (by decide),v.lookup d (by decide),
    v.lookup e (by decide),v.lookup f (by decide),v.lookup g (by decide)⟩

end Tables

/-- Storage stays in output ID order when the traversal loses empty BSS.
Use the flags preserved by Sited.same to discharge both Takes tests
of Sited.apart. The sizes are the three storageSizes projections. -/
theorem Assigned.ofSited {H : Type} (out : List H) (addr size flags kind : H → Nat)
    (text : out[0]?.map size = some 9) (data : out[1]?.map size = some 2)
    (bss : out[2]?.map size = some 0)
    (codeFlags : ∀ x, out[0]? = some x → flags x = 6)
    (dataFlags : ∀ y, out[1]? = some y → flags y = 3)
    (sited : ∀ (i j : Nat) x y, i ≠ j → out[i]? = some x → out[j]? = some y →
      (Nat.testBit (flags x) 1 ∧ ¬(Nat.testBit (flags x) 10 ∧ kind x = 8)) →
      (Nat.testBit (flags y) 1 ∧ ¬(Nat.testBit (flags y) 10 ∧ kind y = 8)) →
      addr x + size x ≤ addr y ∨ addr y + size y ≤ addr x) :
    Assigned (out.map fun h => (addr h,size h)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.getElem?_map,Option.map_map]; exact text
  · rw [List.getElem?_map,Option.map_map]; exact data
  · rw [List.getElem?_map,Option.map_map]; exact bss
  · intro a b ha hb
    rw [List.getElem?_map] at ha hb
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hb
    apply sited 0 1 x y (by decide) hx hy
    · rw [codeFlags x hx]; exact ⟨by decide,fun h => (by decide : ¬Nat.testBit 6 10) h.1⟩
    · rw [dataFlags y hy]; exact ⟨by decide,fun h => (by decide : ¬Nat.testBit 3 10) h.1⟩

/-- Fields still to be supplied on the very same open. -/
structure Remaining (k : Case) : Prop where
  required : k.required = true
  enters : k.enters = true
  ranges : k.ranges = true
  walked : k.walked = true
  headers : k.headers = true
  stepped : k.stepped = true
  pages : k.pages = true
  contents : DriverOwesJoin.Contents k
  arrays : k.startsAndStops = true

variable {T : LinkRoutes.Types} {ε G P R D L S U : Type} {c : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared c x us} {a : R} {d : D}

/-- Construct the caller's witness without asking for either listed or
apart. The writer and the remaining fields share the address projection,
using exactly the startup interval chosen here. -/
noncomputable def image (o : DriverProductionObserve.Output r p a d) (v : Tables T.Bin S U) (storage : T.Addresses → Hosts)
    (returned : v.Returned o.plan.bin) (assigned : Assigned (storage (r.addresses o.native)))
    (w : SystemLink.Meaning.Places) (startup : Nat) (empty : w.startup = some (startup,startup))
    (headers : DriverOpenStatic.Headers o.jobs.image)
    (kind : Relr.Elf.number o.jobs.image 16 2 = 2)
    (interp : DriverNoInterpreter.NoInterp o.jobs.image) (count : w.count = 0)
    (bare : DriverTraceOwes.noHeader o.jobs.image = true)
    (rest : ∀ f, File.open o.jobs.image w.startup = .ok f →
      Remaining ⟨PC.program.grown [],places (v.read o.plan.bin) (storage o.plan.addresses) w,f⟩) :
    DriverScopeJoin.Image o.jobs.image where
  extra := []
  places := places (v.read o.plan.bin) (storage o.plan.addresses) w
  startup := startup
  allowed := rfl
  empty := empty
  headers := headers
  kind := kind
  interp := interp
  count := count
  bare := bare
  fields := by
    intro f opened
    obtain ⟨listed,apart,_⟩ := (writer o v.read storage (v.six returned) assigned w).2 f opened
    have h := rest f opened
    exact ⟨⟨listed,apart,h.required,h.enters,h.ranges,h.walked,h.headers,h.stepped,h.pages⟩,
      h.contents,h.arrays⟩

#print axioms Tables.six
#print axioms Assigned.ofSited
#print axioms image
end LinkReference.Equivalence.DriverImageApart
