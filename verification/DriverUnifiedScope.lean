import DriverGnuDomainClash
import DriverMissingPairInput

/-! A finite raw scope for the static GNU driver model. Keep the entire
snapshot fixed except for the bytes at a.o. In particular, neither the
driver result nor a selection certificate determines membership. -/
namespace LinkReference.Equivalence.DriverUnifiedScope
open CoreLink DriverGnuDomain DriverPositiveExample
open DriverRouteEvidence.Witness (args j1 o1 src)
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pairFiles (a : ByteArray) : Files where
  read p := if p = "a.o" then some a else if p = "b.o" then some second else none

def Scope (fs : Files) (xs : List String) : Prop :=
  xs = argv true ["a.o","b.o"] ∧
    ∃ a ∈ [PC.first,second,MissingPair.first], fs = pairFiles a

inductive InputKind
  | caller | repeated | renamed
  deriving DecidableEq

/-- Only a discriminator inside Scope. These observations alone do
not validate an ELF object or the rest of the command. -/
def classify (fs : Files) : InputKind :=
  let a := (fs.read "a.o").getD ByteArray.empty
  if a.size = 536 then .repeated
  else if Relr.Elf.bytes a 160 = 102 then .caller else .renamed

def snapshot : InputKind → Files
  | .caller => PC.files
  | .repeated => Clash.files
  | .renamed => MissingPair.files

theorem casesOf (fs : Files) (xs : List String) :
    Scope fs xs ↔ xs = args ∧ (fs = PC.files ∨ fs = Clash.files ∨ fs = MissingPair.files) := by
  constructor
  · rintro ⟨rfl,a,ha,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨rfl,.inr (.inl rfl)⟩
    · exact ⟨rfl,.inr (.inr rfl)⟩
  · rintro ⟨rfl,rfl | rfl | rfl⟩
    · exact ⟨rfl,PC.first,by simp,rfl⟩
    · exact ⟨rfl,second,by simp,rfl⟩
    · exact ⟨rfl,MissingPair.first,by simp,rfl⟩

theorem inhabited (k : InputKind) : Scope (snapshot k) args := by
  rw [casesOf]
  cases k
  · exact ⟨rfl,.inl rfl⟩
  · exact ⟨rfl,.inr (.inl rfl)⟩
  · exact ⟨rfl,.inr (.inr rfl)⟩

theorem recognized (k : InputKind) : classify (snapshot k) = k := by
  cases k
  · change (if PC.first.size = 536 then InputKind.repeated else
      if Relr.Elf.bytes PC.first 160 = 102 then .caller else .renamed) = _
    rw [MissingPair.rename.1,← PC.one_is,PC.one_size]; rfl
  · change (if second.size = 536 then InputKind.repeated else _) = _
    rw [← LinkShared.Run.two_is,LinkShared.Run.two_size]; rfl
  · change (if MissingPair.first.size = 536 then InputKind.repeated else
      if Relr.Elf.bytes MissingPair.first 160 = 102 then .caller else .renamed) = _
    rw [MissingPair.rename.2,← MissingPair.one_is,MissingPair.one_size]; rfl

variable {fs : Files} {xs : List String}

theorem partition (h : Scope fs xs) (k : InputKind) :
    classify fs = k ↔ fs = snapshot k := by
  refine ⟨fun eq => ?_,fun eq => eq.symm ▸ recognized k⟩
  subst k
  rcases (casesOf _ _).mp h with ⟨_,rfl | rfl | rfl⟩
  · rw [show classify PC.files = .caller from recognized .caller]; rfl
  · rw [show classify Clash.files = .repeated from recognized .repeated]; rfl
  · rw [show classify MissingPair.files = .renamed from recognized .renamed]; rfl

theorem raw (h : Scope fs xs) : Domain fs xs := by
  rcases (casesOf _ _).mp h with ⟨rfl,rfl | rfl | rfl⟩
  · exact pc
  · exact Clash.member
  · exact MissingPair.member

theorem selects (h : Scope fs xs) :
    (Invocation.driver "ld.bfd").select xs = .ok (⟨.bfd,false⟩,xs) ∧
    (inv.expand xs : Snapshot _) = pure xs ∧
    o1.machine = .x86 ∧ o1.kind = .exec ∧ o1.alone = true ∧
    o1.lazy = false ∧ o1.multiple = false :=
  by
  refine ⟨profile (raw h),expansion (raw h),?_⟩
  repeat' first | constructor | kernel_rfl

/-- Keeping the same caller while dropping b.o still satisfies the
broader GNU bounds, but the pair scope rejects it. -/
theorem onePath : Domain PC.files (argv false ["a.o"]) ∧
    ¬ Scope PC.files (argv false ["a.o"]) :=
  ⟨callerOnly,fun h => absurd h.1 (by decide +kernel)⟩

#print axioms partition
#print axioms selects
end LinkReference.Equivalence.DriverUnifiedScope
