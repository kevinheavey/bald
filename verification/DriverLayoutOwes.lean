import DriverLoadPairExamples
import DriverBssPairGNU
import DriverStaticOpenFinishExample

/-! Layout for the static GNU PC32 replay. The model supplies the selected
program and writer image. This does not establish production placement or
Rust driver correspondence. No final meaning check is used to recover layout. -/
namespace LinkReference.Equivalence.DriverLayoutOwes
open SystemLink.Meaning Relr.Mapping DriverPositiveExample.PC
open DriverBssPair.GNU DriverBssMemory
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls meaning run ready written)
open DriverRouteEvidence.Witness (args)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Starting anywhere at or beyond the RW base, a read must start in
one of the two stored bytes and fit entirely within that LOAD. This
includes reads crossing the boundary between the two data contributions. -/
theorem dataRange (i n off : Nat) :
    case.near (0x402000+i) n = some off ↔
      i < 2 ∧ i+n ≤ 2 ∧ off = 8192+i := by
  let data : Segment := ⟨1,8192,0x402000,2,2⟩
  have last : ∀ s ∈ LoadPair.result.image.headers.map Prod.fst,
      s.kind = 1 → 0x402000 < s.vaddr + s.filesz → s = data := by
    unfold data
    decide
  have mem : data ∈ LoadPair.result.image.headers.map Prod.fst := by
    unfold data
    decide
  change mapRange case.view.segments case.bytes.size _ _ = some off ↔ _
  have ok : layoutOk case.view.segments case.bytes.size := case.file.read.layout
  rw [certified_iff ok,LoadPair.shown.segments]
  constructor
  · rintro ⟨s,m,k,_,hi,fit,eq⟩
    have same := last s m k (by omega)
    subst s
    change 0x402000+i < 0x402000+2 at hi
    change 0x402000+i+n ≤ 0x402000+2 at fit
    change 8192+(0x402000+i-0x402000) = off at eq
    omega
  · rintro ⟨hi,fit,rfl⟩
    exact ⟨data,mem,rfl,Nat.le_add_right _ _,Nat.add_lt_add_left hi _,
      by change 0x402000+i+n ≤ 0x402000+2; omega,
      by change 8192+(0x402000+i-0x402000) = 8192+i; omega⟩

/-- Stronger than the stage obligation. Every successful model write
identifies the reopened case and the same ELF supplies the LOAD limits.
The directory beyond fileEnd is neither mapped data nor a BSS tail. -/
theorem layoutOfWrite {fs argv p extra kept x t l b}
    (r : Ready (driven (disabled calls)) meaning fs argv p extra kept x t l)
    (made : (driven (disabled calls)).write x t l = some b) :
    ∃ f, File.open b (meaning.places t l).startup = .ok f ∧
      (⟨p.grown extra,meaning.places t l,f⟩ : Case) = case ∧
      DriverOwesJoin.Layout ⟨p.grown extra,meaning.places t l,f⟩ ∧
      Output b image (rw 2) ∧
      (∀ h a n, Tail b h a n → n = 0) ∧
      (∀ n, case.near (image.boundary "__bss_start") n = none) := by
  obtain ⟨rfl,grown,_⟩ := r.chose.knows
  have scan : run = t := Option.some.inj r.scanned
  have eq := Option.some.inj (made.symm.trans (written t l))
  subst t b
  obtain ⟨_,out,empty⟩ := Relocated.emptyTail
  have same : (⟨p.grown extra,places,opened⟩ : Case) = case := by rw [grown,case_is]
  rw [file_is]
  refine ⟨opened,opens_own,same,same.symm ▸ LoadPair.layout,out,empty,?_⟩
  intro n
  rw [out.split]
  cases h : case.near ((rw 2).address + (rw 2).stored) n with
  | none => rfl
  | some off => exact absurd ((dataRange 2 n off).mp h).1 (by decide)

theorem owes : Owes (driven (disabled calls)) meaning .layout := by
  intro _ _ _ _ _ _ _ _ _ f r made _ read
  obtain ⟨g,opened,_,layout,_⟩ := layoutOfWrite r made
  cases Except.ok.inj (read.symm.trans opened)
  exact layout.delivers

/-- Both the real invocation and the relocated field inhabit this replay. -/
theorem replay :
    referenceFor (.driver "ld.bfd") files args = some own ∧ ¬ Excused program ∧
    (driven (disabled calls)).write (DriverWitness.programOf run) run ((),()) = some own ∧
    File.open own places.startup = .ok opened ∧
    Delivers .layout ⟨program.grown [],places,opened⟩ ∧
    case.near 0x401003 4 = some 4099 ∧ Relr.Elf.number own 4099 4 = 1 := by
  have made := written run ((),())
  rw [file_is] at made
  exact ⟨Relocated.emptyTail.1,bfd.2.2,made,opens_own,
    owes _ _ _ _ _ _ _ _ _ _ ready made (File.open_bytes opens_own) opens_own,
    LoadPair.displacement.1,by rw [← file_is]; exact LoadPair.displacement.2.1⟩

/-- Move b.o's text onto the final byte of a.o's text. Every section
still has an address, but the overlap alone refutes layout delivery. -/
noncomputable def collision : Case :=
  { case with places := { places with base := places.base.insert (1,1) 0x401007 } }

theorem rejected : collision.listed = true ∧ collision.apart = false ∧
    ¬ Delivers .layout collision := by
  have bad : collision.apart = false := by unfold collision; decide_cbv
  refine ⟨?_,bad,?_⟩
  · unfold Case.listed
    change (_ == (places.base.insert (1,1) 0x401007).size) = true
    conv => lhs; rhs; unfold places; simp [Std.HashMap.size_insert,Std.HashMap.mem_insert]
    unfold collision
    decide_cbv
  intro ok
  have h := ok ("overlaps",collision.apart) (.tail _ (.tail _ (.head _))) rfl
  exact Bool.noConfusion (bad.symm.trans h)

#print axioms dataRange
#print axioms layoutOfWrite
#print axioms owes
#print axioms replay
#print axioms rejected
end LinkReference.Equivalence.DriverLayoutOwes
