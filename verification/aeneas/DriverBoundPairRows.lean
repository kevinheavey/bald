import DriverBoundPairDecode
import DriverStripPairCommand

/-! Specialize the mask theorem to the ordered disk reads. The same two
definitions occur in the static decoder and in the translated walk. -/
open Aeneas Aeneas.Std bald_input_parse ParseReturns
namespace LinkReference.Equivalence.DriverBoundPair
open DriverBindTables
open DriverGnuDomain (Domain argv inv)
open DriverProductionCarry (Kept)
open DriverPositiveExample.PC (files first program)
open LinkObjects (fromSymbol)
open bald_resolve_walk (maskOf look)
open DriverReadJoin (Reader Contracts)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem commands (strip : Bool) :
    Domain files (argv strip paths) ∧ AsksSystemFor inv files (argv strip paths) program := by
  refine ⟨DriverStripParity.toggle DriverStripParity.Controls.stripped strip,?_⟩
  cases strip
  · exact DriverStripPair.asked .plain
  · exact DriverStripPair.asked .stripped

theorem bytes : program.link.source.files.toList.map (·.bytes) = reg := by
  have h : program.link.source.files = #[DriverPositiveExample.PC.a,SystemExample.b] := by kernel_rfl
  rw [h]
  change [DriverPositiveExample.PC.one,LinkShared.Run.two] = reg
  rw [DriverPositiveExample.PC.one_is,LinkShared.Run.two_is]
  rfl

variable {σ : Type} [Foreign σ]

/-- The walk symbol is the row read from disk and its decoded definition
is placed. Liveness holds for both settings of the summary bit. -/
structure Retained (us : Slice (Object σ)) (n : Nat) (s : Relr.Elf.Objects.Symbol) : Prop where
  selectedDef : fromSymbol n 1 s ∈ selected decoded
  placed : ¬BaldStage.Unplaced decoded.1 decoded.2.1 (fromSymbol n 1 s)
  slot : ∃ u x, us.val[n]? = some u ∧ (walk us).files.val[n]? = some (walkFile u) ∧
    (walkFile u).symbols.val[1]? = some x ∧
    BaldStage.SameSymbol u.file 1 (bald_resolve_walk.sym x) s ∧
    maskOf (walk us) n = none ∧
    ∀ leaves, (look (walkFile u) (maskOf (walk us) n) leaves n 1).live = true

variable [Calls σ] {r : Reader σ (Kept σ)} {settings i tail strip} {us : Slice (Object σ)}

theorem definitions (h : Joined r settings i tail files strip paths us)
    (on : bald_resolve_walk.Contents) :
    bald_resolve_walk.Leaves decoded.1 decoded.2.1 [] ∧
    (∀ d ∈ selected decoded, ¬BaldStage.Unplaced decoded.1 decoded.2.1 d) ∧
    Retained us 0 entry ∧ Retained us 1 provider := by
  obtain ⟨leaves,all⟩ := h.definitions (input := decoded.1) (ps := decoded.2.1)
    (xs := decoded.2.2) (opt := options) (mode := .reference) diskBytes homes on
    (.inl rfl) decodes (sameOptions strip).2 facts.1 owners
  have keep {n : Nat} (lt : n < paths.length) {b f s}
      (at_ : files.read paths[n] = some b) (read : Relr.Elf.Objects.readInfoAs 8 1 b = .ok f)
      (slot : f.symbols[1]? = some s) (nz : s.sect ≠ 0)
      (mem : fromSymbol n 1 s ∈ selected decoded) : Retained us n s := by
    obtain ⟨u,x,pos,file,row,same,defined,mask,live⟩ := h.retained lt at_ read slot nz
    refine ⟨mem,all _ mem,u,x,pos,file,row,same,mask,fun bit => ?_⟩
    simp [bald_resolve_walk.Visit.live,look,row,live bit,defined]
  obtain ⟨_,a⟩ := caller
  obtain ⟨_,b⟩ := callee
  refine ⟨leaves,all,keep (by decide) rfl a.read ?_ (by decide) ?_,
    keep (by decide) rfl b.read ?_ (by decide) ?_⟩
  · rw [← Array.getElem?_toList,a.symbols]; rfl
  · rw [facts.2.2.1]; exact .head _
  · rw [← Array.getElem?_toList,b.symbols]; rfl
  · rw [facts.2.2.1]; exact .tail _ (.head _)

#print axioms commands
#print axioms bytes
#print axioms definitions
end LinkReference.Equivalence.DriverBoundPair
