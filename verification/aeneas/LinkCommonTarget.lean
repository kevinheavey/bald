import LinkCommonFold
import LinkTargetApplied

/-! Reconstruct the target from the two translated definition selectors.
Only ordinary definitions need a table entry. For COMMON the Rust state
itself supplies the size. A successful link supplies the BSS placement. -/
open Aeneas Aeneas.Std Result LinkLayout LinkPlan LinkObjects LinkResolve
open LinkRepair.Extracted LinkBinding.Common bald_elf_replace_reloc
namespace LinkReference.Stream
open Extracted Selector bald_resolve_binding.bald_input_types
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def allocated (base size : Std.U64) : Target :=
  ⟨base,size,false,none,none,none,false,false,false,false,false,none,none⟩

def pick (p : Inputs) (i : Std.Usize) (s : Sections) (ds : List Defn)
    (lookup : InputSymbolId → Target) (weak : Bool) (base : Std.U64) : Result (Resolution Target) := do
  let ((collision,g),_) ← scan p i s ds
  if collision then ok .duplicate
  else if g.rank.val = 0 then
    if weak then ok (.resolved weakTarget) else ok .missing
  else match g.def with
    | .Section id => ok (.resolved (lookup id))
    | .Common size _ => ok (.resolved (allocated base size))
    | _ => ok .missing

def Addressed (t : Target) (kind : Kind) (value : Nat) :=
  (t.weak_undefined → t.address.val = 0 ∧ t.size = 0#u64) ∧ t.import = none ∧ (operandValue kind t).val = value

def Table (p : Inputs) (lookup : InputSymbolId → Target) (kind : Kind) (l : Layout) (ds : List Defn) (k : Nat) :=
  ∀ d ∈ rows (ordinaryDefs ds) k, ((summary ds k).effective k).winner = some d →
    let t := lookup (p.symbol d)
    t.weak_undefined = false ∧ t.import = none ∧ (operandValue kind t).val = targetFor l kind d

def storageBase (l : Layout) (k : Nat) : Std.U64 :=
  word (atId l (inputCommon + LinkIndex.stride * k)).address

variable {r : Request} {j : Job} {l : Layout} {b : ByteArray} {a : Site} {k : Nat}

theorem reserved_address (ready : prepare r = .ok j) (file : Implements j l b)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (yes : (summary (unmasked j.source.input) k).pending) :
    (storageBase l k).val = (atId l (inputCommon + LinkIndex.stride * k)).address := by
  obtain ⟨c,m,rfl⟩ := allocation.mp yes
  have ret := retains_target ready live named (common_wins ready m)
  have small := Binding.base_fits file (common_part ready file m ret)
  change (atId l (inputCommon + LinkIndex.stride * c.key)).address < 2^47 at small
  exact value (by omega)

theorem picked (ready : prepare r = .ok j) (file : Implements j l b)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (p : Inputs) (i : Std.Usize) (s : Sections)
    (lookup : InputSymbolId → Target) (kind : Kind)
    (table : Table p lookup kind l (unmasked j.source.input) k) :
    ∃ t, pick p i s (rows (unmasked j.source.input) k) lookup a.weakUndef (storageBase l k) =
      ok (.resolved t) ∧
      Addressed t kind (((oracle j.source.input k).map (targetFor l kind)).getD 0) := by
  let ds := unmasked j.source.input
  let x := summary ds k
  let took := installed ds k
  obtain ⟨run,same⟩ := scan_input ready p i s k
  have winner : (x.effective k).winner = oracle j.source.input k := by rw [show x.effective k = _ from same]; rfl
  have clean : x.ordinary.collision = false := by
    have few := file.2.resolved.1 k
    have clear : (spec (candidates j.source.input k)).collision = false := by
      simp only [spec,decide_eq_false_iff_not]
      omega
    rw [← same] at clear
    change (x.effective k).collision = false at clear
    cases h : x.pending <;> simpa [Summary.effective,h] using clear
  rw [pick,run,bind_ok,← winner]
  cases yes : x.pending with
  | true =>
    refine ⟨allocated (storageBase l k) (word x.size),?_,?_⟩
    · simp [snapshot,project,Interleaved.represent,Interleaved.storage,
        Relr.Extracted.Reader.scalar,LinkBinding.Common.word,x,ds,show (summary ds k).pending = true from yes,
        show (summary ds k).ordinary.collision = false from clean]
    have addr := reserved_address ready file live named yes
    have size : (word x.size).val = x.size := value (fits (inputs (k := k) ready)).1
    cases h : kind.isSize <;>
      simp only [Addressed,Summary.effective,yes,ite_true,Summary.storage,Common.defn,operandValue,
        allocated,Bool.false_eq_true,false_implies,true_and,Option.map_some,Option.getD_some,
        targetFor,h,ite_false,LinkPlan.target,Nat.add_zero] <;> first | exact addr | exact size
  | false =>
    have normal : x.effective k = x.ordinary := by simp [Summary.effective,yes]
    have state : snapshot p i s x took =
        (image (Interleaved.tagged p took) x.ordinary,if took then s.set i 0#u32 else s) := by
      simp [snapshot,project,Interleaved.represent,yes]
    rw [normal,state]
    cases win : x.ordinary.winner with
    | none =>
      have missing : oracle j.source.input k = none := by rw [← winner,normal,win]
      have weak := (live_binding file.2 live named).2 missing
      exact ⟨weakTarget,by simp [image,clean,win,start,weak],
        by simp [Addressed,weakTarget,operandValue]⟩
    | some d =>
      obtain ⟨defined,plain,val⟩ := table d (selected_member win) (by rw [normal,win])
      refine ⟨lookup (p.symbol d),?_,?_⟩
      · cases weak : d.weak <;> cases took <;> simp [image,win,clean,weak,Interleaved.tagged]
      simpa [Addressed,defined,plain] using val

end LinkReference.Stream
