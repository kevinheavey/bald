import DriverProviderPairRun
import DriverScanUses

/-! The provider-side handoff at the unique PC32 relocation. The scan
tables, including collection of flags, are the interface to scan setup. -/
open Aeneas Aeneas.Std bald_input_parse ParseReturns
namespace LinkReference.Equivalence.DriverProviderPair
open DriverBoundPair DriverBindTables
open DriverProductionCarry (Kept)
open DriverBindOrdinary.Pair (chosen)
open DriverPositiveExample.PC (files)
open DriverScanDirect (Use)
open DriverScanSeeds (context)
open Scan.Static (row)
open Scan.Loop (globalAt)
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {σ : Type} [Foreign σ] [Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}
  {settings i tail strip} {us : Slice (Object σ)}

/-- Both commands reach this input. No shard or scan execution is
needed for the strong rows, undefined use and real materialized RELA. -/
theorem inputs [Quiet σ] [QuietTables σ] [QuietClasses σ] (laws : DriverReadJoin.Contracts r)
    (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner)
    (tail : LinkRoutes.Calls ((inner i).types (Kept σ))) (strip : Bool)
    (on : bald_resolve_walk.Contents) :
    ∃ us, Reached r settings i tail strip us ∧
      DriverResolvedStrong.DirectRows (walk us) on infos us.val positions reg chosen.files ∧
      (∃ u rel, us.val[0]? = some u ∧ u.rows 1 = [rel] ∧ row rel = pc ∧
        ∀ bit, (bald_resolve_walk.look (walkFile u) (bald_resolve_walk.maskOf (walk us) 0)
          bit 0 pc.symbol).live = false) ∧
      ∀ a < 2, ∃ v, (walk us).files.val[a]? = some v ∧
        let o := bald_resolve_walk.look v (bald_resolve_walk.maskOf (walk us) a) (on.leaves a) a 1
        (show Std.U32 from o.source.file).val = a ∧
        (show Std.U32 from o.source.sym).val = 1 ∧ o.strong = true := by
  obtain ⟨us,h⟩ := reached _ settings i tail laws strip on
  obtain ⟨u,rel,_,pos,rows_,code,_,_,_,_,live⟩ := callerRow laws h
  exact ⟨us,h,direct laws h on,⟨u,rel,pos,rows_,code,live⟩,visits laws h on⟩

/-- Keep the exact SharedTypes instance of the parser output. The
additional types opaque to scan can be chosen by the scan caller. -/
class ScanTypes (σ : Type) where
  diagnostics : Type
  parent : Type
  keyed : Type
  shard : Type
  arena : Type
  keys : Type
  targets : Type

@[reducible] def scanEnv (σ : Type) [Foreign σ] [s : ScanTypes σ] :
    bald_reloc_scan_x86_64.Foreign (Kept σ) :=
  { toForeign := DriverProductionCarry.keptForeign σ, type0 := s.diagnostics, type1 := s.parent,
    type2 := s.keyed, type3 := s.shard, type4 := s.arena, type5 := s.keys, type6 := s.targets }

attribute [local instance] scanEnv

variable [ScanTypes σ] {δ ρ : Type} [bald_resolve_assign.Foreign δ] [bald_reloc.Foreign ρ]
  {b : BaldStage.Binding (Kept σ)}
  {objects : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))}
  {res : bald_reloc.bald_resolve_types.Resolution (σ := ρ)}
  {t : DriverScanSeeds.Inputs (Kept σ)}

/-- The scan global at this very file and relocation names the live
provider (1,1). There is no assumed global ID, source or IFUNC flag. -/
theorem fromWalk (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    (e : Execution us b δ) (tables_ : DriverScanUses.Tables objects res us.val b t)
    (caller : t.file.val = 0) :
    ∃ u rel id x s, us.val[0]? = some u ∧ u.rows 1 = [rel] ∧ row rel = pc ∧
      globalAt (context t) (row rel).symbol = some id ∧ Use (context t) rel ∧
      b.of us.val 0 pc.symbol = some x ∧ b.globals[id.val]? = some x ∧
      x.rank.val = 3 ∧ x.def = .Section s ∧ s.file.val = 1 ∧ s.sym.val = 1 := by
  obtain ⟨u,rel,_,pos,rows_,code,_⟩ := callerRow laws h
  have rel_ : row rel = pc := code
  have valid : t.file.val < chosen.files.size := by rw [caller,size]; decide
  have use : (infos t.file.val).symbols[(row rel).symbol]? = some demand := by
    rw [caller,rel_]; exact reference
  have single : DriverResolvedStrong.Sole chosen (CoreLink.ofLetters demand.name) 1 1 := by
    rw [spelling]; exact target
  obtain ⟨id,atId,iff⟩ := DriverScanUses.fromWalk (r := rel) tables_ (run laws h e)
    valid use (by decide) rfl free single.strong single.unique
  have allowed := iff.mpr fun bad => (by have := bad.2; rw [kind] at this; contradiction)
  obtain ⟨x,s,hit,_,_,rank,source,file,num⟩ := (binding laws h e).2.1
  have file_ : us.val[t.file.val]? = some u := by rw [caller]; exact pos
  obtain ⟨_,other,slot,member⟩ := tables_.lookup file_ (i := pc.symbol) (by rw [caller]; exact hit)
  have eq : id = other := Option.some.inj (atId.symm.trans (by rw [rel_]; exact slot))
  subst other
  exact ⟨u,rel,id,x,s,pos,rows_,rel_,atId,allowed,hit,member,rank,source,file,num⟩

#print axioms inputs
#print axioms fromWalk
end LinkReference.Equivalence.DriverProviderPair
