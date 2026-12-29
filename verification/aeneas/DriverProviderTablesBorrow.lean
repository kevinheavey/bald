import DriverProviderTablesJobs
import DriverProviderTablesRows

/-! The same two file rows supply both the binding and the scan jobs.
The first entries differ even if the ID of f is shared between files. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProviderTables
open DriverProviderPair
open bald_input_parse.DriverProductionCarry (Kept across)
attribute [local instance] scanEnv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {σ : Type} [bald_input_parse.Foreign σ] [ScanTypes σ]
attribute [local instance] producer
open DriverScanPrograms (jobs newContext)
open DriverBoundPair (Reached)
open DriverScanSeeds (context)
open DriverScanUses (Tables)
open bald_reloc_scan_x86_64.bald_reloc_scan_loop (FileCx)
open Scan.Loop (globalAt)

variable [bald_input_parse.Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}
  {settings i tail strip} {us : Population σ} {s : Setup σ}
  {δ : Type} [bald_resolve_assign.Foreign δ] {lost : Nat → Nat → Bool}

/-- Stage projection from the resolved state. The remaining stage fields
are irrelevant to job selection and can come from any live traversal. -/
def stage (us : Population σ) (x : Resolution σ) (lost : Nat → Nat → Bool)
    (opts : BaldStage.Settings) (live : Nat → Nat → Bool) : BaldStage.Program (Kept σ) :=
  ⟨opts,us.val,binding x lost,live⟩

variable (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
  (e : Execution us (binding s.res lost) δ)
include laws h e

theorem distinct :
    ∃ a b ka kb, s.res.file_globals.val[0]? = some a ∧ s.res.file_globals.val[1]? = some b ∧
      a.val[0]? = some ka ∧ b.val[0]? = some kb ∧ ka ≠ kb ∧ a ≠ b := by
  obtain ⟨⟨g,z,hit,_,_,_,src,hf,_⟩,_,⟨g',z',hit',_,_,_,src',hf',_⟩⟩ :=
    DriverProviderPair.binding laws h e
  obtain ⟨u,a,ka,pu,pa,na,ga⟩ := cell hit
  obtain ⟨v,b,kb,pv,pb,nb,gb⟩ := cell hit'
  rw [first (e.on 0) laws h (by decide) pu] at na
  rw [first (e.on 0) laws h (by decide) pv] at nb
  have diff : ka ≠ kb := by
    rintro rfl
    cases Option.some.inj (ga.symm.trans gb)
    cases SharedTypes.bald_resolve_types.Definition.Section.inj (src.symm.trans src')
    omega
  refine ⟨a,b,ka,kb,pa,pb,na,nb,diff,?_⟩
  rintro rfl
  exact diff (Option.some.inj (na.symm.trans nb))

theorem tables (places : s.targets.val.length = 2) (built : build us s = ok s.flags.val)
    (opts live) (a : Nat) (lt : a < 2) :
    let p := stage us s.res lost opts live
    let j := jobs p s a
    Tables (files us) (resolution s.res) us.val p.binding j ∧
    j.file.val = a ∧ s.targets.val[a]? = some j.places ∧
    newContext (context j).common j.file j.obj = ok (context j) := by
  let p := stage us s.res lost opts live
  let j := jobs p s a
  obtain ⟨l,m,_,_,pl,pm,_⟩ := distinct laws h e
  obtain ⟨ids,row⟩ : ∃ ids, s.res.file_globals.val[a]? = some ids := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact ⟨_,pl⟩
    · exact ⟨_,pm⟩
  obtain ⟨num,fs,obj,eq,place⟩ := indexed (p := p) rfl lt (count h).1 places row
  have at_ : j.common.resolution.file_globals.val[j.file.val]? = some j.globals := by
    change s.res.file_globals.val[(jobs p s a).file.val]? = some (jobs p s a).globals
    rw [num,eq]; exact row
  refine ⟨⟨⟨rfl,rfl,rfl,(columns s.res lost).2,rfl,built⟩,?_,obj,rfl,at_,info us⟩,
    num,place,construct j at_⟩
  change _ = (jobs p s a).options.files.val
  rw [fs]; simp [objects,across]

/-- Substituting the second vector invalidates both the borrow and the
actual constructor, even if the scanner never queries the first cell. -/
theorem wrong (places : s.targets.val.length = 2) (built : build us s = ok s.flags.val)
    (opts live) :
    let p := stage us s.res lost opts live
    let j := jobs p s 0
    let k := jobs p s 1
    let bad := {j with globals := k.globals}
    j.globals ≠ k.globals ∧
    ¬ Tables (files us) (resolution s.res) us.val p.binding bad ∧
    newContext (context bad).common bad.file bad.obj ≠ ok (context bad) := by
  let p := stage us s.res lost opts live
  let j := jobs p s 0
  let k := jobs p s 1
  obtain ⟨l,m,_,_,pl,pm,_,_,_,ne⟩ := distinct laws h e
  have same := (indexed (p := p) (s := s) rfl (by decide) (count h).1 places pl).2.2.2.1
  have other := (indexed (p := p) (s := s) rfl (by decide) (count h).1 places pm).2.2.2.1
  have bad : j.globals ≠ k.globals := fun eq => ne (same.symm.trans (eq.trans other))
  obtain ⟨good,_,_,ran⟩ := tables laws h e places built opts live 0 (by decide)
  refine ⟨bad,fun t => bad (Option.some.inj (good.borrow.symm.trans t.borrow)),fun ok_ => ?_⟩
  have eq := ran.symm.trans ok_
  rw [ok.injEq] at eq
  exact bad (congrArg FileCx.globals eq)

#print axioms distinct
#print axioms tables
#print axioms wrong
end LinkReference.Equivalence.DriverProviderTables
