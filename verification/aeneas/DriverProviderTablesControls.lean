import DriverProviderTables
import DriverScanProgramsParsed

/-! Connect the job projection to a selected LinkRoutes program, and
exercise the two enumerated objects before any winner or flag success. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProviderTables
open DriverProviderPair
open bald_input_parse.DriverProductionCarry (Kept across)
attribute [local instance] scanEnv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

section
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
open DriverProductionRoot.Bald (asBald)
open DriverBoundPair (paths)
open DriverBindTables (inner)
open Scan.Static (row)
open bald_input_parse.DriverProductionCarry (table)

/-- If the stage calls succeed, the sole remaining binding interface
is export of the resolution by the opaque binder. -/
theorem selected (h : Reached r settings i tail strip us)
    {q : DriverProductionRoot.Program ((inner i).types (Kept σ))}
    (ran : LinkRoutes.Stage.inputs (DriverBindTables.calls r settings i tail)
      DriverPositiveExample.PC.files (DriverGnuDomain.argv strip paths) = some q)
    (x : Resolution σ) (lost) :
    (asBald q = stage us x lost (settings (DriverStripParity.state strip paths)) (asBald q).live ↔
      LinkRoutes.Stage.bind (DriverBindTables.install i tail)
        (settings (DriverStripParity.state strip paths)) us.val = some (binding x lost)) := by
  obtain ⟨raw,batch,val⟩ := h.joined.batch
  obtain ⟨opts,objs,returned⟩ := DriverScanPrograms.selected
    (DriverReadJoin.interpreted settings (DriverBoundPair.commands strip).1) batch ran
  erw [← val] at objs returned
  erw [returned,Option.some.injEq]
  constructor
  · intro eq
    exact congrArg BaldStage.Program.binding eq
  · intro b
    unfold stage
    rw [← b,← objs,← opts]

/-- No table allocation, execution or flag premise. In either strip mode
a swap of the two job objects is observable at the symbol-table length.
The real relocation table has exactly one element. -/
theorem witness (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    (on : bald_resolve_walk.Contents) (s : Setup σ) (lost live : Nat → Nat → Bool) :
    let p := stage us s.res lost (settings (DriverStripParity.state strip paths)) live
    let a := jobs p s 0
    let b := jobs p s 1
    a.file.val = 0 ∧ b.file.val = 1 ∧ a.options.files.val = [a.obj,b.obj] ∧
    a.obj.first_global.val = 1 ∧ b.obj.first_global.val = 1 ∧
    a.obj.symbols.val.length = 3 ∧ b.obj.symbols.val.length = 2 ∧ a.obj ≠ b.obj ∧
    ∃ rs rel, bald_reloc_scan_x86_64.bald_input_relocations.RelaTables.get a.obj.relas 1#usize = ok rs ∧
      bald_reloc_scan_x86_64.bald_reloc_records.Relocations.get rs 0#usize = ok (some rel) ∧
      bald_reloc_scan_x86_64.bald_reloc_records.Relocations.get rs 1#usize = ok none ∧ row rel = pc := by
  let p := stage us s.res lost (settings (DriverStripParity.state strip paths)) live
  obtain ⟨u,_,pu,_,_,ou⟩ := one laws h on (a := 0) (by decide)
  obtain ⟨v,_,pv,_,_,ov⟩ := one laws h on (a := 1) (by decide)
  have two : us.val = [u,v] := by
    have len := (count h).1
    generalize us.val = l at len pu pv ⊢
    match l with
    | [a,b] => simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at pu pv
               exact congrArg₂ List.cons pu (congrArg (fun z => [z]) pv)
    | [] | [_] | _::_::_::_ => simp at len
  have fs : (jobs p s 0).options.files.val = [u.file,v.file] := by
    have fit : (p.files.map (·.file)).length ≤ Std.Usize.max := by
      rw [List.length_map]; exact us.property
    change (DriverScanPrograms.objects p).val = _
    simp only [DriverScanPrograms.objects,dite_eq_left fit,Slice.from_val]
    change us.val.map _ = _
    rw [two]; rfl
  have a : (jobs p s 0).obj = u.file := by
    change ((jobs p s 0).options.files.val[0]?.getD _) = _
    rw [fs]; rfl
  have b : (jobs p s 1).obj = v.file := by
    change ((jobs p s 0).options.files.val[1]?.getD _) = _
    rw [fs]; rfl
  obtain ⟨w,rel,_,pw,rs,code,_⟩ := callerRow laws h
  cases Option.some.inj (pu.symm.trans pw)
  obtain ⟨t,slot,get,stop,_⟩ := physical h pw rs
  have l : u.file.symbols.val.length = 3 := by
    rw [ou.reads.symbols.1,← Array.length_toList,left.symbols]; rfl
  have m : v.file.symbols.val.length = 2 := by
    rw [ov.reads.symbols.1,← Array.length_toList,right.symbols]; rfl
  refine ⟨rfl,rfl,?_⟩
  change (jobs p s 0).options.files.val = _ ∧ _
  rw [a,b]
  exact ⟨fs,first on laws h (by decide) pu,first on laws h (by decide) pv,l,m,
    fun eq => by rw [eq,m] at l; contradiction,table t,rel,slot,get,stop,code⟩

end

open bald_input_parse
attribute [local instance] producer
open DriverBoundPair (Reached paths)
open DriverBindTables (inner)
open DriverScanPrograms (jobs)
local instance : ScanTypes Sample.World := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- The sample reader discharges reader laws for both commands. No
scan plan is required to observe the transferred population. -/
theorem sample (wide : System.Platform.numBits = 64)
    (par : bald_par.Par)
    (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
      bald_output_apply_types.bald_input_origin.Origin)
    (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (finish : LinkRoutes.Calls ((inner i).types (Kept Sample.World)))
    (strip : Bool) (on : bald_resolve_walk.Contents) :
    ∃ us, Reached (DriverReadJoin.sampleReader par origin) settings i finish strip us ∧
      (files us).val.map (fun f => (f.first_global.val,f.symbols.val.length)) =
        [(1,3),(1,2)] ∧
      ∀ (s : Setup Sample.World) lost live,
        let p := stage us s.res lost (settings (DriverStripParity.state strip paths)) live
        (jobs p s 0).obj ≠ (jobs p s 1).obj := by
  obtain ⟨us,h⟩ := DriverBoundPair.sample settings i wide par origin finish strip on
  have laws := DriverReadJoin.contracts wide par origin
  refine ⟨us,h,?_,fun s lost live => (witness laws h on s lost live).2.2.2.2.2.2.2.1⟩
  obtain ⟨u,_,pu,_,_,ou⟩ := one laws h on (a := 0) (by decide)
  obtain ⟨v,_,pv,_,_,ov⟩ := one laws h on (a := 1) (by decide)
  have fu := first on laws h (by decide) pu
  have fv := first on laws h (by decide) pv
  have lu : u.file.symbols.val.length = 3 := by
    rw [ou.reads.symbols.1,← Array.length_toList,left.symbols]; rfl
  have lv : v.file.symbols.val.length = 2 := by
    rw [ov.reads.symbols.1,← Array.length_toList,right.symbols]; rfl
  have two : us.val = [u,v] := by
    apply List.ext_getElem?; intro n
    match n with
    | 0 => exact pu
    | 1 => exact pv
    | n+2 => rw [List.getElem?_eq_none (by rw [(count h).1]; omega),
        List.getElem?_eq_none (by simp)]
  simp [files,objects,across,two,file,fu,fv,lu,lv]

#print axioms sample
#print axioms selected
#print axioms witness
end LinkReference.Equivalence.DriverProviderTables
