import DriverProviderTablesSite
import DriverProviderTablesBorrow

/-! The first enumerated x86 caller. Track one ID through the actual
file-global cell, scanner lookup, resolution and flag producer call. -/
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
open Scan.Static (row)
open DriverScanDirect (Use)
open DriverProductionFlags (policy)

/-- The external success premise is the ordered flag traversal, before
any job has been selected. Neither template flags nor defaults matter. -/
theorem fromWalk (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    (e : Execution us (binding s.res lost) δ) (places : s.targets.val.length = 2)
    {bs} (built : build us s = ok bs) (live : Nat → Nat → Bool) :
    ∃ q, prepare us s = ok q ∧ q.res = s.res ∧ q.flags.val = bs ∧
    let p := stage us s.res lost (settings (DriverStripParity.state strip DriverBoundPair.paths)) live
    let j := jobs p q 0
    let cx := context j
    bald_resolve_walk.bald_input_types.FileId.from_usize_unchecked 0#usize = ok j.file ∧
    j.file.val = 0 ∧ s.targets.val[0]? = some j.places ∧
    newContext cx.common j.file j.obj = ok cx ∧ cx.common.resolution = s.res ∧
    s.res.file_globals.val[0]? = some cx.globals ∧
    ∃ u rel id g src flag rs, us.val[0]? = some u ∧ u.file = cx.obj ∧
      u.rows 1 = [rel] ∧ row rel = pc ∧ Use cx rel ∧
      bald_reloc_scan_x86_64.bald_input_relocations.RelaTables.get cx.obj.relas 1#usize = ok rs ∧
      bald_reloc_scan_x86_64.bald_reloc_records.Relocations.get rs 0#usize = ok (some rel) ∧
      bald_reloc_scan_x86_64.bald_reloc_records.Relocations.get rs 1#usize = ok none ∧
      bald_reloc_scan_x86_64.bald_reloc_scan_loop.Site.gidx
        ⟨cx,1#usize,rs,0#usize,rel,true⟩ = ok (some id) ∧
      cx.globals.val[1]? = some id ∧ globalAt cx (row rel).symbol = some id ∧
      FileCx.global cx 2#usize = ok (some id) ∧
      p.binding.of us.val 0 pc.symbol = some g ∧ s.res.globals.val[id.val]? = some g ∧
      g.rank.val = 3 ∧ g.def = .Section src ∧ src.file.val = 1 ∧ src.sym.val = 1 ∧
      cx.global_flags.val[id.val]? = some flag ∧
      bald_reloc.global_flags_of (policy (files us) (resolution s.res) j.options.publish_weak)
        (id,global g) false = ok flag := by
  obtain ⟨q,prep,res,targets,flags,run⟩ := prepared built
  let opts := settings (DriverStripParity.state strip DriverBoundPair.paths)
  have eq : Execution us (binding q.res lost) δ := res.symm ▸ e
  obtain ⟨t,num,place,ctor⟩ := tables laws h eq (by rw [targets]; exact places) run opts live 0 (by decide)
  let p := stage us q.res lost opts live
  let j := jobs p q 0
  obtain ⟨u,rel,id,g,src,pos,rows,code,atId,use,hit,member,rank,sec,hf,hj⟩ :=
    DriverProviderPair.fromWalk laws h eq t num
  have file_ : us.val[j.file.val]? = some u := by rw [show j.file.val = 0 from num]; exact pos
  have obj : u.file = j.obj := (t.lookup file_ (i := pc.symbol) (by rw [num]; exact hit)).1
  have split_ : (context j).obj.first_global.val = 1 := by
    change j.obj.first_global.val = 1
    rw [← obj]; exact first (e.on 0) laws h (by decide) pos
  have at_ : globalAt (context j) pc.symbol = some id := code ▸ atId
  have index : (context j).globals.val[1]? = some id := by
    unfold globalAt at at_
    rw [split_] at at_
    exact at_
  have global_ : FileCx.global (context j) 2#usize = ok (some id) := by
    exact lookup _ split_ index
  obtain ⟨t',slot,got,done_,_⟩ := physical h pos rows
  rw [obj] at slot
  have mem : (resolution q.res).globals.val[id.val]? = some (global g) := by
    change q.res.globals.val[id.val]? = some g at member
    simp [resolution,vector,List.getElem?_map,member]
  obtain ⟨flag,byte,call⟩ := DriverScanUses.indexed _ 0 _ _ t.reached.built
    id.val id _ (Nat.zero_add _).symm mem
  refine ⟨q,prep,res,flags,?_⟩
  rw [← res,← targets]
  refine ⟨caller p q,num,place,ctor,rfl,?_,u,rel,id,g,src,flag,_,pos,obj,rows,code,use,
    slot,got,done_,gidx _ _ code global_,
    index,atId,global_,hit,member,rank,sec,hf,hj,byte,call⟩
  have borrow := t.borrow
  rw [num] at borrow
  exact borrow

#print axioms fromWalk
end LinkReference.Equivalence.DriverProviderTables
