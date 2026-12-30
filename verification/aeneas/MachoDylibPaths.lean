import MachoDylibRead

/-! **The run paths of a dylib.** Bald reads them when it looks for a library that a dylib passes on. -/
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Result ControlFlow bald_macho_dylib
open MachoLink MachoLink.Read MachoLink.Bald
namespace MachoDylibPaths
open ParseRun MachoInput MachoDylibCommands MachoDylibRead
open LinkBytes (bytes bytes_size)
open CoreLink (findZero findZero_exact)
open Stub (field)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A read inside the bytes finds something. -/
theorem read_there {T : Type} {pod : bytemuck.pod.Pod T} {n : Nat} {R} (p : Pod σ pod n R) {d : Slice Std.U8} {off : Std.Usize} {what : Str} {r} (fits : off.val+n ≤ d.val.length)
    (h : bald_macho_read.read_at (σ := σ) pod d off what = ok r) : ∃ x, r = .Ok x := by
  unfold bald_macho_read.read_at at h
  peel h with o got
  cases o with
  | some y => exact ⟨y,(same h).symm⟩
  | none =>
  exfalso
  unfold bald_binary_read.pod at got
  peel got with m size
  have size := p.size m size
  peel got with o cut
  cases o with
  | some s =>
    peel got with cf go
    rcases tried.mp go with ⟨t,_,rfl⟩ | ⟨no,_⟩
    · peel got with x run
      cases same got
    · cases no
  | none =>
  unfold bald_binary_read.slice at cut
  peel cut with o stop
  cases o with
  | some e =>
    peel cut with cf go
    rcases tried.mp go with ⟨t,_,rfl⟩ | ⟨no,_⟩
    · peel cut with x run
      cases same cut
    · cases no
  | none =>
  unfold bald_binary_read.range_end at stop
  peel stop with o total
  have sum := Usize.checked_add_bv_spec off m
  rw [same total] at sum
  have small := d.property
  cases o with
  | none => simp only at sum; omega
  | some x =>
    simp only [core.option.Option.filter] at stop
    peel stop with b test
    have test : b = decide (x.val ≤ d.val.length) := by
      simpa [bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,eq_comm] using test
    subst test
    rw [ite_eq_left (by simp only [decide_eq_true_eq]; have := sum.2.1; omega)] at stop
    cases same stop

/-- The Lean linker finds the same path. -/
theorem run_path_ok (pods : Pods σ) {command : Slice Std.U8} {o} (h : run_path (σ := σ) command = ok o) {c : Command} (data : bytes command.val = c.data) {s} (lean : c.text 12 = .ok s) :
    ∃ v, o = some v ∧ CoreLink.spell (bytes v.val) = s := by
  unfold Command.text at lean
  rw [← data] at lean
  obtain ⟨p,h1,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨_,h2,lean⟩ := CoreLink.bind_ok.mp lean
  have h2 : 12 ≤ p := by simpa using CoreLink.require_ok.mp h2
  have p_ := field_num h1
  unfold MachoLink.Read.name at lean
  have size : (bytes command.val).size = command.val.length := bytes_size _
  dsimp only at lean
  rw [Nat.min_self,size] at lean
  obtain ⟨_,h3,lean⟩ := CoreLink.bind_ok.mp lean
  have less : findZero (bytes command.val) p command.val.length < command.val.length := by simpa using CoreLink.require_ok.mp h3
  cases lean
  have low : p ≤ command.val.length := by
    refine Nat.le_of_not_lt fun over => ?_
    rw [findZero,ite_eq_right (by omega)] at less
    omega
  have least := (findZero_exact (bytes command.val) low).1
  unfold run_path at h
  peel h with r e1
  obtain ⟨x,rfl⟩ := read_there pods.word (by simp; omega) e1
  obtain ⟨_,x_⟩ := read_ok pods.word e1
  rw [num_part _ _ _ _ _ (by decide)] at x_
  have x_ : x.val = p := by rw [p_]; simpa using x_
  peel h with o e2
  cases same e2
  peel h with cf go
  rcases tried.mp go with ⟨_,eq,rfl⟩ | ⟨no,_⟩
  rotate_left
  · cases no
  cases eq
  peel h with start e3
  have start_ : start.val = p := by rw [← same e3,widened]; exact x_
  peel h with o1 e4
  have o1_ : ∃ rest, o1 = some rest ∧ rest.val = command.val.drop p := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at e4
    rcases tested e4 with ⟨le,e4⟩ | ⟨no,_⟩
    · cases same e4; exact ⟨_,rfl,by simp [start_]⟩
    · exact absurd (by rw [start_]; simpa using low) no
  obtain ⟨rest,rfl,rest_⟩ := o1_
  peel h with cf go
  rcases tried.mp go with ⟨_,eq,rfl⟩ | ⟨no,_⟩
  rotate_left
  · cases no
  cases eq
  peel h with o2 e5
  -- Both end the path at the first zero.
  have zero : ∃ n, o2 = some n ∧ p+n.val < command.val.length ∧ findZero (bytes command.val) p command.val.length = p+n.val := by
    cases o2 with
    | some n => exact ⟨n,rfl,MachoDylibTrie.memchr_ok e5 rfl rest_ low⟩
    | none =>
      exfalso
      have e5 := same e5
      split at e5
      · cases e5
      · rename_i no
        refine no (List.findIdx_lt_length_of_exists ?_)
        have at_ := (findZero_exact (bytes command.val) low).2.2.2 less
        rw [byte_at _ _ less] at at_
        refine ⟨command.val[findZero (bytes command.val) p command.val.length],?_,?_⟩
        · rw [rest_]; exact List.mem_drop_iff_getElem.mpr ⟨findZero (bytes command.val) p command.val.length-p,by omega,by congr 1; omega⟩
        · have := raw_zero command.val[findZero (bytes command.val) p command.val.length]
          rw [at_] at this
          simpa using this.symm
  obtain ⟨n,rfl,room,end_⟩ := zero
  peel h with stop e6
  have stop_ : stop = n := (same e6).symm
  subst stop_
  peel h with cut e7
  have cut_ : cut.val = field command.val p stop.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at e7
    split at e7
    · cases same e7; simp [List.slice,rest_,field]
    · exact (failed e7).elim
  peel h with v e8
  cases same h
  obtain ⟨v',run,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 cut (fun _ _ => rfl))
  obtain rfl : v' = v := same (run.symm.trans e8)
  have v_ : v'.val = field command.val p stop.val := (show v'.val = cut.val by rw [is]; rfl).trans cut_
  refine ⟨_,rfl,?_⟩
  rw [v_,end_,LinkFields.bytes_extract]
#print axioms run_path_ok

/-- The spelling of a path. -/
def spelled (v : alloc.vec.Vec Std.U8) : String := CoreLink.spell (bytes v.val)

theorem loop_ok (pods : Pods σ) {d : Slice Std.U8} {size : Nat} : ∀ {cs : List Command} {n p : Nat} {ps ps' : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {it : bald_macho_read.Commands} {out},
    Standing d.val size n p it → Walk (bytes (field d.val 32 size)) n p cs → texts 0x8000001c 12 cs out → run_paths_loop (σ := σ) ps it = ok ps' → ps'.val.map spelled = ps.val.map spelled++out := by
  intro cs
  induction cs with
  | nil =>
    intro n p ps ps' it out at_ walk lean h
    cases lean
    unfold run_paths_loop at h
    rw [loop] at h
    peel h with r step
    unfold run_paths_loop.body at step
    two step with o it1 go
    rcases next_ok pods.toReads at_ walk go with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,_,no,_⟩
    · cases same step
      cases same h
      simp
    · cases no
  | cons c rest ih =>
    intro n p ps ps' it out at_ walk lean h
    unfold run_paths_loop at h
    rw [loop] at h
    peel h with r step
    unfold run_paths_loop.body at step
    two step with o it1 go
    rcases next_ok pods.toReads at_ walk go with ⟨no,_⟩ | ⟨off,lc,s,c',rest',q,m,same_,rfl,is,data,more,after⟩
    · cases no
    cases same_
    unfold texts of at lean
    rw [List.filter_cons] at lean
    have code : lc.cmd = bald_macho_types.LC_RPATH ↔ c.code = 0x8000001c := by
      rw [UScalar.eq_equiv,is]; unfold bald_macho_types.LC_RPATH bald_macho_types.LC_REQ_DYLD; rfl
    rcases tested step with ⟨yes,step⟩ | ⟨no,step⟩
    · rw [ite_eq_left (by simpa using code.mp yes),List.mapM_cons] at lean
      obtain ⟨t,h1,lean⟩ := CoreLink.bind_ok.mp lean
      obtain ⟨ts,h2,lean⟩ := CoreLink.bind_ok.mp lean
      cases lean
      peel step with o1 e1
      obtain ⟨v,rfl,v_⟩ := run_path_ok pods e1 data h1
      peel step with ps1 e2
      cases same step
      rw [ih after more h2 h,vec_pushed e2]
      simp [spelled,v_]
    · rw [ite_eq_right (by simpa using fun e => no (code.mpr e))] at lean
      cases same step
      exact ih after more lean h

/-- **Where the Lean linker takes a dylib, Bald finds the same run paths in it.** -/
theorem run_paths_ok (pods : Pods σ) {d : Slice Std.U8} {ps} (h : run_paths (σ := σ) d = ok (.Ok ps)) {path : String} {l : Library} (lean : Library.readImage path (bytes d.val) = .ok l) :
    ps.val.map spelled = l.runpaths := by
  obtain ⟨head,lean,facts⟩ := library_read lean
  unfold run_paths at h
  peel h with r e1
  peel h with cf go
  rcases branched.mp go with ⟨hdr,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual h).elim
  obtain ⟨_,_,_,_,_,magic,_⟩ := header_walk lean
  obtain ⟨_,is⟩ := header_ok pods.toReads e1 (field_num magic).symm
  peel h with r1 e2
  peel h with cf go
  rcases branched.mp go with ⟨it,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  case inr => exact (residual h).elim
  obtain ⟨size,count,at_,walk⟩ := iter_ok is lean e2
  peel h with ps1 e3
  cases same h
  rw [loop_ok pods at_ walk facts.runpaths e3]
  simp [alloc.vec.Vec.new]

#print axioms run_paths_ok
end MachoDylibPaths
