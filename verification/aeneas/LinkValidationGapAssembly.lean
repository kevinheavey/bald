import LinkValidationAssembly
import LinkPatchGapValidation
import LinkPatchMixedProofs

/-! Interpret the typed OutputPatch returned by Rust. The Gaps
branch decodes all three coordinates from the actual GapCopy vector.
The windows of the original section are proof data on this branch,
never a source of writes. -/
namespace LinkPatch.Validation.Combined
open Aeneas Aeneas.Std Result Admission PatchPolicy Relr Relr.Store Relr.Elf PatchPolicy.bald_input_cache_patch
open bald_input_patch_spans

def piece (x : GapCopy) : Gaps.Piece :=
  ⟨x.input_start.val,x.input_end.val,x.output_start.val⟩

theorem read {j : Scan.Job} {rs : List Window} (bounded : Scan.inside j rs) {small} :
    (Scan.vector rs small).val.map piece = rs.map Gaps.same := by
  simp only [Scan.vector,alloc.vec.Vec.val,alloc.vec.Vec.from,Slice.from_val]
  rw [List.map_map]
  apply List.map_congr_left
  intro r mem
  have h := bounded r mem
  have lim : j.size ≤ Std.Usize.max := by simp [Scan.Job.size,Scan.octets]
  simp only [Function.comp_apply,Scan.entry,piece,Gaps.same,
    Scan.value (show r.start ≤ Std.Usize.max by omega),
    Scan.value (show r.stop ≤ Std.Usize.max by omega)]

def operation (limit : Nat) (i : Input) (op : OutputPatch) :
    Result (Option (List Mixed.Operation)) :=
  match op.out_off,op.mode with
  | some base,.Gaps gs zeroTo =>
    if zeroTo != 0#u64 then ok none else
      let raw : Proposal :=
        ⟨base.val,op.size.val,Scan.octets i.p.data,op.src_off.val,Scan.windows i.n i.p.view⟩
      ok ((Gaps.check raw Std.Usize.max limit (gs.val.map piece)).map fun ws =>
        [⟨raw.copy,some ws⟩])
  | _,_ => do
    let cs ← Validation.operation limit i.p.data op
    ok (cs.map (·.map fun c => ⟨c,none⟩))

def inspect (limit : Nat) (i : Input) : Result (Option (List Mixed.Operation)) := do
  let edit ← inspectSection i
  match edit with
  | some .Skip => ok (some [])
  | some (.Restore change) =>
    let op ← PatchPolicy.restore i.p.sec i.p.region.1 i.u change
    operation limit i op
  | _ => ok none

def list (limit : Nat) : List Input → Result (Option (List Mixed.Operation))
  | [] => ok (some [])
  | i::is => do
    let head ← inspect limit i
    match head with
    | none => ok none
    | some xs =>
      let ys ← list limit is
      ok (ys.map (xs ++ ·))

variable {i : Input} {limit : Nat}

theorem coordinates (a : Admitted i) (len : (Scan.octets i.p.prior).length = limit)
    {small : (Scan.changes (i.p.job i.n)).length ≤ Std.Usize.max} :
    let raw : Proposal := ⟨i.p.region.1.val,i.p.sec.body.len.val,Scan.octets i.p.data,
      i.p.sec.body.offset.val,Scan.windows i.n i.p.view⟩
    let v := Scan.vector (Scan.changes (i.p.job i.n)) small
    raw.copy = i.body.copy ∧
      Gaps.check raw Std.Usize.max limit (v.val.map piece) =
        some (v.val.map (Scan.request (i.p.job i.n))) := by
  have space : limit ≤ Std.Usize.max := by
    rw [← len,Scan.octets,List.length_map]
    exact i.p.prior.property
  have room : (Scan.octets i.p.data).length ≤ Std.Usize.max := by
    rw [Scan.octets,List.length_map]
    exact i.p.data.property
  have good := (verified space room _).mp (validInput a len)
  obtain ⟨out,src,_,eq⟩ := good
  have size : (i.p.job i.n).size = i.p.sec.body.len.val := by
    simp only [Scan.Job.size,Scan.Request.job,Scan.part_bytes,List.length_take,List.length_drop]
    simp only at src
    omega
  have order : valid (i.p.job i.n).size 0 (Scan.changes (i.p.job i.n)) :=
    Scan.ordered a.ready.sorted (Nat.le_refl 0)
  rw [size] at order
  intro raw v
  refine ⟨eq.symm,?_⟩
  unfold v
  rw [read a.ready.inside,Scan.unpack a.ready.inside,Gaps.accepted room space src out order]
  rw [← eq]
  rfl

set_option maxHeartbeats 1200000

theorem selects (a : Admitted i) (len : (Scan.octets i.p.prior).length = limit) :
    inspect limit i = ok (some (Mixed.program (Scan.memory i.p.prior) [i.body])) := by
  obtain ⟨c,typed,choice,call⟩ := Admission.precise a
  obtain ⟨op,placed,off,src,size,mode⟩ := placement i.p.sec i.p.region.1 i.u c
  rw [inspect,call,bind_ok]
  cases c with
  | Unchanged => simp [Mixed.program,Mixed.issue,← choice,Scan.choice]
  | Changed =>
    simp only [placed,bind_ok,operation,off,mode,src,size,Validation.operation,a.viewed,
      a.ready.size,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,validInput a len]
    simp [Mixed.program,Mixed.issue,← choice,Scan.choice]
  | Gaps v =>
    obtain ⟨small,rfl⟩ := typed
    obtain ⟨copy,checked⟩ := coordinates a len (small := small)
    simp only [placed,bind_ok,operation,off,mode,src,size,bne_self_eq_false,
      Bool.false_eq_true,↓reduceIte,checked,copy]
    simp [Mixed.program,Mixed.issue,← choice,Scan.choice]

theorem assembled {old : ByteArray} {host : old.size ≤ Std.Usize.max} {is : List Input}
    (args : Inputs (Field.buffer old host) is) :
    list old.size is = ok (some (Mixed.program (bytes old) (is.map Input.body))) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨a,same⟩ := args i List.mem_cons_self
    have size : (Scan.octets i.p.prior).length = old.size := by
      rw [same,Scan.octets,List.length_map,Field.buffer_size]
    have one := selects a size
    rw [same,Scan.before] at one
    have tail := ih (fun k m => args k (List.mem_cons_of_mem _ m))
    simp only [list,one,bind_ok,tail,Option.map_some]
    simp [Mixed.program,List.filterMap_cons]
    split <;> simp

end LinkPatch.Validation.Combined
#print axioms LinkPatch.Validation.Combined.coordinates
#print axioms LinkPatch.Validation.Combined.selects
#print axioms LinkPatch.Validation.Combined.assembled
