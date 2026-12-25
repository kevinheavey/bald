import LinkPatchValidate
import LinkDecisionEncoding
import LinkPatchLaunch

/-! Feed the output of the translated Rust constructor to the Window
arm of the validator. Decode offsets and lengths from the returned
OutputPatch. This deliberately takes no forecast, prior list of writes
or separate validation witness as an input. -/
namespace LinkPatch.Validation
open Aeneas Aeneas.Std Result Admission PatchPolicy Relr Relr.Elf PatchPolicy.bald_input_cache_patch
open bald_input_patch_spans.union

def operation (limit : Nat) (data : Scan.Block) (op : OutputPatch) :
    Result (Option (List Copy)) :=
  match op.out_off,op.mode with
  | none,_ => ok (some [])
  | some base,.Window u zeroTo => do
    if zeroTo != 0#u64 then ok none else
      let v ← WindowUnion.impl.view u
      let n ← WindowView.impl.len v
      let raw : Proposal :=
        ⟨base.val,op.size.val,Scan.octets data,op.src_off.val,Scan.windows n v⟩
      ok ((raw.check Std.Usize.max limit).map fun c => [c])
  | _,_ => ok none

def inspect (limit : Nat) (i : Input) : Result (Option (List Copy)) := do
  let edit ← inspectSection i
  match edit with
  | some .Skip => ok (some [])
  | some (.Restore change) =>
    let op ← PatchPolicy.restore i.p.sec i.p.region.1 i.u change
    operation limit i.p.data op
  | _ => ok none

def list (limit : Nat) : List Input → Result (Option (List Copy))
  | [] => ok (some [])
  | i::is => do
    let head ← inspect limit i
    match head with
    | none => ok none
    | some xs =>
      let ys ← list limit is
      ok (ys.map (xs ++ ·))

variable {i : Input} {limit : Nat}

theorem validInput (a : Admitted i)
    (len : (Scan.octets i.p.prior).length = limit) :
    let raw : Proposal := ⟨i.p.region.1.val,i.p.sec.body.len.val,Scan.octets i.p.data,
      i.p.sec.body.offset.val,Scan.windows i.n i.p.view⟩
    raw.check Std.Usize.max limit = some i.body.copy := by
  have space : limit ≤ Std.Usize.max := by
    rw [← len,Scan.octets,List.length_map]
    exact i.p.prior.property
  have room : (Scan.octets i.p.data).length ≤ Std.Usize.max := by
    rw [Scan.octets,List.length_map]
    exact i.p.data.property
  obtain ⟨_,src,dst⟩ := of_decide_eq_true a.ready.fits
  have size : (i.p.job i.n).size = i.p.sec.body.len.val := by
    simp only [Scan.Job.size,Scan.Request.job,Scan.part_bytes,List.length_take,List.length_drop]
    omega
  have stable := a.ready.sorted
  rw [size] at stable
  intro raw
  apply (verified space room _).mpr
  refine ⟨len ▸ dst,src,stable,?_⟩
  simp only [raw,Proposal.copy,Selection.Body.copy,Input.body,Scan.Request.source,
    Scan.Request.job,Scan.Job.copy,Scan.part_bytes]

theorem selects (a : Admitted i) (len : (Scan.octets i.p.prior).length = limit)
    (pure : Launch.onlyWindows (Scan.memory i.p.prior) [i.body]) :
    inspect limit i = ok (some (Launch.windows (Scan.memory i.p.prior) [i.body])) := by
  obtain ⟨c,choice,call⟩ := Admission.select a
  obtain ⟨op,placed,off,src,size,mode⟩ := placement i.p.sec i.p.region.1 i.u c
  simp only [Launch.onlyWindows,List.all_cons,← choice] at pure
  rw [inspect,call,bind_ok]
  cases c with
  | Unchanged => simp [Launch.windows,← choice,Scan.choice]
  | Gaps => simp [Scan.choice] at pure
  | Changed =>
    simp only [placed,bind_ok,operation,off,mode,src,size,a.viewed,a.ready.size,bne_self_eq_false,
      Bool.false_eq_true,↓reduceIte,validInput a len]
    simp [Launch.windows,← choice,Scan.choice]

theorem assembled {old : ByteArray} {host : old.size ≤ Std.Usize.max} {is : List Input}
    (args : Inputs (Field.buffer old host) is)
    (pure : Launch.onlyWindows (bytes old) (is.map Input.body)) :
    list old.size is = ok (some (Launch.windows (bytes old) (is.map Input.body))) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨a,same⟩ := args i List.mem_cons_self
    have size : (Scan.octets i.p.prior).length = old.size := by
      rw [same,Scan.octets,List.length_map,Field.buffer_size]
    simp only [Launch.onlyWindows,List.map_cons,List.all_cons,Bool.and_eq_true] at pure
    have just : Launch.onlyWindows (Scan.memory i.p.prior) [i.body] := by
      simpa only [Launch.onlyWindows,same,Scan.before,List.all_cons,List.all_nil,Bool.and_true] using pure.1
    have one := selects a size just
    rw [same,Scan.before] at one
    have tail := ih (fun k m => args k (List.mem_cons_of_mem _ m)) pure.2
    simp only [list,one,bind_ok,tail,Option.map_some]
    simp [Launch.windows,List.filter_cons]
    split <;> simp

end LinkPatch.Validation
#print axioms LinkPatch.Validation.selects
#print axioms LinkPatch.Validation.assembled
