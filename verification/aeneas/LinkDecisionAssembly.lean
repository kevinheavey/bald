import LinkDecisionAdmission
import LinkDecisionPolicy
import LinkPatchSelection

/-! Specialize both lazy calls to an ordinary placed contribution.
Decode the generated OutputPatch from its own source range, union
and destination. No observed tags or stores are inputs. -/
namespace LinkPatch.Admission
open Aeneas Aeneas.Std Result Relr.Store PatchPolicy PatchPolicy.bald_input_cache_patch
open PatchPolicy.bald_input_patch_spans.union PatchPolicy.bald_input_patch_compare

structure Input where
  old : Previous
  p : Scan.Request
  u : WindowUnion
  n : Std.Usize

def Input.body (i : Input) : Selection.Body :=
  ⟨i.p.source i.n,match i.old.check with
    | .Output => .output
    | _ => .hashed (i.p.sec.sechash == i.old.sechash)⟩

structure Admitted (i : Input) : Prop where
  viewed : WindowUnion.impl.view i.u = ok i.p.view
  ready : Scan.Ready i.p i.n
  compares : i.old.check = .Output ∨ i.old.check = .Hashed
  eligible : i.old.flags.val &&& 1 ≠ 0
  stored : i.old.flags.val &&& 128 = 0
  size : i.p.sec.body.len.val = i.old.size.val
  stable : i.p.sec.winhash = i.old.winhash

def scan : core.ops.function.FnOnce Scan.Request Unit Comparison := ⟨fun p _ => Scan.run p⟩
def ordinary : core.ops.function.FnOnce Unit Unit (Option Table) := ⟨fun _ _ => ok none⟩

def inspectSection (i : Input) :=
  PatchPolicy.inspect scan ordinary i.old i.p.sec i.p ()

def decode (data : Scan.Block) (op : OutputPatch) : Result (Option (List Write)) := do
  match op.out_off with
  | none => ok none
  | some base =>
    let input := Scan.part data op.src_off.val op.size.val
    match op.mode with
    | .Window u tail =>
      let v ← WindowUnion.impl.view u
      let n ← WindowView.impl.len v
      ok (if tail = 0#u64 then some (copies base.val (Scan.octets input) 0 (Scan.windows n v)) else none)
    | .Gaps gs tail =>
      let j : Scan.Job := ⟨input,data,base.val,[]⟩
      ok (if tail = 0#u64 then some (gs.val.map (Scan.request j)) else none)
    | _ => ok none

def compile (i : Input) : Result (Option (List Write)) := do
  let edit ← inspectSection i
  match edit with
  | some .Skip => ok (some [])
  | some (.Restore c) =>
    let op ← PatchPolicy.restore i.p.sec i.p.region.1 i.u c
    decode i.p.data op
  | _ => ok none

variable {i : Input}

/-- Predict the edit from the section inputs. Neither the comparison
result nor the choice of cache mode is fixed by the theorem. -/
theorem precise (a : Admitted i) :
    ∃ c, Scan.Exact (i.p.job i.n) c ∧ Scan.choice (i.p.job i.n) c =
      Selection.choose (Scan.memory i.p.prior) i.body ∧
      inspectSection i = ok (some (match c with
        | .Unchanged => .Skip
        | _ => .Restore c)) := by
  have small : i.old.size.val ≤ UScalar.max .U32 := by
    rw [UScalar.max_U32_eq]
    scalar_tac
  have first := examine scan ordinary i.old i.p.sec i.p ()
  simp only [scan,ordinary,decideEdit,gt_iff_lt,not_lt.mpr small,ite_false,a.size,decide_true,
    a.stored,ne_eq,not_true,a.stable,beq_self_eq_true,Bool.true_and] at first
  rcases a.compares with check | check
  · obtain ⟨ans,call,choice,raw⟩ := Scan.dispatchExact a.ready
    refine ⟨ans,raw,by simpa [Input.body,Selection.choose,check] using choice,?_⟩
    unfold inspectSection scan ordinary
    rw [first]
    cases ans <;> simp only [check,ite_true,call,bind_ok,action,ite_eq_right a.eligible]
  · cases h : i.p.sec.sechash == i.old.sechash
    · refine ⟨.Changed,True.intro,by simp [Scan.choice,Input.body,Selection.choose,check,h],?_⟩
      unfold inspectSection scan ordinary
      rw [first]
      simp only [check,h,Bool.false_eq_true,ite_false,bind_ok,action,ite_true,ite_eq_right a.eligible]
    · refine ⟨.Unchanged,True.intro,by simp [Scan.choice,Input.body,Selection.choose,check,h],?_⟩
      unfold inspectSection scan ordinary
      rw [first]
      simp only [check,h,ite_true,bind_ok]

theorem select (a : Admitted i) :
    ∃ c, Scan.choice (i.p.job i.n) c =
      Selection.choose (Scan.memory i.p.prior) i.body ∧
      inspectSection i = ok (some (match c with
        | .Unchanged => .Skip
        | _ => .Restore c)) := by
  obtain ⟨c,_,choice,call⟩ := precise a
  exact ⟨c,choice,call⟩

theorem stores (a : Admitted i) :
    compile i = ok (some ((Selection.choose (Scan.memory i.p.prior) i.body).writes i.body.copy)) := by
  obtain ⟨c,choice,call⟩ := select a
  obtain ⟨op,placed,off,src,size,mode⟩ := placement i.p.sec i.p.region.1 i.u c
  rw [compile,call,bind_ok,← choice]
  cases c <;> simp only [placed,bind_ok,decode,off,src,size,mode,a.viewed,a.ready.size,ite_true,
    Scan.choice,Decision.Choice.writes]
  all_goals rfl

end LinkPatch.Admission
#print axioms LinkPatch.Admission.precise
#print axioms LinkPatch.Admission.select
#print axioms LinkPatch.Admission.stores
