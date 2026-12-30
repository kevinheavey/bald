import FieldRouted
import FieldSteps
import FieldSection

/-! **The output section of a target**, for the fields that hold an offset in a section or its number. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open ParseRun (tested)
open WriteRun (bound ok_inj)
namespace FieldHome
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The target is in the thread-local template `s`, which `/merge` put into another section. -/
def InTemplate (p : bald_pe_write_prepare.Prepared) (rva : Nat) (s : bald_pe_write_plan.OutSec) : Prop :=
  ∃ t, p.merged_tls = some t ∧ p.outsecs.val[t.val]? = some s ∧ s.rva.val ≤ rva ∧ rva < s.rva.val+s.size.val

/-- What `target_section` gives for a target in output section `sec`. -/
structure Home (p : bald_pe_write_prepare.Prepared) (rva : Nat) (sec : bald_pe_write_plan.OutSec) (o : Option Std.U64) (n : Option Std.U16) : Prop where
  /-- The offset counts from the template of thread-local data, or from the section. -/
  offset : ∃ v start, o = some v ∧ v.val+start = rva ∧ ((∃ s, InTemplate p rva s ∧ start = s.rva.val) ∨ ((∀ s, ¬InTemplate p rva s) ∧ start = sec.rva.val))
  number : ∃ k, bald_pe_write_plan.OutSec.impl.number sec = ok k ∧ n = if k = 0#u16 then none else some k

theorem cell {α : Type} {v : alloc.vec.Vec α} {a : Std.Usize} {y : α} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v a = ok y) : v.val[a.val]? = some y := by
  cases e : v.val[a.val]? with
  | some x => rw [FieldSteps.cell h e]
  | none =>
    have : v.slice[a]? = none := e
    simp [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize,this] at h

/-- Whether an address is in a section. -/
theorem inside_is (rva : Std.U64) (s : bald_pe_write_plan.OutSec) :
    bald_pe_relocation_routing.target_section.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4Shared2OutSecBool.call_once rva s =
      ok (decide (s.rva.val ≤ rva.val ∧ rva.val < s.rva.val+s.size.val)) := by
  unfold bald_pe_relocation_routing.target_section.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4Shared2OutSecBool.call_once
  have spec := U64.checked_sub_bv_spec rva s.rva
  simp only [lift,bind_ok]
  cases e : U64.checked_sub rva s.rva with
  | none =>
    rw [e] at spec
    simp only at spec
    simp only [core.option.Option.is_some_and]
    congr 1
    simp; omega
  | some d =>
    rw [e] at spec
    simp only at spec
    simp only [core.option.Option.is_some_and,bald_pe_relocation_routing.target_section.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]
    congr 1
    rw [decide_eq_decide]
    show d.val < s.size.val ↔ _
    omega

omit [Calls σ] in
theorem template {p : bald_pe_write_prepare.Prepared} {rva : Std.U64} {tls found}
    (row : core.option.Option.map bald_pe_relocation_routing.target_section.closure_2.Insts.CoreOpsFunctionFnOnceTupleOutputSectionIdShared2OutSec p.merged_tls p = ok tls)
    (inside : core.option.Option.filter bald_pe_relocation_routing.target_section.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared4Shared2OutSecBool tls rva = ok found) :
    (∀ s, found = some s → InTemplate p rva.val s) ∧ (found = none → ∀ s, ¬InTemplate p rva.val s) := by
  cases m : p.merged_tls with
  | none =>
    rw [m] at row
    cases ok_inj row
    cases ok_inj inside
    refine ⟨nofun,?_⟩
    rintro _ s ⟨t,is,_⟩
    rw [m] at is
    cases is
  | some t =>
    rw [m] at row
    obtain ⟨s,at_,row1⟩ := bound row
    cases ok_inj row1
    obtain ⟨i,index,at_⟩ := bound at_
    cases ok_inj (show ok (UScalar.cast .Usize t) = ok i from index)
    have at_ := cell at_
    rw [show (UScalar.cast .Usize t : Std.Usize).val = t.val by simp] at at_
    unfold core.option.Option.filter at inside
    obtain ⟨keep,ask,inside1⟩ := bound inside
    cases ok_inj inside1
    cases ok_inj ((inside_is rva s).symm.trans ask)
    by_cases h : s.rva.val ≤ rva.val ∧ rva.val < s.rva.val+s.size.val
    · rw [ite_eq_left (decide_eq_true h)]
      exact ⟨by rintro _ ⟨⟩; exact ⟨t,m,at_,h⟩,nofun⟩
    · rw [ite_eq_right (by simpa using h)]
      refine ⟨nofun,?_⟩
      rintro _ s' ⟨t',is,here,inside⟩
      cases m.symm.trans is
      cases at_.symm.trans here
      exact h inside

private theorem ending {target : PlanRun.Target} {prepared : bald_pe_write_prepare.Prepared} {start : Std.U64} {out1 : bald_pe_write_types.OutputSectionId} {o n}
    (run : (do
      let o4 ← lift (U64.checked_sub target.rva start)
      let r ← core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) o4 (toStr "relocation target precedes its PE section")
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let i ← bald_pe_write_types.OutputSectionId.index out1
        let os ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_pe_write_plan.OutSec) prepared.outsecs i
        let number ← bald_pe_write_plan.OutSec.impl.number os
        let o5 ← core.bool.Bool.then_some (number != 0#u16) number
        ok (core.result.Result.Ok (some val,o5))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ((Option Std.U64) × (Option Std.U16)) (core.convert.FromSame anyhow.Error) residual :
      Result (core.result.Result ((Option Std.U64) × (Option Std.U16)) anyhow.Error)) = ok (.Ok (o,n))) :
    ∃ sec, prepared.outsecs.val[out1.val]? = some sec ∧ (∃ v, o = some v ∧ v.val+start.val = target.rva.val) ∧
      ∃ k, bald_pe_write_plan.OutSec.impl.number sec = ok k ∧ n = if k = 0#u16 then none else some k := by
  obtain ⟨o4,sub,run1⟩ := bound run
  obtain ⟨r,named,run2⟩ := bound run1
  obtain ⟨cf,tried,run3⟩ := bound run2
  cases r with
  | Err e =>
    cases ok_inj tried
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run3
  | Ok w =>
    cases ok_inj tried
    obtain ⟨i,index,run4⟩ := bound run3
    cases ok_inj (show ok (UScalar.cast .Usize out1) = ok i from index)
    obtain ⟨sec,at_,run5⟩ := bound run4
    obtain ⟨k,number,run6⟩ := bound run5
    obtain ⟨m,shown,run7⟩ := bound run6
    cases ok_inj run7
    have at_ := cell at_
    rw [show (UScalar.cast .Usize out1 : Std.Usize).val = out1.val by simp] at at_
    have there := FieldRouted.left_ named _ rfl
    subst there
    have spec := U64.checked_sub_bv_spec target.rva start
    rw [ok_inj sub] at spec
    simp only at spec
    refine ⟨sec,at_,⟨w,rfl,by omega⟩,k,number,?_⟩
    by_cases zero : k = 0#u16
    · subst zero; exact (ok_inj shown).symm
    · have : (k != 0#u16) = true := by simpa using zero
      rw [this] at shown
      rw [ite_eq_right zero]
      exact (ok_inj shown).symm

/-- **The section of a target** in output section `out`, for a link without a script. -/
theorem section_home {target : PlanRun.Target} {p : bald_pe_write_prepare.Prepared} {machine kind : Std.U16} {o n} {out : bald_pe_write_types.OutputSectionId}
    (housed : target.kind = .Image (some out)) (away : target.rva ≠ 0#u64) (plain : p.script_outputs.val = [])
    (run : bald_pe_relocation_routing.target_section target p machine kind = ok (.Ok (o,n))) :
    ∃ place sec, bald_pe_write_prepare.Prepared.canonical p out = ok place ∧ p.outsecs.val[place.val]? = some sec ∧ Home p target.rva.val sec o n := by
  unfold bald_pe_relocation_routing.target_section at run
  obtain ⟨o0,h0,run1⟩ := bound run
  obtain ⟨o1,h1,run2⟩ := bound run1
  obtain ⟨o2,h2,run3⟩ := bound run2
  clear run run1 run2
  have : o0 = some out := by
    unfold bald_pe_write_types.RelocTarget.out at h0
    rw [housed] at h0
    exact (ok_inj h0).symm
  subst this
  have : o1 = some out := by
    unfold core.option.Option.filter at h1
    obtain ⟨keep,ask,h1⟩ := bound h1
    have : keep = true := by
      have := ok_inj (show ok (target.rva != 0#u64) = ok keep from ask)
      rw [← this]
      simpa using away
    subst this
    exact (ok_inj h1).symm
  subst this
  cases ok_inj (show ok (some out) = ok o2 from h2)
  obtain ⟨place,canon,run4⟩ := bound run3
  obtain ⟨tls,row,run5⟩ := bound run4
  obtain ⟨found,inside,run6⟩ := bound run5
  obtain ⟨start,begins,run7⟩ := bound run6
  clear run3 run4 run5 run6
  have templates := template row inside
  have goes : ∃ sec, p.outsecs.val[place.val]? = some sec ∧ (∃ v, o = some v ∧ v.val+start.val = target.rva.val) ∧
      ∃ k, bald_pe_write_plan.OutSec.impl.number sec = ok k ∧ n = if k = 0#u16 then none else some k := by
    obtain ⟨_,run8⟩ | ⟨_,run8⟩ := tested run7
    · obtain ⟨b,empty,run9⟩ := bound run8
      have : b = true := by
        have := ok_inj empty
        rw [← this]
        simp [alloc.vec.Vec.length,plain]
      subst this
      exact ending ((ite_eq_left rfl).symm.trans run9)
    · exact ending run8
  obtain ⟨sec,at_,⟨v,rfl,sum⟩,number⟩ := goes
  refine ⟨place,sec,canon,at_,⟨v,start.val,rfl,sum,?_⟩,number⟩
  cases found with
  | some s =>
    cases ok_inj begins
    exact .inl ⟨s,templates.1 s rfl,rfl⟩
  | none =>
    refine .inr ⟨templates.2 rfl,?_⟩
    obtain ⟨i,index,begins⟩ := bound begins
    cases ok_inj (show ok (UScalar.cast .Usize place) = ok i from index)
    obtain ⟨s,here,begins⟩ := bound begins
    cases ok_inj begins
    have here := cell here
    rw [show (UScalar.cast .Usize place : Std.Usize).val = place.val by simp,at_] at here
    cases here
    rfl

open PeLink PeLink.Meaning in
/-- Where the claim looks for the section of what `q` leads to: at the start of its part, or at the address itself. -/
def Spot (l : Link) (im : Image) (g : Nat) (q : Fixup) (e : Nat) : Prop :=
  ∃ t off a, (l.referent g q.target = .ok (.place t off) ∨ l.referent g q.target = .ok (.imported t) ∧ off = 0) ∧ l.reach im g q.target t off = some a ∧
    e = if im.at t = some (a-off) then a-off else a

open PeLink PeLink.Meaning in
/-- The section of the claim's target. -/
theorem claimed {l : Link} {out : Output} {im : Image} {g : Nat} {q : Fixup} {u : Reloc.Target} {c : Option Nat} (run : l.target out im g q = .ok (u,c)) (moves : ∀ n, l.referent g q.target ≠ .ok (.number n)) :
    ∃ e, Spot l im g q e ∧ u.origin = (out.origin e).map (Int.ofNat ·) ∧ u.number = (out.around e).map (·.1) := by
  unfold Link.target at run
  cases to_ : l.referent g q.target with
  | error => rw [to_] at run; cases run
  | ok r =>
  rw [to_] at run
  cases r with
  | number n => exact absurd to_ (moves n)
  | place t off =>
    cases at_ : l.reach im g q.target t off with
    | none => simp only [Bind.bind,Except.bind,at_,must,Option.elim] at run; cases run
    | some a =>
      simp only [Bind.bind,Except.bind,at_,must,Option.elim] at run
      cases run
      exact ⟨_,⟨t,off,a,.inl to_,at_,rfl⟩,rfl,rfl⟩
  | imported t =>
    cases at_ : l.reach im g q.target t 0 with
    | none => simp only [Bind.bind,Except.bind,at_,must,Option.elim] at run; cases run
    | some a =>
      simp only [Bind.bind,Except.bind,at_,must,Option.elim] at run
      cases run
      exact ⟨_,⟨t,0,a,.inr ⟨to_,rfl⟩,at_,rfl⟩,rfl,rfl⟩

open PeLink PeLink.Meaning in
/-- **What the layout owes for one target**: `e` is the spot in the claim, and Bald has the target in output section `sec`. -/
structure Laid (out : Output) (p : bald_pe_write_prepare.Prepared) (rva e : Nat) (sec : bald_pe_write_plan.OutSec) : Prop where
  /-- The file has the section there, under Bald's number. -/
  around : ∃ (k : Std.U16) (r : CoreLink.Region), bald_pe_write_plan.OutSec.impl.number sec = ok k ∧ k ≠ 0#u16 ∧ out.around e = some (k.val,r) ∧ r.address = sec.rva.val
  /-- Bald's thread-local template is that of the file. If `/merge` left it alone, it begins a section of its own. -/
  template : ∀ t, out.view.tls = some t → t.start ≤ e → e ≤ t.stop+t.zeros → (∃ s, InTemplate p rva s ∧ t.start = s.rva.val) ∨ (∀ s, ¬InTemplate p rva s) ∧ t.start = sec.rva.val
  outside : (∀ t, out.view.tls = some t → ¬(t.start ≤ e ∧ e ≤ t.stop+t.zeros)) → ∀ s, ¬InTemplate p rva s

omit [Calls σ] in
theorem same_template {p : bald_pe_write_prepare.Prepared} {rva s s'} (a : InTemplate p rva s) (b : InTemplate p rva s') : s = s' := by
  obtain ⟨t,h,at_,_⟩ := a
  obtain ⟨t',h',at_',_⟩ := b
  cases h.symm.trans h'
  exact Option.some.inj (at_.symm.trans at_')

/-- **The offset and the number of the section are those of the claim.** -/
theorem home_right {out : PeLink.Meaning.Output} {p : bald_pe_write_prepare.Prepared} {rva e : Nat} {sec o n} (home : Home p rva sec o n) (laid : Laid out p rva e sec) :
    (o.map fun v => (rva : Int)-v.val) = (out.origin e).map (Int.ofNat ·) ∧ n.map (·.val) = (out.around e).map (·.1) := by
  obtain ⟨⟨v,start,rfl,sum,from_⟩,k,num,rfl⟩ := home
  obtain ⟨⟨k',r,num',some_,around,begins⟩,template,outside⟩ := laid
  cases ok_inj (num.symm.trans num')
  rw [ite_eq_right some_,around]
  refine ⟨?_,rfl⟩
  have goal : out.origin e = some start → (some v |>.map fun v => (rva : Int)-v.val) = (out.origin e).map (Int.ofNat ·) := by
    intro h
    rw [h]
    simp only [Option.map_some]
    congr 1
    show (rva : Int)-v.val = (start : Int)
    omega
  refine goal ?_
  unfold PeLink.Meaning.Output.origin
  cases tls : out.view.tls with
  | none =>
    obtain ⟨s,inside,_⟩ | ⟨_,rfl⟩ := from_
    · exact absurd inside (outside (by simp [tls]) s)
    · simp [around,begins]
  | some t =>
    dsimp only
    by_cases h : t.start ≤ e ∧ e ≤ t.stop+t.zeros
    · rw [ite_eq_left h]
      obtain ⟨s,inside,is⟩ | ⟨no,is⟩ := template t tls h.1 h.2 <;> obtain ⟨s',inside',rfl⟩ | ⟨no',rfl⟩ := from_
      · rw [is,same_template inside inside']
      · exact absurd inside (no' s)
      · exact absurd inside' (no s')
      · rw [is]
    · rw [ite_eq_right h]
      have none_ := outside (by rintro _ e'; cases tls.symm.trans e'; exact h)
      obtain ⟨s',inside',_⟩ | ⟨_,rfl⟩ := from_
      · exact absurd inside' (none_ s')
      · simp [around,begins]

open PeLink PeLink.Meaning in
/-- **What `ready_of` asks of `target_section`**, for a symbol in an output section of a link without a script. -/
theorem sections_right {l : Link} {out : Output} {im : Image} {g : Nat} {q : Fixup} {m : Meant} {p : bald_pe_write_prepare.Prepared} {machine kind : Std.U16}
    (script : p.script_outputs.val = [])
    (housed : ∀ target rule, FieldSection.Stands target m → l.rule? q = .ok (some rule) → sectional rule = true → target.rva ≠ 0#u64 ∧ PlanRun.Housed target)
    (moves : ∀ rule n, l.rule? q = .ok (some rule) → sectional rule = true → l.referent g q.target ≠ .ok (.number n))
    (laid : ∀ (target : PlanRun.Target) o place sec e, FieldSection.Stands target m → target.kind = .Image (some o) → bald_pe_write_prepare.Prepared.canonical p o = ok place →
      p.outsecs.val[place.val]? = some sec → Spot l im g q e → Laid out p target.rva.val e sec) :
    ∀ target o k, FieldSection.Stands target m → bald_pe_relocation_routing.target_section target p machine kind = ok (.Ok (o,k)) →
      ∀ rule, l.rule? q = .ok (some rule) → sectional rule = true → ∀ u c, l.target out im g q = .ok (u,c) →
        (if PlanRun.fixed target then none else o.map fun v => (target.rva.val : Int)-v.val) = u.origin ∧ k.map (·.val) = u.number := by
  intro target o k stands run rule known sect u c there
  obtain ⟨away,out',is⟩ := housed target rule stands known sect
  obtain ⟨place,sec,canon,at_,home⟩ := section_home is away script run
  obtain ⟨e,spot,origin,number⟩ := claimed there fun n => moves rule n known sect
  rw [origin,number,ite_eq_right (by simp [PlanRun.fixed,is])]
  exact home_right home (laid target out' place sec e stands is canon at_ spot)

#print axioms section_home
#print axioms sections_right
#print axioms claimed
#print axioms home_right
end FieldHome
