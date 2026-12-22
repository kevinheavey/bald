import Straight
import ArgsBrackets

/-! One archive bracket, from any state: GNU's nesting, LLD's flat groups,
the group numbers operands carry, laziness and the first LLD complaint. -/
open Aeneas Aeneas.Std Result bald_args_brackets
set_option linter.unusedSimpArgs false
namespace ArchiveBrackets

def opens : Bracket → Bool
  | .StartGroup | .StartLib => true
  | .EndGroup | .EndLib => false

def library : Bracket → Bool
  | .StartLib | .EndLib => true
  | .StartGroup | .EndGroup => false

def inGroup : Position → Bool
  | .Group | .LibraryGroup => true
  | .Outside | .UngroupedLibrary => false

def inLibrary : Position → Bool
  | .LibraryGroup | .UngroupedLibrary => true
  | .Outside | .Group => false

/-- Whether an operand after the brackets so far belongs to a group. -/
def grouped (s : InputGroups) : Bool :=
  match s.grouping with
  | .Gnu depth => decide (depth.val ≠ 0)
  | .Lld => inGroup s.lld.position

/-- An opening bracket outside any group takes a new number. -/
def numbers (s : InputGroups) (e : Bracket) : Bool := opens e && !grouped s

/-- The two failures that leave the state as it was. -/
def exhausted (s : InputGroups) (e : Bracket) : Option Str :=
  if numbers s e ∧ s.ordinal.val = Std.U32.max then some (toStr "too many archive groups")
  else match s.grouping, e with
    | .Gnu depth, .StartGroup =>
      if depth.val = Std.U32.max then some (toStr "archive groups nested too deeply") else none
    | _, _ => none

/-- A GNU group cannot end before one began. -/
def stray (s : InputGroups) (e : Bracket) : Bool :=
  match s.grouping, e with
  | .Gnu depth, .EndGroup => decide (depth.val = 0)
  | _, _ => false

def nesting (depth : Nat) : Bracket → Nat
  | .StartGroup => depth + 1
  | .EndGroup => depth - 1
  | .StartLib | .EndLib => depth

/-- LLD's complaint about this bracket. -/
def complaint (p : Position) : Bracket → Option Str
  | .StartGroup => if inGroup p then some (toStr "nested --start-group") else none
  | .EndGroup => if inGroup p then none else some (toStr "stray --end-group")
  | .StartLib =>
    if inLibrary p then some (toStr "nested --start-lib")
    else if inGroup p then some (toStr "may not nest --start-lib in --start-group") else none
  | .EndLib => if inLibrary p then none else some (toStr "stray --end-lib")

structure Moved (s t : InputGroups) (e : Bracket) : Prop where
  number : t.ordinal.val = s.ordinal.val + if numbers s e then 1 else 0
  mode : match s.grouping, t.grouping with
    | .Gnu before, .Gnu after => after.val = nesting before.val e
    | .Lld, .Lld => inGroup t.lld.position = opens e
    | _, _ => False
  lazy : InputGroups.lazy t =
    ok (if library e then opens e else s.coff_lazy.getD (inLibrary s.lld.position))
  group : InputGroups.group t = ok (if grouped t then t.ordinal else 0#u32)
  operand : InputGroups.operand_group t = ok (if grouped t then t.ordinal else match s.grouping with
    | .Gnu _ => if library e then (if opens e then t.ordinal else 0#u32)
      else if s.coff_lazy.getD (inLibrary s.lld.position) then t.ordinal else 0#u32
    | .Lld => 0#u32)
  error : ∃ prior, InputGroups.lld_error s = ok prior ∧
    InputGroups.lld_error t = ok (prior.or (complaint s.lld.position e))

private theorem succ (x : Std.U32) :
    (x.val = Std.U32.max ∧ U32.checked_add x 1#u32 = none) ∨
      ∃ y : Std.U32, x.val ≠ Std.U32.max ∧ y.val = x.val + 1 ∧ U32.checked_add x 1#u32 = some y := by
  have spec := Std.U32.checked_add_bv_spec x 1#u32
  cases h : U32.checked_add x 1#u32 with
  | none =>
    rw [h] at spec
    exact .inl ⟨by scalar_tac,rfl⟩
  | some y =>
    rw [h] at spec
    exact .inr ⟨y,by scalar_tac,by scalar_tac,rfl⟩

private theorem pred (x : Std.U32) (h : x.val ≠ 0) :
    ∃ y : Std.U32, y.val = x.val - 1 ∧ x - 1#u32 = ok y ∧ Std.U32.wrapping_sub x 1#u32 = y := by
  obtain ⟨y,run,wrap,value⟩ := Straight.minus32 x 1#u32 (by scalar_tac)
  exact ⟨y,value,run,wrap⟩

private def next (p : Position) : Bracket → Position
  | .StartLib => .LibraryGroup
  | .EndLib => .Outside
  | .StartGroup => if inLibrary p then .LibraryGroup else .Group
  | .EndGroup => if inLibrary p then .UngroupedLibrary else .Outside

private def fault (p : Position) : Bracket → Option bald_args_brackets.Error
  | .StartGroup => if inGroup p then some .NestedGroup else none
  | .EndGroup => if inGroup p then none else some .StrayEndGroup
  | .StartLib => if inLibrary p then some .NestedLib else if inGroup p then some .LibInGroup else none
  | .EndLib => if inLibrary p then none else some .StrayEndLib

private theorem lld_step (b : LldBrackets) (e : Bracket) : ∃ t, LldBrackets.advance b e = ok t ∧
    t.position = next b.position e ∧ t.first_error = b.first_error.or (fault b.position e) := by
  obtain ⟨p,first,open_,lib⟩ := b
  cases first <;> cases open_ <;> cases p <;> cases e <;>
    simp [LldBrackets.advance,Position.grouped,Position.lazy,next,fault,inGroup,inLibrary,core.option.Option.or]

private theorem position_grouped (p : Position) : Position.grouped p = ok (inGroup p) := by cases p <;> rfl
private theorem position_lazy (p : Position) : Position.lazy p = ok (inLibrary p) := by cases p <;> rfl

private theorem is_grouped (s : InputGroups) : InputGroups.grouped s = ok (grouped s) := by
  obtain ⟨g,n,b,c⟩ := s
  cases g with
  | Lld => exact position_grouped _
  | Gnu d =>
    change ok (d != 0#u32) = ok (decide (d.val ≠ 0))
    congr 1

private def said : bald_args_brackets.Error → Str
  | .NestedGroup => toStr "nested --start-group"
  | .StrayEndGroup => toStr "stray --end-group"
  | .NestedLib => toStr "nested --start-lib"
  | .LibInGroup => toStr "may not nest --start-lib in --start-group"
  | .StrayEndLib => toStr "stray --end-lib"

private theorem message (b : LldBrackets) : LldBrackets.error b = ok (b.first_error.map said) := by
  obtain ⟨p,first,open_,lib⟩ := b
  cases first with
  | none => simp [LldBrackets.error,core.option.Option.map]
  | some e =>
    cases e <;> simp [LldBrackets.error,core.option.Option.map,said,Error.message,
      P.Insts.CoreOpsFunctionFnOnceTupleErrorSharedStaticStr.call_once]

private theorem moved {s t : InputGroups} {e : Bracket}
    (number : t.ordinal.val = s.ordinal.val + if numbers s e then 1 else 0)
    (mode : match s.grouping, t.grouping with
      | .Gnu before, .Gnu after => after.val = nesting before.val e
      | .Lld, .Lld => True
      | _, _ => False)
    (position : t.lld.position = next s.lld.position e)
    (error : t.lld.first_error = s.lld.first_error.or (fault s.lld.position e))
    (coff : t.coff_lazy = if library e then none else s.coff_lazy) : Moved s t e := by
  have lazy : InputGroups.lazy t =
      ok (if library e then opens e else s.coff_lazy.getD (inLibrary s.lld.position)) := by
    simp only [InputGroups.lazy,position_lazy,bind_ok,position,coff]
    cases e <;> cases s.lld.position <;> cases s.coff_lazy <;> rfl
  have group : InputGroups.group t = ok (if grouped t then t.ordinal else 0#u32) := by
    simp only [InputGroups.group,is_grouped,bind_ok]
    cases grouped t <;> rfl
  refine ⟨number,?_,lazy,group,?_,?_⟩
  · obtain ⟨g,n,b,c⟩ := s
    obtain ⟨g',n',b',c'⟩ := t
    cases g <;> cases g' <;> simp only at mode position ⊢
    · exact mode
    · rw [position]
      cases e <;> cases b.position <;> rfl
  · have mode' : (∃ a b, s.grouping = .Gnu a ∧ t.grouping = .Gnu b) ∨ (s.grouping = .Lld ∧ t.grouping = .Lld) := by
      cases h : s.grouping <;> cases h' : t.grouping <;> simp [h,h'] at mode ⊢
    rcases mode' with ⟨a,b,gs,gt⟩|⟨gs,gt⟩
    · have shape : InputGroups.operand_group t =
          (do let b ← InputGroups.lazy t; if b then ok t.ordinal else InputGroups.group t) := by
        obtain ⟨g',n',b',c'⟩ := t
        obtain rfl : g' = .Gnu b := gt
        simp [InputGroups.operand_group,scan.Ordinal.get]
      simp only [shape,gs,lazy,group,bind_ok]
      cases library e <;> cases opens e <;> cases s.coff_lazy.getD (inLibrary s.lld.position) <;> cases grouped t <;> rfl
    · have shape : InputGroups.operand_group t = InputGroups.group t := by
        obtain ⟨g',n',b',c'⟩ := t
        obtain rfl : g' = .Lld := gt
        simp [InputGroups.operand_group]
      simp only [shape,gs,group]
  · refine ⟨_,message _,(message _).trans ?_⟩
    rw [error]
    cases s.lld.first_error <;> cases e <;> cases s.lld.position <;> rfl

private theorem try_ok {α : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α Str) =
    ok (.Continue a) := by simp [core.result.Result.Insts.CoreOpsTry.branch]

private theorem try_err {α : Type} (e : Str) : ∃ stop,
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Str) = ok (.Break stop) ∧
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame Str) stop =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem allocated (n : Std.U32) :
    scan.Outside.allocate n = match U32.checked_add n 1#u32 with
      | some m => ok (.Ok (),m)
      | none => ok (.Err (toStr "too many archive groups"),n) := by
  obtain ⟨stop,brk,res⟩ := try_err (α := Std.U32) (toStr "too many archive groups")
  simp only [scan.Outside.allocate,lift,bind_ok]
  cases U32.checked_add n 1#u32 <;> simp [core.option.Option.ok_or,try_ok,brk,res]

/-- Every bracket either exhausts a counter and changes nothing, or moves
the state as described. A stray GNU end reports an error and still moves. -/
theorem advance_moves (s : InputGroups) (e : Bracket) :
    match exhausted s e with
    | some why => InputGroups.advance s e = ok (.Err why,s)
    | none => ∃ t, InputGroups.advance s e =
        ok (if stray s e then .Err (toStr "group ended before it began") else .Ok (),t) ∧ Moved s t e := by
  obtain ⟨lb,lld,position,error⟩ := lld_step s.lld e
  obtain ⟨g,n,b,c⟩ := s
  cases e with
  | EndGroup =>
    cases g with
    | Lld => exact ⟨⟨.Lld,n,lb,c⟩,by simp [InputGroups.advance,lld,stray],moved rfl trivial position error rfl⟩
    | Gnu d =>
      by_cases z : d.val = 0
      · have z' : d = 0#u32 := UScalar.eq_of_val_eq z
        exact ⟨⟨.Gnu d,n,lb,c⟩,by simp [InputGroups.advance,lld,stray,z'],
          moved rfl (by simp [nesting,z]) position error rfl⟩
      · obtain ⟨y,value,run,wrap⟩ := pred d z
        have z' : ¬ d = 0#u32 := fun h => z (congrArg UScalar.val h)
        refine ⟨⟨.Gnu y,n,lb,c⟩,?_,moved rfl value position error rfl⟩
        have calm : stray ⟨.Gnu d,n,b,c⟩ .EndGroup = false := decide_eq_false z
        simp only [InputGroups.advance,lld,calm,bind_ok,Bool.false_eq_true,ite_false,z',run,wrap,lift]
  | EndLib =>
    cases g with
    | Lld => exact ⟨⟨.Lld,n,lb,none⟩,by simp [InputGroups.advance,lld,stray],moved rfl trivial position error rfl⟩
    | Gnu d => exact ⟨⟨.Gnu d,n,lb,none⟩,by simp [InputGroups.advance,lld,stray],moved rfl rfl position error rfl⟩
  | StartGroup =>
    cases gr : grouped ⟨g,n,b,c⟩ with
    | true =>
      cases g with
      | Lld =>
        have calm : exhausted ⟨.Lld,n,b,c⟩ .StartGroup = none := by simp [exhausted,numbers,gr]
        rw [calm]
        refine ⟨⟨.Lld,n,lb,c⟩,?_,moved ?_ trivial position error rfl⟩
        · simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,lld,stray]
        · simp [numbers,gr]
      | Gnu d =>
        rcases succ d with ⟨full,add⟩|⟨m,room,step,add⟩
        · have why : exhausted ⟨.Gnu d,n,b,c⟩ .StartGroup = some (toStr "archive groups nested too deeply") := by
            simp [exhausted,numbers,gr,full]
          obtain ⟨stop,brk,res⟩ := try_err (α := Std.U32) (toStr "archive groups nested too deeply")
          rw [why]
          simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,add,lift,core.option.Option.ok_or,brk,res]
        · have calm : exhausted ⟨.Gnu d,n,b,c⟩ .StartGroup = none := by simp [exhausted,numbers,gr,room]
          rw [calm]
          refine ⟨⟨.Gnu m,n,lb,c⟩,?_,moved ?_ step position error rfl⟩
          · simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,lld,stray,add,lift,core.option.Option.ok_or,try_ok]
          · simp [numbers,gr]
    | false =>
      rcases succ n with ⟨full,add⟩|⟨m,room,step,add⟩
      · have why : exhausted ⟨g,n,b,c⟩ .StartGroup = some (toStr "too many archive groups") := by
          simp [exhausted,numbers,opens,gr,full]
        obtain ⟨stop,brk,res⟩ := try_err (α := Unit) (toStr "too many archive groups")
        rw [why]
        simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,allocated,add,brk,res]
      · cases g with
        | Lld =>
          have calm : exhausted ⟨.Lld,n,b,c⟩ .StartGroup = none := by simp [exhausted,room]
          rw [calm]
          refine ⟨⟨.Lld,m,lb,c⟩,?_,moved ?_ trivial position error rfl⟩
          · simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,lld,stray,allocated,add,try_ok]
          · simp [numbers,opens,gr,step]
        | Gnu d =>
          have zero : d.val = 0 := by simpa [grouped] using gr
          rcases succ d with ⟨full,_⟩|⟨k,shallow,deeper,more⟩
          · scalar_tac
          have calm : exhausted ⟨.Gnu d,n,b,c⟩ .StartGroup = none := by simp [exhausted,room,shallow]
          rw [calm]
          refine ⟨⟨.Gnu k,m,lb,c⟩,?_,moved ?_ deeper position error rfl⟩
          · simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,lld,stray,allocated,add,more,lift,
              core.option.Option.ok_or,try_ok]
          · simp [numbers,opens,gr,step]
  | StartLib =>
    cases gr : grouped ⟨g,n,b,c⟩ with
    | true =>
      have calm : exhausted ⟨g,n,b,c⟩ .StartLib = none := by cases g <;> simp [exhausted,numbers,gr]
      rw [calm]
      refine ⟨⟨g,n,lb,none⟩,?_,moved ?_ ?_ position error rfl⟩
      · cases g <;> simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,lld,stray]
      · simp [numbers,gr]
      · cases g <;> trivial
    | false =>
      rcases succ n with ⟨full,add⟩|⟨m,room,step,add⟩
      · have why : exhausted ⟨g,n,b,c⟩ .StartLib = some (toStr "too many archive groups") := by
          simp [exhausted,numbers,opens,gr,full]
        obtain ⟨stop,brk,res⟩ := try_err (α := Unit) (toStr "too many archive groups")
        rw [why]
        simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,allocated,add,brk,res]
      · have calm : exhausted ⟨g,n,b,c⟩ .StartLib = none := by cases g <;> simp [exhausted,room]
        rw [calm]
        refine ⟨⟨g,m,lb,none⟩,?_,moved ?_ ?_ position error rfl⟩
        · cases g <;> simp [InputGroups.advance,scan.InputGroups.outside,is_grouped,gr,lld,stray,allocated,add,try_ok]
        · simp [numbers,opens,gr,step]
        · cases g <;> trivial

#print axioms advance_moves

end ArchiveBrackets
