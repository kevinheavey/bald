import KindValidate

/-! Pair each independent Boolean check with its exact public
diagnostic. This retains the order and wording of all thirteen slots. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
namespace Wasm.Kind.Link

abbrev Slot := Bool × Str

def labels : List Str :=
  [toStr "--compress-relocations is incompatible with output debug information. Please pass --strip-debug or --strip-all",
   toStr "-shared and -pie may not be used together",toStr "no output file specified",
   toStr "--import-table and --export-table may not be used together",
   toStr "entry point specified for relocatable output file",
   toStr "-r and --gc-sections may not be used together",
   toStr "-r -and --compress-relocations may not be used together",
   toStr "-r -and --undefined may not be used together",toStr "-r and -pie may not be used together",
   toStr "-r and --shared-memory may not be used together",toStr "-r and --global-base may not by used together",
   toStr "--global-base may not be used with -shared/-pie",
   toStr "--table-base may not be used with -shared/-pie"]

def slots (e : Errors) := (conditions e.options e.output e.table_conflict).zip labels

def tableOf (e : Errors) : Array Slot 13#usize :=
  Array.make 13#usize (slots e) (by rfl)

theorem slotValue (e : Errors) : (tableOf e).val = slots e := by
  rfl

theorem gcReloc (o : LinkOptions) (q : Requests) :
    (q.relocatable && gc o q) = (q.relocatable && (o.gc == some true)) := by
  cases r : q.relocatable <;> cases g : o.gc <;> simp [gc,r,g]

private theorem whenB (a b : Bool) :
    (if a then ok b else ok false) = ok (a && b) := by
  cases a <;> rfl

theorem rules (e : Errors) : e.rules = ok (tableOf e) := by
  simp only [Errors.rules,(requested e.output).2.2,strip_eq,named,collects,
    whenB,bind_ok,gcReloc]
  cases pic : prefer e.output <;> simp [tableOf,slots,labels,conditions,pic,compression,toStrChunks_eq]

theorem mask (o : LinkOptions) (q : Requests) (t : table.Configured) :
    let e : Errors := ⟨o,q,ambiguous t⟩
    e.rules = ok (tableOf e) ∧
    (tableOf e).val.map Prod.fst = conditions o q (ambiguous t) ∧
    (tableOf e).val.map Prod.snd = labels ∧
    (tableOf e).val.any Prod.fst = reject o q t := by
  intro e
  rw [rules,slotValue,← active]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms slotValue
#print axioms rules
#print axioms mask

end Wasm.Kind.Link
