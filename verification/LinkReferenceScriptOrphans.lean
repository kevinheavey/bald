import LinkObjects

/-! A matching output name absorbs otherwise unclaimed inputs at the
end of its body, after the user's symbols and data. COMMON uses .bss as
its default output while keeping its distinct input spelling. -/
namespace LinkReference.Packing.ScriptOrphans
open LinkObjects Relr.Dynamic

def destination (x : Merge.Input) :=
  if x.index == Script.commonIndex then ".bss" else Script.spelling x

def unclaimed (cs : List Script.Command) (xs : List Merge.Input) :=
  let index := Script.Index.rules (cs.flatMap Script.Command.body)
  xs.filter fun x => !Script.Index.matchesInput index x

def table (cs : List Script.Command) (xs : List Merge.Input) :=
  Script.Index.inputs destination (unclaimed cs xs)

theorem remaining (cs : List Script.Command) (xs : List Merge.Input) (n : String)
    (x : Merge.Input) :
    x ∈ (table cs xs)[n]?.getD [] ↔
      x ∈ xs ∧ (∀ c ∈ cs, ∀ a ∈ c.body, Script.accepts x a = false) ∧ destination x = n := by
  have same : unclaimed cs xs = Script.unclaimed cs xs := by
    simp only [unclaimed,Script.Index.matched,Script.unclaimed,List.any_flatMap,Script.claims]
  rw [table,same,Script.Index.bucket,List.mem_filter,Script.omitted,beq_iff_eq,and_assoc]

def extend (cs : List Script.Command) (xs : List Merge.Input) :=
  let rest := table cs xs
  if rest.isEmpty then cs else cs.map fun c =>
    let extras := rest[c.name]?.getD []
    if c.assignment.isSome || extras.isEmpty then c else
    let scope := Script.Scope.residual (extras.map Script.Insert.slot)
    let names := if c.name == ".bss" then [".bss","COMMON"] else [c.name]
    let sel : Script.Selector := {patterns := names.map Script.Pattern.exact, scope := some scope}
    {c with body := c.body ++ [.select sel]}

theorem common (opt : LinkOptions) (c : LinkResolve.Common) :
    let x := (commonPart opt c).scriptInput
    x.file = c.key ∧ x.index = Script.commonIndex ∧ Script.spelling x = "COMMON" ∧
      x.align = max 1 c.alignment ∧ x.size = c.size ∧ x.kind = 8 ∧ destination x = ".bss" := by
  have hi : (0xfff2 + LinkIndex.stride * c.key) / LinkIndex.stride = c.key := by unfold LinkIndex.stride; omega
  have lo : (0xfff2 + LinkIndex.stride * c.key) % LinkIndex.stride = 0xfff2 := by unfold LinkIndex.stride; omega
  simp only [commonPart,LinkResolve.Common.defn,Part.scriptInput,shnCommon,hi,lo]
  repeat first | constructor | rfl

end LinkReference.Packing.ScriptOrphans
