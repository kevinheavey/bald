import RelrEditAbsent
import RelrEditOffset
import RelrEditRestart

/-! Reopen an accepted file and call the outer Rust RELR rewrite.
The old image and the three new reservations determine the mapping. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader Edit RustDecode decode alloc.vec

namespace Edit

abbrev Extent := Std.U64 × Std.U64 × Std.U64
abbrev Report := core.result.Result (List Rela × Option Extent) String × State × Queue

def report (out : core.result.Result (Vec Rela × Option Extent) String × State × Writes) : Report :=
  (match out.1 with
   | .Ok (rows, extent) => .Ok (rows.val, extent)
   | .Err msg => .Err msg, out.2.1, queue out.2.2)

def updated (st : State) (out : Outcome) : Report :=
  match out with
  | (.Err msg, q) => (.Err msg, st, q)
  | (.Ok (rows, a), q) => (.Ok (rows, some (a.vaddr, a.offset, a.used)), {st with relr := a}, q)

def forecast (image : Image) (st : State) (gone : Std.U64 → Bool) (s : Slice Rela)
    (k : Std.U32) (asked : Bool) (prior : Queue) : TableResult → Report
  | .malformed msg => (.Err msg, st, prior)
  | .absent =>
    if needsTable asked s k then (.Err required, st, prior)
    else (.Ok (s.val, none), st, prior)
  | .found tags sites =>
    let kept := (sites.map (scalar (ty := .U64))).filter (fun x => !gone x)
    updated st (historyResult tags st.relr (locate image st) k prior s.val kept [] prior)

end Edit

set_option maxRecDepth 4096 in
theorem rewriteFile {G : Type} (gn : GoneFn G) (g : G) (gone : Std.U64 → Bool)
    (goneEq : ∀ x, gn.call g x = ok (gone x))
    (input : Slice Std.U8) (safe : ReaderSpec.Safe input.val.length (file input))
    (budget : peak (input.val.length / 8) ≤ Std.Usize.max)
    (st : State) (bounds : AreaRoom st) (s : Slice Rela) (k : Std.U32) (asked : Bool) (w : Writes)
    (room : ∀ slots xs, ReaderSpec.table input.val.length (file input) = .found slots xs →
      EditRoom slots xs.length s.val.length w.bytes.val.length) :
    reopen input ⦃ r => ∃ image, r = some image ∧
      decode.rewrite gn image st g s k asked w ⦃ out => report out =
        Edit.forecast (imageFromBytes input) st gone s k asked (queue w)
          (expectedTable (imageFromBytes input)) ⦄ ⦄ := by
  let image := imageFromBytes input
  let fn := decode.rewrite.closure.Insts.CoreOpsFunctionFnTupleU64OptionU64 gn
  have ready := checkpointReady input safe budget
  have mapping (x) : fn.call (image, st) x = ok (locate image st x) :=
    mapped image st x ready.fits bounds
  have resume := restartEdit fn (core.ops.function.FnShared gn) (image, st) g (locate image st) gone mapping goneEq
    input safe budget st.relr s k w room
  obtain ⟨_, cold, rfl⟩ := returned (coldRead input ready.small ready.ph ready.dyn)
  rw [cold, WP.spec_ok] at resume ⊢
  obtain ⟨_, h, reads⟩ := resume
  cases h
  refine ⟨image, rfl, ?_⟩
  obtain ⟨res, run, _, act⟩ := returned reads
  have agreed := tableLookup image ready.fits ready.room
  rw [run, WP.spec_ok] at agreed
  rw [← agreed]
  unfold decode.rewrite
  rw [run, bind_ok]
  rcases res with (_ | ⟨t⟩) | msg
  · have err := requiredMessage
    unfold required at err
    obtain ⟨v, copied, eq⟩ := returned (alloc.slice.Slice.to_vec_spec Rela.Insts.CoreCloneClone s
      (by intros; rfl))
    have same : v.val = s.val := congrArg Slice.val eq.symm
    cases yes : needsTable asked s k <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch, withoutTable, yes,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        toStrChunks_eq, String.join, err, copied, report, describe, Edit.forecast, same, required]
  · obtain ⟨⟨res, v⟩, edit, exactPlan⟩ := returned (act t rfl)
    have places : (values t.places).map (scalar (ty := .U64)) = t.places.val := by
      simp [values, List.map_map, Function.comp_def, asScalar]
    unfold image at exactPlan
    simp only [describe, Edit.forecast, places, ← historyEq, ← exactPlan]
    unfold fn at edit
    rcases res with ⟨rows, a⟩ | msg <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch, edit,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Area.impl.offset, Area.impl.vaddr, Area.impl.used, report, updated, Edit.observe]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, report,
      Edit.forecast, describe]

#print axioms rewriteFile
#print axioms bald_elf_relr.decode.rewrite
end Relr.Extracted
