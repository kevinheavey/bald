import LinkMutationChecks
import LinkMutationOpen
import LinkMutationStage
import LinkMutationPublish

/-! Change one operand or edge in the checked paths. Each example
leaves the unmodified extracted functions available as controls. -/
namespace LinkPatch.Mutation
open Aeneas.Control

section
open Open

-- A failed open enters commit, or commit gets a different transaction.
#guard (wrapper (entry.redirect 2 (checked "_9" 3 3))).isNone
#guard (wrapper (entry.edit 4 "_17" (.other "&(*_2)"))).isNone
-- Change the file mapped, the plan validated, a failure edge or the
-- map bundled with the plan after validation.
#guard (descriptor (image.edit 9 "_22" (.other "&_1"))).isNone
#guard (headers (image.edit 22 "_45" (.other "&(*_1)"))).isNone
#guard (headers (image.redirect 24 (checked "_39" 25 25))).isNone
#guard (bundle (image.edit 27 "_52" (.use (.move "_3" .other)))).isNone

end

section
open Stage

-- Substitute a file, skip the lease, ignore a veto or invert the
-- test for rename success. Track the old name after it has moved.
#guard (wrapper (entry.edit 0 "_6" (.other "&(*_1)"))).isNone
#guard (lease (stage.edit 0 "_6" (.use (.bool false)))).isNone
#guard (lease (stage.edit 1 "_9" (.other "&(*_1)"))).isNone
#guard (lease (stage.redirect 25 (branch "_29" 26 26))).isNone
#guard (reserve (stage.redirect 28 (checked "_49" 29 29))).isNone
#guard (rename (stage.redirect 39 (branch "_66" 71 40))).isNone
#guard (working (stage.redirect 44 (checked "_71" 45 45))).isNone
#guard (working (stage.edit 49 "_94" (.use (.move "_1" .other)))).isNone

end

section
open Publish

-- Pass something other than the proof about the staged file.
#guard (patch (mode.edit 76 "_66" (.other "&(*_5)"))).isNone
-- Change publication's transaction, the returned dirty argument,
-- the error test, the discard path, digest input, or cache plan.
#guard (forward (publish.edit 0 "_8" (.other "&(*_1._3)")) preserve).isNone
#guard (forward (publish.edit 2 "_10" (.other "&(*_1._3)")) preserve).isNone
#guard (forward publish (preserve.edit 0 "_0" (.use (.move "_3" .other)))).isNone
#guard (patch (mode.redirect 79 (branch "_84" 83 80))).isNone
#guard (patch (mode.edit 80 "_88" (.other "&(*_5)"))).isNone
#guard (rejected (mode.redirect 111 (.jump 116))).isNone
#guard (digests (mode.edit 88 "_101" (.other "&_61"))).isNone
#guard (accepted (mode.edit 94 "_113" (.other "&_2"))).isNone

end
end LinkPatch.Mutation
