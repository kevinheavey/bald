import LinkMutationFinish

/-! Perturb the extracted operands and control flow independently. -/
namespace LinkPatch.Mutation
open Aeneas.Control Commit

def Code.edit (c : Code) (pc : Nat) (p : String) (rhs : Data.Rhs) : Code :=
  {c with data := c.data.withRow pc (((c.data.row? pc).getD []).map fun w =>
    if w.place == p then {w with value := rhs} else w)}

def Code.redirect (c : Code) (pc : Nat) (exit : Exit) : Code :=
  {c with ctrl := c.ctrl.modify pc fun b => b.map fun (x : Block) => {x with exit}}

-- Stage a different file or proceed despite a staging failure.
#guard (stage (commit.edit 14 "_31" (.other "&_7"))).isNone
#guard (stage (commit.redirect 16 (checked "_27" 17 17))).isNone
-- Ask about a different file, or write to one that has changed.
#guard (submit (commit.edit 18 "_42" (.other "&_9"))).isNone
#guard (submit (commit.redirect 20 (branch "_37" 33 33))).isNone
#guard (submit (commit.redirect 20 (branch "_37" 33 21))).isNone
-- Submit a different mapping, metadata or count.
#guard (submit (commit.edit 38 "_80" (.other "&mut _8"))).isNone
#guard (submit (commit.edit 40 "_81" (.other "&(*_82) with_metadata(read _78.metadata)"))).isNone
#guard (submit (commit.edit 42 "_90" (.binary (.mul .panic) (.copy "_88" .usize)
  (.int .usize 3)))).isNone
-- Repeat a completed write, skip the fallback, or leave an operation out of the list.
#guard (choose (commit.redirect 168 (branch "_113" 170 169))).isNone
#guard (choose (commit.edit 168 "_113" (.use (.bool true)))).isNone
#guard (parallel (commit.redirect 169 (.jump 170))).isNone
#guard (parallel (commit.redirect 169 (.jump 45))).isNone
#guard (sequential (commit.redirect 170 (.jump 174))).isNone
#guard (sequential (commit.edit 172 "_119" (.other "&_14"))).isNone
#guard (sequential (commit.edit 174 "_125" (.other "&_14"))).isNone
#guard (sequential (commit.redirect 175 (.jump 47))).isNone
-- Copy to the wrong range, fill the wrong one, or omit a dirty interval.
#guard (copyWindow (writer.edit 5 "_13" (.other "&(*_3)"))).isNone
#guard (copyWindow (writer.edit 10 "_14" (.call "bald_output_patch_windows::{bald_output_patch_windows::Slack<'_0>}::refill"
  [.move "_15" .other,.move "_16" .other,.move "_20" .usize,.move "_17" .usize]))).isNone
#guard (copyWindow (writer.redirect 5 (.jump 11))).isNone
#guard (recordWindow (recorder.edit 6 "_6" (.array [.move "_7" .other,.move "_7" .other]))).isNone
#guard (recordWindow (recorder.redirect 2 (.jump 7))).isNone
-- Use the wrong subrange or source, omit a streamed copy, list a
-- different range, repeat a section or skip the enclosing slot.
#guard (gaps (writer.edit 12 "_26" (.other "&(*_3)"))).isNone
#guard (gaps (writer.redirect 16 (casesOf "_28" 17 17))).isNone
#guard (stream (writer.edit 23 "_36" (.other "&mut _2"))).isNone
#guard (stream (writer.edit 23 "_39" (.other "&(*_23)"))).isNone
#guard (stream (writer.edit 26 "_42" (.other "&(*_23)"))).isNone
#guard (stream (writer.redirect 26 (.jump 28))).isNone
#guard (stream (writer.redirect 28 (.jump 17))).isNone
#guard (exhausted (writer.edit 21 "_43" (.call "bald_output_patch_windows::{bald_output_patch_windows::Slack<'_0>}::refill"
  [.move "_44" .other,.move "_45" .other,.move "_49" .usize,.move "_46" .usize]))).isNone
#guard (exhausted (writer.redirect 22 (.jump 15))).isNone
#guard (recordGaps (recorder.edit 8 "_20" (.other "&(*_2)"))).isNone
#guard (recordGaps (recorder.edit 16 "_24" (.array [.move "_25" .other,.move "_25" .other]))).isNone
#guard (recordGaps (recorder.redirect 11 (.jump 17))).isNone
#guard (target (interval.edit 0 "_3" (.use (.move "_2.1" .other)))).isNone
#guard (equalSlot (fill.edit 0 "_5" (.binary .lt (.move "_6" .usize) (.move "_7" .usize)))).isNone
-- Rewrite a window in pass two or commit a failed timestamp update.
#guard (rewrites (commit.redirect 145 (.jump 122))).isNone
#guard (finish (commit.redirect 95 (checked "_222" 96 96))).isNone
#guard (finish (commit.edit 89 "_225" (.other "&_7"))).isNone

end LinkPatch.Mutation
