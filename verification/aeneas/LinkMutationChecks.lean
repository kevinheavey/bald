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
#guard (stage (commit.edit 14 "_30" (.other "&_6"))).isNone
#guard (stage (commit.redirect 16 (checked "_26" 17 17))).isNone
-- Submit a different mapping, metadata or count.
#guard (submit (commit.edit 22 "_55" (.other "&mut _7"))).isNone
#guard (submit (commit.edit 24 "_56" (.other "&(*_57) with_metadata(read _53.metadata)"))).isNone
#guard (submit (commit.edit 26 "_65" (.binary (.mul .panic) (.copy "_63" .usize)
  (.int .usize 3)))).isNone
-- Repeat a completed write, skip the fallback, or omit a dirty interval.
#guard (choose (commit.redirect 152 (branch "_87" 159 153))).isNone
#guard (choose (commit.edit 152 "_87" (.use (.bool true)))).isNone
#guard (parallel (commit.edit 157 "_90" (.array [.move "_91" .other,.move "_91" .other]))).isNone
#guard (sequential (commit.edit 163 "_107" (.other "&(*_2)"))).isNone
#guard (sequential (commit.edit 169 "_110" (.construct "()" none
  [.move "_111" .other,.move "_118" .usize,.move "_115" .usize]))).isNone
-- Use the wrong subrange or source, omit a streamed copy, dirty a
-- different range, repeat a section or skip the enclosing slot.
#guard (gaps (commit.edit 176 "_133" (.other "&_13"))).isNone
#guard (gaps (commit.redirect 180 (casesOf "_135" 181 181))).isNone
#guard (stream (commit.edit 193 "_145" (.other "&mut _7"))).isNone
#guard (stream (commit.edit 194 "_148" (.other "&_130"))).isNone
#guard (stream (commit.edit 197 "_151" (.other "&_130"))).isNone
#guard (stream (commit.edit 198 "_149" (.other "&_140"))).isNone
#guard (stream (commit.redirect 197 (.jump 199))).isNone
#guard (stream (commit.edit 199 "_156" (.other "&_130"))).isNone
#guard (stream (commit.redirect 202 (.jump 29))).isNone
#guard (exhausted (commit.edit 186 "_159" (.construct "()" none
  [.move "_160" .other,.move "_167" .usize,.move "_164" .usize]))).isNone
#guard (exhausted (commit.edit 191 "_172" (.array [.move "_173" .other,.move "_173" .other]))).isNone
#guard (exhausted (commit.redirect 192 (.jump 179))).isNone
#guard (equalSlot (fill.edit 0 "_6" (.binary .lt (.move "_7" .usize) (.move "_8" .usize)))).isNone
-- Rewrite a window in pass two or commit a failed timestamp update.
#guard (rewrites (commit.redirect 129 (.jump 106))).isNone
#guard (finish (commit.redirect 79 (checked "_342" 80 80))).isNone
#guard (finish (commit.edit 73 "_345" (.other "&_6"))).isNone

end LinkPatch.Mutation
