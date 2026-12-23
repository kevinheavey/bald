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
#guard (submit (commit.edit 37 "_77" (.other "&mut _8"))).isNone
#guard (submit (commit.edit 39 "_78" (.other "&(*_79) with_metadata(read _75.metadata)"))).isNone
#guard (submit (commit.edit 41 "_87" (.binary (.mul .panic) (.copy "_85" .usize)
  (.int .usize 3)))).isNone
-- Repeat a completed write, skip the fallback, or omit a dirty interval.
#guard (choose (commit.redirect 167 (branch "_109" 174 168))).isNone
#guard (choose (commit.edit 167 "_109" (.use (.bool true)))).isNone
#guard (parallel (commit.edit 172 "_112" (.array [.move "_113" .other,.move "_113" .other]))).isNone
#guard (sequential (commit.edit 178 "_129" (.other "&(*_2)"))).isNone
#guard (sequential (commit.edit 184 "_132" (.construct "()" none
  [.move "_133" .other,.move "_140" .usize,.move "_137" .usize]))).isNone
-- Use the wrong subrange or source, omit a streamed copy, dirty a
-- different range, repeat a section or skip the enclosing slot.
#guard (gaps (commit.edit 191 "_155" (.other "&_14"))).isNone
#guard (gaps (commit.redirect 195 (casesOf "_157" 196 196))).isNone
#guard (stream (commit.edit 208 "_167" (.other "&mut _8"))).isNone
#guard (stream (commit.edit 209 "_170" (.other "&_152"))).isNone
#guard (stream (commit.edit 212 "_173" (.other "&_152"))).isNone
#guard (stream (commit.edit 213 "_171" (.other "&_162"))).isNone
#guard (stream (commit.redirect 212 (.jump 214))).isNone
#guard (stream (commit.edit 214 "_178" (.other "&_152"))).isNone
#guard (stream (commit.redirect 217 (.jump 44))).isNone
#guard (exhausted (commit.edit 201 "_181" (.construct "()" none
  [.move "_182" .other,.move "_189" .usize,.move "_186" .usize]))).isNone
#guard (exhausted (commit.edit 206 "_194" (.array [.move "_195" .other,.move "_195" .other]))).isNone
#guard (exhausted (commit.redirect 207 (.jump 194))).isNone
#guard (equalSlot (fill.edit 0 "_6" (.binary .lt (.move "_7" .usize) (.move "_8" .usize)))).isNone
-- Rewrite a window in pass two or commit a failed timestamp update.
#guard (rewrites (commit.redirect 144 (.jump 121))).isNone
#guard (finish (commit.redirect 94 (checked "_364" 95 95))).isNone
#guard (finish (commit.edit 88 "_367" (.other "&_7"))).isNone

end LinkPatch.Mutation
