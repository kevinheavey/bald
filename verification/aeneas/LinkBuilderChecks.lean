import LinkBuilderCallbacks
import LinkBuilderFile
import LinkBuilderIteration
import LinkMutationChecks

/-! The normal history does not exercise every bad header, missing
field or aliased callback. Make each corresponding program fail. -/
namespace LinkPatch.Builder
open Mutation

section
open Callbacks

#guard (ready {closures with compare := closures.compare.edit 2 "_13" (.other "&(*_1._1)")}).isNone
#guard (ready {closures with compare := closures.compare.edit 3 "_15" (.other "&(*_1._3)")}).isNone
#guard (ready {closures with table := closures.table.redirect 8 (branch "_15" 10 9)}).isNone
#guard (ready {closures with table := closures.table.edit 4 "_13" (.other "&(*_1._4)")}).isNone
#guard (ready {closures with sectionNote := closures.windowNote}).isNone
#guard (ready {closures with windowChanged := closures.sectionChanged}).isNone
#guard (ready {closures with aggregate := closures.policy}).isNone
#guard (ready {closures with windowOff := closures.windowOff.edit 0 "_4" (.use (.copy "_3" .usize))}).isNone

end

section
open File

#guard (File.read (program.redirect 1 (branch "_7" 3 3))).isNone
#guard (File.read (program.edit 9 "_29" (.other "&_9.sechash"))).isNone
#guard (File.read (program.redirect 11 (checked "_17" 12 12))).isNone
#guard (shape (program.redirect 19 (branch "_36" 21 21))).isNone
#guard (shape (program.edit 21 "_43" (.use (.copy "_9.strtab_hash" .u64)))).isNone
#guard (shape (program.edit 30 "_58" (.use (.copy "_9.branch_hash" .u64)))).isNone
#guard (launch (program.redirect 43 (checked "_78" 44 44))).isNone
#guard (finish (program.edit 223 "_1027" (.use (.bool true)))).isNone
#guard (finish (program.edit 387 "_1280" (.use (.move "_64" .other)))).isNone

end

section
open Iteration

#guard (advance (program.redirect 604 (checked "_97" 605 605))).isNone
#guard (advance (program.edit 613 "_110" (.binary (.add .panic)
  (.copy "_74" .usize) (.int .usize 8)))).isNone
#guard (choose (program.edit 614 "_114" (.use (.int .usize 4)))).isNone
#guard (choose (program.edit 614 "_117" (.other "&_9.sechash"))).isNone
#guard (choose (program.edit 616 "_125" (.other "&_9.sechash"))).isNone
#guard (choose (program.edit 617 "_136" (.other "&_9.deletions"))).isNone
#guard (choose (program.edit 617 "_144" (.other "&_9.eh_shndx"))).isNone
#guard (choose (program.redirect 625 (branch "_149" 627 626))).isNone
#guard (offsets (program.edit 640 "_176" (.use (.copy "_157.section" .other)))).isNone
#guard (offsets (program.redirect 643 (present "_192" 644 644))).isNone
#guard (copy (program.redirect 646 (present "_197" 698 647))).isNone
#guard (copy (program.redirect 698 (branch "_257" 721 721))).isNone
#guard (copy (program.edit 722 "_285" (.other "&mut _64"))).isNone
#guard (copy (program.edit 723 "(*_284)" (.use (.bool false)))).isNone
#guard (copy (program.edit 723 "_293" (.use (.copy "_191" .u64)))).isNone
#guard (copy (program.edit 728 "_287" (.use (.move "_289" .other)))).isNone
#guard (copy (program.redirect 930 (.jump 54))).isNone

end

end LinkPatch.Builder
