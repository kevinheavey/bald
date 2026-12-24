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
#guard (shape (program.edit 36 "_64" (.use (.copy "_9.branch_hash" .u64)))).isNone
#guard (shape (program.redirect 25 (branch "_47" 32 26))).isNone
#guard (shape (program.edit 27 "_49" (.other "&(*_20) with_metadata(read _20.metadata)"))).isNone
#guard (shape (program.redirect 28 (branch "_48" 31 29))).isNone
#guard (launch (program.redirect 49 (checked "_84" 50 50))).isNone
#guard (finish (program.edit 239 "_1049" (.use (.bool true)))).isNone
#guard (finish (program.edit 403 "_1302" (.use (.move "_70" .other)))).isNone

end

section
open Iteration

#guard (advance (program.redirect 620 (checked "_103" 621 621))).isNone
#guard (advance (program.edit 629 "_116" (.binary (.add .panic)
  (.copy "_80" .usize) (.int .usize 8)))).isNone
#guard (choose (program.edit 630 "_120" (.use (.int .usize 4)))).isNone
#guard (choose (program.edit 630 "_123" (.other "&_9.sechash"))).isNone
#guard (choose (program.edit 632 "_131" (.other "&_9.sechash"))).isNone
#guard (choose (program.edit 633 "_142" (.other "&_9.deletions"))).isNone
#guard (choose (program.edit 633 "_150" (.other "&_9.eh_shndx"))).isNone
#guard (choose (program.redirect 641 (branch "_155" 643 642))).isNone
#guard (offsets (program.edit 656 "_182" (.use (.copy "_163.section" .other)))).isNone
#guard (offsets (program.redirect 659 (present "_198" 660 660))).isNone
#guard (copy (program.redirect 662 (present "_203" 714 663))).isNone
#guard (copy (program.redirect 714 (branch "_263" 737 737))).isNone
#guard (copy (program.edit 738 "_291" (.other "&mut _70"))).isNone
#guard (copy (program.edit 739 "(*_290)" (.use (.bool false)))).isNone
#guard (copy (program.edit 739 "_299" (.use (.copy "_197" .u64)))).isNone
#guard (copy (program.edit 744 "_293" (.use (.move "_295" .other)))).isNone
#guard (copy (program.redirect 946 (.jump 60))).isNone

end

end LinkPatch.Builder
