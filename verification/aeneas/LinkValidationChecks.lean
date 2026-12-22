import LinkValidationDriver
import LinkValidationFiles
import LinkValidationRanges
import LinkValidationWindow
import LinkMutationChecks

/-! Change the Rust program before checking the extracted validation
paths. A successful forecast by itself cannot catch these regressions. -/
namespace LinkPatch.Validation
open Mutation

-- Change an inclusive limit, a conversion failure or the slot width.
#guard (Bounds.checkEnd Bounds.ending (Bounds.bound.edit 0 "_0"
  (.binary .lt (.move "_5" .usize) (.move "_6" .usize)))).isNone
#guard (Bounds.extent (Bounds.output.redirect 4 (checked "_7" 5 5))).isNone
#guard (Bounds.reserve (Bounds.slot.edit 6 "_17" (.use (.move "_20" .usize)))).isNone
#guard (Files.ready Files.outputs (Files.field.edit 0 "_4" (.other "&(*_3).fp"))).isNone

-- Read the wrong section, take the wrong limit or allow a wider slot.
#guard (Window.output (Window.program.edit 204 "_126" (.use (.copy "(*_118).src_off" .usize)))).isNone
#guard (Window.input (Window.program.edit 212 "_140" (.other "&_1"))).isNone
#guard (Window.input (Window.program.redirect 222 (branch "_158" 241 241))).isNone
#guard (Window.destination (Window.program.redirect 243 (branch "_170" 245 244))).isNone
#guard (Window.destination (Window.program.edit 245 "_173" (.other "&two-phase-mut _93"))).isNone
-- Skip a malformed interval, reset the cursor or abandon a pending job.
#guard (Window.start (Window.program.edit 248 "_176" (.use (.int .usize 1)))).isNone
#guard (Window.step (Window.program.redirect 262 (.jump 273))).isNone
#guard (Window.step (Window.program.redirect 264 (.jump 273))).isNone
#guard (Window.step (Window.program.redirect 267 (.jump 273))).isNone
#guard (Window.step (Window.program.edit 273 "_199" (.use (.copy "_185.start" .usize)))).isNone
#guard (Window.push (Window.program.edit 255 "_212" (.use (.copy "(*_118).size" .usize)))).isNone
#guard (Window.push (Window.program.edit 257 "_216" (.use (.copy "_122" .other)))).isNone
#guard (Window.push (Window.program.redirect 581 (.jump 55))).isNone

-- Skip a file, change a comparison, accept an overlap or return an
-- unrelated vector of operations.
#guard (Driver.iterations (Driver.program.redirect 202 (.jump 57))).isNone
#guard (Driver.compare (Driver.key.edit 0 "_4" (.use (.copy "(*_3).end" .usize))) Driver.overlap).isNone
#guard (Driver.compare Driver.key (Driver.overlap.edit 0 "_7" (.use (.int .usize 1)))).isNone
#guard (Driver.order (Driver.program.redirect 137 (branch "_664" 143 143))).isNone
#guard (Driver.finish (Driver.program.edit 164 "_705" (.use (.move "_28" .other)))).isNone

end LinkPatch.Validation
