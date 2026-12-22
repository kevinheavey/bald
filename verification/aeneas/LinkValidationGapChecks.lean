import LinkValidationGap
import LinkMutationChecks

/-! Reject mutations of the extracted validator, including a swapped
cursor, one-sided ordering, a bad absolute address and a changed
operation tag. -/
namespace LinkPatch.Validation.Gap
open Mutation

#guard (output (program.edit 317 "_224" (.use (.copy "(*_118).src_off" .usize)))).isNone
#guard (output (program.redirect 320 (checked "_221" 321 321))).isNone
#guard (output (program.redirect 471 (.jump 581))).isNone
#guard (output (program.edit 323 "_234" (.use (.copy "_219.end" .usize)))).isNone
#guard (output (program.redirect 328 (branch "_240" 347 347))).isNone
#guard (destination (program.redirect 349 (branch "_252" 351 350))).isNone
#guard (destination (program.edit 351 "_257" (.use (.copy "_219" .other)))).isNone
#guard (start (program.edit 354 "_259" (.use (.copy "_260.0" .usize)))).isNone
#guard (start (program.redirect 359 (casesOf "_267" 360 360))).isNone

#guard (measure (program.edit 369 "_275" (.use (.copy "(*_270).input_start" .usize)))).isNone
#guard (measure (program.redirect 372 (checked "_272" 373 373))).isNone
#guard (measure (program.edit 374 "_283" (.use (.copy "(*_270).input_start" .usize)))).isNone
#guard (measure (program.edit 374 "_286" (.use (.copy "_230" .other)))).isNone
#guard (measure (program.redirect 377 (checked "_281" 378 378))).isNone
#guard (order (program.redirect 380 (.jump 388))).isNone
#guard (order (program.redirect 382 (.jump 388))).isNone
#guard (order (program.edit 381 "_297" (.use (.copy "_258" .usize)))).isNone

#guard (advance (program.edit 388 "_258" (.use (.copy "_259" .usize)))).isNone
#guard (advance (program.edit 388 "_302" (.use (.copy "_303.0" .usize)))).isNone
#guard (advance (program.edit 388 "_312" (.use (.copy "(*_118).out_off" .other)))).isNone
#guard (advance (program.redirect 391 (checked "_309" 392 392))).isNone
#guard (advance (program.edit 394 "_323" (.other "&_1"))).isNone
#guard (advance (program.redirect 397 (checked "_318" 398 398))).isNone
#guard (advance (program.edit 399 "_337" (.use (.copy "(*_270).input_start" .usize)))).isNone
#guard (advance (program.edit 399 "_341" (.use (.copy "_271" .usize)))).isNone
#guard (advance (program.edit 400 "_351" (.use (.copy "_308" .usize)))).isNone
#guard (advance (program.edit 401 "_344" (.other "&_347"))).isNone
#guard (advance (program.redirect 402 (.jump 360))).isNone
#guard (push (program.edit 360 "_357" (.use (.move "_217" .other)))).isNone
#guard (push (program.edit 361 "_354" (.construct "bald_output_patch_validate::ValidatedPatchOperation<'x>"
  (some 1) [.move "_355" .other]))).isNone
#guard (push (program.redirect 581 (.jump 55))).isNone

end LinkPatch.Validation.Gap
