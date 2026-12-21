import UnresolvedCases

open Aeneas Aeneas.Std Wasm.UndefinedCases

#guard showAction [] == some .fail
#guard showAction [.Warn,.Symbols (toStr "")] == some (.bad [])
#guard showAction [.ImportUndefined,.Warn,.Symbols (toStr "report-all")] == some .warn
#guard showAction [.Symbols (toStr "import-dynamic"),.AllowUndefined] == some .ignore
#guard showAction [.Symbols (toStr "ignore-all\x00")] == some (.bad [105,103,110,111,114,101,45,97,108,108,0])
#guard imports [.Symbols (toStr "import-dynamic")] == some false
#guard send .Ignore 2#usize true false == some (2,false)
#guard send .ImportDynamic 0#usize true false == some (2,false)
#guard send .Warn 1#usize true false == some (2,false)
#guard send .Warn 1#usize false false == some (2,true)
#guard send .Error 1#usize true true == some (2,false)
