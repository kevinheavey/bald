import IdentCases

open Aeneas Aeneas.Std Wasm.IdentCases

#guard edit (some (toStr "none")) == some (.accepted,.absent)
#guard edit (some (toStr "fast")) == some (.accepted,.fast)
#guard edit (some (toStr "sha1")) == some (.accepted,.legacy)
#guard edit (some (toStr "uuid")) == some (.accepted,.uuid)
#guard edit (some (toStr "")) == some (.unknown [],.uuid)
#guard edit (some (toStr "0x")) == some (.accepted,.literal [])
#guard edit (some (toStr "0xABC")) == some (.accepted,.literal [171,12])
#guard edit (some (toStr "0x+1")) == some (.invalid [43,49],.uuid)
#guard edit (some (toStr "0xABg")) == some (.invalid [103],.uuid)
#guard edit (some (toStr "0x00é")) == some (.invalid [195,169],.uuid)
#guard header 0#usize == some (true,[90,0,10,8,98,117,105,108,100,95,105,100,0])
#guard header 118#usize == some (true,[90,0,128,1,8,98,117,105,108,100,95,105,100,118])
#guard header 4294967282#usize == some (false,[90])
#guard header 4294967295#usize == some (false,[90])
