import WidthCases

open Aeneas Aeneas.Std Wasm.WidthCases

#guard run (some true) false 2#u8 (toStr "\x02\x01m\x01f\x00\x7f\x01x\x01y\x02\x03") ==
  some (false,false)
#guard run (some false) false 5#u8 (toStr "\x01\x03") == some (false,true)
#guard run (some true) false 5#u8 (toStr "\x01\x07") == some (true,true)
#guard run (some false) false 0#u8 (toStr "") (toStr "target_features")
  (toStr "\x01-\x08memory64") == some (false,true)
#guard run (some true) false 0#u8 (toStr "") (toStr "target_features")
  (toStr "\x03-\x08memory64+\x08memory64-\x08memory64") == some (true,true)
#guard run (some false) false 0#u8 (toStr "") (toStr "target_features")
  (toStr "\x02+\x08memory63+\x09memory64x") == some (false,true)
#guard run none false 2#u8 (toStr "") == some (false,true)
#guard run (some true) false 5#u8 (toStr "") == none
#guard run (some true) true 5#u8 (toStr "\x00") == some (false,false)
