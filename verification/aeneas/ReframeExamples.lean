import ReframeCases

open Wasm.Cutover

#guard atSeam 0 126 0 == some none
#guard atSeam 32 126 250 == some (some 384)
#guard atSeam 33 124 123 == some (some 193)
#guard atSeam 33 124 124 == some none
#guard atSeam 33 128 127 == some (some 197)
#guard atSeam 33 128 128 == some (some 201)
#guard atSeam 33 128 129 == some none
#guard atSeam 33 128 262 == some none
#guard query fixture 1 == some (some 30)
#guard query fixture 2 == some none
#guard query fixture 10 == some (some 50)
#guard query fixture 20 == some (some 65)
#guard query fixture 31 == some (some 82)
#guard query fixture 32 == some none
#guard WAS1 == some (some 201)
#guard WAS1.caller == some (some 396)
#guard WAS1.field == some (some 80)
#guard WAS1.body == some (some 76)
#guard WAS1.last == some none
#guard WAS1.payload == some (some 37)
