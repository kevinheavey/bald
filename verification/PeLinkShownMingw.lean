import PeLinkConfirm

/-! A MinGW program that Bald linked. It writes a text with `GetStdHandle` and `WriteFile`, and shows it with `MessageBoxA`. The first two are from `libkernel32.a` of mingw-w64, an import
library of the older kind, whose members are objects with pieces of the import table. The other one is from a record in the import library of the crate `windows_x86_64_msvc` 0.52.6.

LLVM 23 assembled the object for x86_64-w64-windows-gnu, and Bald linked it as
`ld -m i386pep -e start -s --no-insert-timestamp --disable-reloc-section --disable-dynamicbase --disable-high-entropy-va`. [pe_link_shown.py](pe_link_shown.py) wrote this module. -/
namespace PeLink.Meaning.ShownMingw
open CoreLink
set_option maxRecDepth 100000

def pieces : List Confirm.Piece := [.text [77,90,144,0,3,0,0,0,4,0,0,0,255,255,0,0,184,0,0,0,0,0,0,0,64],
  .run 35 0,
  .text [128,0,0,0,14,31,186,14,0,180,9,205,33,184,1,76,205,33,84,104,105,115,32,112,114,111,103,114,97,109,32,99,97,110,110,111,116,32,98,101],
  .text [32,114,117,110,32,105,110,32,68,79,83,32,109,111,100,101,46,13,13,10,36,0,0,0,0,0,0,0,80,69,0,0,100,134,3,0,0,0,0,0],
  .text [0,0,0,0,0,0,0,0,240,0,47,2,11,2,2,44,0,2,0,0,0,2,0,0,0,0,0,0,0,16,0,0,0,16,0,0,0,0,0,64],
  .text [1,0,0,0,0,16,0,0,0,2,0,0,4,0,0,0,0,0,0,0,5,0,2,0,0,0,0,0,0,64,0,0,0,2,0,0,213,97,0,0],
  .text [3,0,0,1,0,0,32,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0],
  .text [16,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,225],
  .run 83 0,
  .text [88,48,0,0,40],
  .run 27 0,
  .text [46,116,101,120,116,0,0,0,118,0,0,0,0,16,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,96],
  .text [46,114,100,97,116,97,0,0,32,0,0,0,0,32,0,0,0,2,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64],
  .text [46,105,100,97,116,97,0,0,225,0,0,0,0,48,0,0,0,2,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64],
  .text [72,131,236,56,185,245,255,255,255,255,21,73,32,0,0,72,137,193,72,141,21,54,0,0,0,65,184,3,0,0,0,76,141,76,36,40,72,199,68,36],
  .text [32,0,0,0,0,232,34,0,0,0,49,201,72,141,21,20,0,0,0,76,141,5,13,0,0,0,69,49,201,232,38,0,0,0,72,131,196,56,195,104],
  .text [105,10,0,204,255,37,6,32,0,0,144,144,255,37,246,31,0,0,144,144,204,204,204,204,204,204,204,204,204,204,204,204,255,37,250,31,0,0],
  .run 394 204,
  .text [255,255,255,255,255,255,255,255,0,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255],
  .run 488 0,
  .text [64,48,0,0,0,0,0,0,0,0,0,0,164,48,0,0,88,48,0,0,184,48,0,0,0,0,0,0,0,0,0,0,214,48,0,0,112,48],
  .run 26 0,
  .text [128,48,0,0,0,0,0,0,144,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,48,0,0,0,0,0,0,144,48,0,0,0,0,0,0],
  .text [0,0,0,0,0,0,0,0,200,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,232,2,71,101,116,83,116,100,72,97,110,100,108,101,0,0],
  .text [28,6,87,114,105,116,101,70,105,108,101,0,0,48,0,0,0,48,0,0,75,69,82,78,69,76,51,50,46,100,108,108,0,0,0,0,0,0,0,0],
  .text [200,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,77,101,115,115,97,103,101,66,111,120,65,0,117,115,101,114,51,50,46,100,108,108],
  .run 288 0]
def file : ByteArray := Confirm.fileOf pieces

def now : List Import := [{ library := "KERNEL32.dll", delayed := false, slots := #[(12376, .named "GetStdHandle" 744), (12384, .named "WriteFile" 1564)] },
  { library := "user32.dll", delayed := false, slots := #[(12400, .named "MessageBoxA" 513)] }]
def later : List (Import × Nat) := []
def view : View := {
  machine := .x64, library := false, base := 5368709120, entry := some 4096, subsystem := 3, characteristics := 559, protections := 256, imageSize := 16384,
  headerSize := 512, sectionAlign := 4096, fileAlign := 512, stack := (2097152, 4096), heap := (1048576, 4096),
  regions := #[{ name := ".text", address := 4096, size := 118, offset := 512, stored := 512, read := true, write := false, execute := true },
  { name := ".rdata", address := 8192, size := 32, offset := 1024, stored := 512, read := true, write := false, execute := false },
  { name := ".idata", address := 12288, size := 225, offset := 1536, stored := 512, read := true, write := false, execute := false }],
  directories := #[(0, 0), (12288, 225), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12376, 40), (0, 0), (0, 0), (0, 0)],
  imports := (now ++ later.map (·.1)).toArray, handles := (later.map (·.2)).toArray, exportName := none, exports := #[], relocations := #[], unwind := #[],
  tls := none }

/-- Where the tables of the file lead to. -/
def soon : List (Confirm.Spot × Nat) := [(⟨12352,[12416,12432],12452⟩,12376),(⟨12472,[12488],12502⟩,12400)]
def late : List (Confirm.Spot × Nat) := []
def titles : Option Confirm.Titles := none

/-- The import directory, row by row. -/
theorem rows : Confirm.Table (Confirm.Soon (view.mapped file) (Confirm.byteAt view (Confirm.look pieces)) view.machine.width (view.directory 12)) (view.mapped file)
    (Confirm.byteAt view (Confirm.look pieces)) 20 (view.directory 1) now soon := by decide +kernel

/-- **Windows reads the file as `view` says.** -/
theorem sound : Sound file view :=
  Confirm.sound 128 now later soon late titles (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (show (view.mapped file).Allows (·.execute) 4096 1 by decide +kernel) (by decide +kernel) rows (by decide +kernel)
    (by decide +kernel) (show view.directory 0 = (0,0) ∧ view.exports.toList = [] by
      decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem formed : Formed (Confirm.read file view) (Confirm.runtime view) file := Confirm.formed sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms formed
end PeLink.Meaning.ShownMingw
