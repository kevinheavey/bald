import PeLinkConfirm

/-! A program for i386 that Bald linked. It calls `Sleep` of kernel32.dll and returns:

  start: pushl $0; calll _Sleep@4; retl

LLVM 23 assembled it for i686-pc-windows-msvc, and Bald linked it with the import library of the crate `windows_i686_msvc` 0.52.6 as
`lld-link /entry:start /subsystem:console /nodefaultlib /safeseh:no /timestamp:0`. [pe_link_shown.py](pe_link_shown.py) wrote this module. -/
namespace PeLink.Meaning.ShownI386
open CoreLink
set_option maxRecDepth 100000

def pieces : List Confirm.Piece := [.text [77,90,120,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64],
  .run 35 0,
  .text [120,0,0,0,14,31,186,14,0,180,9,205,33,184,1,76,205,33,84,104,105,115,32,112,114,111,103,114,97,109,32,99,97,110,110,111,116,32,98,101],
  .text [32,114,117,110,32,105,110,32,68,79,83,32,109,111,100,101,46,36,0,0,80,69,0,0,76,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0],
  .text [224,0,2,1,11,1,14,0,0,2,0,0,0,4,0,0,0,0,0,0,0,16,0,0,0,16,0,0,0,0,0,0,0,0,64,0,0,16,0,0],
  .text [0,2,0,0,6,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,64,0,0,0,2,0,0,0,0,0,0,3,0,64,129,0,0,16,0],
  .text [0,16,0,0,0,0,16,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,40],
  .run 28 0,
  .text [48,0,0,12],
  .run 51 0,
  .text [48,32,0,0,8],
  .run 27 0,
  .text [46,116,101,120,116,0,0,0,14,0,0,0,0,16,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,96],
  .text [46,114,100,97,116,97,0,0,77,0,0,0,0,32,0,0,0,2,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64],
  .text [46,114,101,108,111,99,0,0,12,0,0,0,0,48,0,0,0,2,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,66],
  .run 24 0,
  .text [106,0,232,1,0,0,0,195,255,37,48,32,64,0],
  .run 498 204,
  .text [40,32,0,0,0,0,0,0,0,0,0,0,64,32,0,0,48,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  .text [56,32,0,0,0,0,0,0,56,32,0,0,0,0,0,0,168,4,83,108,101,101,112,0,107,101,114,110,101,108,51,50,46,100,108,108],
  .run 437 0,
  .text [16,0,0,12,0,0,0,10,48],
  .run 502 0]
def file : ByteArray := Confirm.fileOf pieces

def now : List Import := [{ library := "kernel32.dll", delayed := false, slots := #[(8240, .named "Sleep" 1192)] }]
def later : List (Import × Nat) := []
def view : View := {
  machine := .i386, library := false, base := 4194304, entry := some 4096, subsystem := 3, characteristics := 258, protections := 33088, imageSize := 16384,
  headerSize := 512, sectionAlign := 4096, fileAlign := 512, stack := (1048576, 4096), heap := (1048576, 4096),
  regions := #[{ name := ".text", address := 4096, size := 14, offset := 512, stored := 512, read := true, write := false, execute := true },
  { name := ".rdata", address := 8192, size := 77, offset := 1024, stored := 512, read := true, write := false, execute := false },
  { name := ".reloc", address := 12288, size := 12, offset := 1536, stored := 512, read := true, write := false, execute := false }],
  directories := #[(0, 0), (8192, 40), (0, 0), (0, 0), (0, 0), (12288, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8240, 8), (0, 0), (0, 0), (0, 0)],
  imports := (now ++ later.map (·.1)).toArray, handles := (later.map (·.2)).toArray, exportName := none, exports := #[], relocations := #[(4106, 3)],
  unwind := #[], tls := none }

/-- Where the tables of the file lead to. -/
def soon : List (Confirm.Spot × Nat) := [(⟨8232,[8248],8256⟩,8240)]
def late : List (Confirm.Spot × Nat) := []
def titles : Option Confirm.Titles := none

/-- The import directory, row by row. -/
theorem rows : Confirm.Table (Confirm.Soon (view.mapped file) (Confirm.byteAt view (Confirm.look pieces)) view.machine.width (view.directory 12)) (view.mapped file)
    (Confirm.byteAt view (Confirm.look pieces)) 20 (view.directory 1) now soon := by decide +kernel

/-- **Windows reads the file as `view` says.** -/
theorem sound : Sound file view :=
  Confirm.sound 120 now later soon late titles (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (show (view.mapped file).Allows (·.execute) 4096 1 by decide +kernel) (by decide +kernel) rows (by decide +kernel)
    (by decide +kernel) (show view.directory 0 = (0,0) ∧ view.exports.toList = [] by
      decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem formed : Formed (Confirm.read file view) (Confirm.runtime view) file := Confirm.formed sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms formed
end PeLink.Meaning.ShownI386
