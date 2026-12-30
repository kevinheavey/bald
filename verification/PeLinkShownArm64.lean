import PeLinkConfirm

/-! A program for arm64 that Bald linked. It jumps to `Sleep` of kernel32.dll:

  start: mov w0, #0; b Sleep

LLVM 23 assembled it for aarch64-pc-windows-msvc, and Bald linked it with the import library of the crate `windows_aarch64_msvc` 0.52.6 as
`lld-link /entry:start /subsystem:console /nodefaultlib /timestamp:0`. [pe_link_shown.py](pe_link_shown.py) wrote this module. -/
namespace PeLink.Meaning.ShownArm64
open CoreLink
set_option maxRecDepth 100000

def pieces : List Confirm.Piece := [.text [77,90,120,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64],
  .run 35 0,
  .text [120,0,0,0,14,31,186,14,0,180,9,205,33,184,1,76,205,33,84,104,105,115,32,112,114,111,103,114,97,109,32,99,97,110,110,111,116,32,98,101],
  .text [32,114,117,110,32,105,110,32,68,79,83,32,109,111,100,101,46,36,0,0,80,69,0,0,100,170,2,0,0,0,0,0,0,0,0,0,0,0,0,0],
  .text [240,0,34,0,11,2,14,0,0,2,0,0,0,2,0,0,0,0,0,0,0,16,0,0,0,16,0,0,0,0,0,64,1,0,0,0,0,16,0,0],
  .text [0,2,0,0,6,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,48,0,0,0,2,0,0,0,0,0,0,3,0,96,129,0,0,16,0],
  .text [0,0,0,0,0,16,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0],
  .text [0,0,0,0,0,32,0,0,40],
  .run 83 0,
  .text [56,32,0,0,16],
  .run 27 0,
  .text [46,116,101,120,116,0,0,0,20,0,0,0,0,16,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,96],
  .text [46,114,100,97,116,97,0,0,93,0,0,0,0,32,0,0,0,2,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64],
  .run 50 0,
  .text [128,82,1,0,0,20,16,0,0,176,16,30,64,249,0,2,31,214,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0],
  .text [32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,32,0,32,212,40,32,0,0,0,0,0,0,0,0],
  .text [0,0,80,32,0,0,56,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,72,32,0,0,0,0,0,0,0,0],
  .text [0,0,0,0,0,0,72,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,168,4,83,108,101,101,112,0,107,101,114,110,101,108,51,50,46,100],
  .text [108,108],
  .run 420 0]
def file : ByteArray := Confirm.fileOf pieces

def now : List Import := [{ library := "kernel32.dll", delayed := false, slots := #[(8248, .named "Sleep" 1192)] }]
def later : List (Import × Nat) := []
def view : View := {
  machine := .arm64, library := false, base := 5368709120, entry := some 4096, subsystem := 3, characteristics := 34, protections := 33120,
  imageSize := 12288, headerSize := 512, sectionAlign := 4096, fileAlign := 512, stack := (1048576, 4096), heap := (1048576, 4096),
  regions := #[{ name := ".text", address := 4096, size := 20, offset := 512, stored := 512, read := true, write := false, execute := true },
  { name := ".rdata", address := 8192, size := 93, offset := 1024, stored := 512, read := true, write := false, execute := false }],
  directories := #[(0, 0), (8192, 40), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8248, 16), (0, 0), (0, 0), (0, 0)],
  imports := (now ++ later.map (·.1)).toArray, handles := (later.map (·.2)).toArray, exportName := none, exports := #[], relocations := #[], unwind := #[],
  tls := none }

/-- Where the tables of the file lead to. -/
def soon : List (Confirm.Spot × Nat) := [(⟨8232,[8264],8272⟩,8248)]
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
end PeLink.Meaning.ShownArm64
