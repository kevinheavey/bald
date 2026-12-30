import PeLinkConfirm

/-! A DLL that Bald linked. `put` writes a text with `GetStdHandle` and `WriteFile` of kernel32.dll, and `greet` shows one with `MessageBoxA` of user32.dll, which is loaded at the first
call. It exports both, `greet` with the ordinal 7 and a second time only with the ordinal 9, the variable `count`, and `quit`, which is `ExitProcess` of kernel32.dll.

LLVM 23 assembled the object for x86_64-pc-windows-msvc, and Bald linked it with the import library of the crate `windows_x86_64_msvc` 0.52.6 as
`lld-link /dll /delayload:user32.dll /nodefaultlib /timestamp:0`. The exports are options in the object: `/EXPORT:put /EXPORT:greet,@7 /EXPORT:hidden=greet,@9,NONAME /EXPORT:count,DATA
/EXPORT:quit=kernel32.ExitProcess`. [pe_link_shown.py](pe_link_shown.py) wrote this module. -/
namespace PeLink.Meaning.ShownDll
open CoreLink
set_option maxRecDepth 100000

def pieces : List Confirm.Piece := [.text [77,90,120,0,1,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64],
  .run 35 0,
  .text [120,0,0,0,14,31,186,14,0,180,9,205,33,184,1,76,205,33,84,104,105,115,32,112,114,111,103,114,97,109,32,99,97,110,110,111,116,32,98,101],
  .text [32,114,117,110,32,105,110,32,68,79,83,32,109,111,100,101,46,36,0,0,80,69,0,0,100,134,5,0,0,0,0,0,0,0,0,0,0,0,0,0],
  .text [240,0,34,32,11,2,14,0,0,2,0,0,0,8,0,0,0,0,0,0,0,16,0,0,0,16,0,0,0,0,0,128,1,0,0,0,0,16,0,0],
  .text [0,2,0,0,6,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,96,0,0,0,4,0,0,0,0,0,0,2,0,96,1,0,0,16,0],
  .text [0,0,0,0,0,16,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,16,0,0,0,113,32,0,0],
  .text [136,0,0,0,252,32,0,0,40,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,80,0,0],
  .text [12],
  .run 51 0,
  .text [64,33,0,0,24,0,0,0,8,32,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,116,101,120,116,0,0,0],
  .text [9,1,0,0,0,16,0,0,0,2,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,96,46,114,100,97,116,97,0,0],
  .text [140,1,0,0,0,32,0,0,0,2,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64,46,100,97,116,97,0,0,0],
  .text [32,0,0,0,0,48,0,0,0,2,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,192,46,112,100,97,116,97,0,0],
  .text [12,0,0,0,0,64,0,0,0,2,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,64,46,114,101,108,111,99,0,0],
  .text [12,0,0,0,0,80,0,0,0,2,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,66],
  .run 440 0,
  .text [184,1,0,0,0,195,72,131,236,56,185,245,255,255,255,255,21,43,17,0,0,72,137,193,72,141,21,225,15,0,0,65,184,3,0,0,0,76,141,13],
  .text [212,31,0,0,72,199,68,36,32,0,0,0,0,232,54,0,0,0,72,131,196,56,195,72,131,236,40,49,201,72,141,21,180,15,0,0,76,141,5,173],
  .text [15,0,0,69,49,201,232,37,0,0,0,72,131,196,40,195,49,192,195,204,204,204,204,204,204,204,204,204,204,204,204,204,255,37,210,16,0,0,204,204],
  .text [204,204,204,204,204,204,204,204,255,37,138,31,0,0,72,141,5,131,31,0,0,233,0,0,0,0,72,137,76,36,8,72,137,84,36,16,76,137,68,36],
  .text [24,76,137,76,36,32,72,131,236,104,102,15,127,68,36,32,102,15,127,76,36,48,102,15,127,84,36,64,102,15,127,92,36,80,72,139,208,72,141,13],
  .text [60,15,0,0,232,143,255,255,255,102,15,111,68,36,32,102,15,111,76,36,48,102,15,111,84,36,64,102,15,111,92,36,80,72,139,76,36,112,72,139],
  .text [84,36,120,76,139,132,36,128,0,0,0,76,139,140,36,136,0,0,0,72,131,196,104,255,224],
  .run 247 204,
  .text [104,105,10,0,0,0,0,0,1,0,0,0,102,32,0,0,8,48,0,0,16,48,0,0,72,32],
  .run 46 0,
  .text [88,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,77,101,115,115,97,103,101,66,111,120,65,0,117,115,101,114,51,50,46,100,108,108],
  .text [0,0,0,0,0,0,0,0,0,0,0,0,0,153,32,0,0,7,0,0,0,6,0,0,0,4,0,0,0,159,32,0,0,183,32,0,0,199,32,0],
  .text [0,116,46,100,108,108,0,63,16,0,0,0,0,0,0,63,16,0,0,0,48,0,0,6,16,0,0,228,32,0,0,207,32,0,0,213,32,0,0,219],
  .text [32,0,0,223,32,0,0,3,0,0,0,4,0,5,0,99,111,117,110,116,0,103,114,101,101,116,0,112,117,116,0,113,117,105,116,0,107,101,114,110],
  .text [101,108,51,50,46,69,120,105,116,80,114,111,99,101,115,115,0,0,0,0,40,33,0,0,0,0,0,0,0,0,0,0,116,33,0,0,64,33],
  .run 26 0,
  .text [88,33,0,0,0,0,0,0,104,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,33,0,0,0,0,0,0,104,33,0,0,0,0,0,0],
  .text [0,0,0,0,0,0,0,0,109,2,71,101,116,83,116,100,72,97,110,100,108,101,0,0,25,5,87,114,105,116,101,70,105,108,101,0,107,101,114,110],
  .text [101,108,51,50,46,100,108,108,0,0,0,0,1,24,1,0,24,194],
  .run 134 0,
  .text [134,16,0,128,1],
  .run 491 0,
  .text [146,16,0,0,9,17,0,0,132,33],
  .run 503 0,
  .text [48,0,0,12,0,0,0,16,160],
  .run 502 0]
def file : ByteArray := Confirm.fileOf pieces

def now : List Import := [{ library := "kernel32.dll", delayed := false, slots := #[(8512, .named "GetStdHandle" 621), (8520, .named "WriteFile" 1305)] }]
def later : List (Import × Nat) := [({ library := "user32.dll", delayed := true, slots := #[(12304, .named "MessageBoxA" 0)] },12296)]
def view : View := {
  machine := .x64, library := true, base := 6442450944, entry := some 4096, subsystem := 2, characteristics := 8226, protections := 352, imageSize := 24576,
  headerSize := 1024, sectionAlign := 4096, fileAlign := 512, stack := (1048576, 4096), heap := (1048576, 4096),
  regions := #[{ name := ".text", address := 4096, size := 265, offset := 1024, stored := 512, read := true, write := false, execute := true },
  { name := ".rdata", address := 8192, size := 396, offset := 1536, stored := 512, read := true, write := false, execute := false },
  { name := ".data", address := 12288, size := 32, offset := 2048, stored := 512, read := true, write := true, execute := false },
  { name := ".pdata", address := 16384, size := 12, offset := 2560, stored := 512, read := true, write := false, execute := false },
  { name := ".reloc", address := 20480, size := 12, offset := 3072, stored := 512, read := true, write := false, execute := false }],
  directories := #[(8305, 136), (8444, 40), (0, 0), (16384, 12), (0, 0), (20480, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8512, 24), (8200, 64), (0, 0), (0, 0)],
  imports := (now ++ later.map (·.1)).toArray, handles := (later.map (·.2)).toArray, exportName := some "t.dll",
  exports := #[{ ordinal := 7, names := ["greet"], target := .address 4159 }, { ordinal := 9, names := [], target := .address 4159 },
  { ordinal := 10, names := ["count"], target := .address 12288 }, { ordinal := 11, names := ["put"], target := .address 4102 },
  { ordinal := 12, names := ["quit"], target := .forward "kernel32.ExitProcess" }], relocations := #[(12304, 10)],
  unwind := #[{ start := 4242, stop := 4361, data := 8580, packed := false }], tls := none }

/-- Where the tables of the file lead to. -/
def soon : List (Confirm.Spot × Nat) := [(⟨8488,[8536,8552],8564⟩,8512)]
def late : List (Confirm.Spot × Nat) := [(⟨8264,[8280],8294⟩,12304)]
def titles : Option Confirm.Titles := some ⟨7,8345,8351,
    [(some (.address 4159),4159),(none,0),(some (.address 4159),4159),(some (.address 12288),12288),(some (.address 4102),4102),(some (.forward "kernel32.ExitProcess"),8420)],
    8375,8391,[(("count",3),8399),(("greet",0),8405),(("put",4),8411),(("quit",5),8415)]⟩

/-- The import directory, row by row. -/
theorem rows : Confirm.Table (Confirm.Soon (view.mapped file) (Confirm.byteAt view (Confirm.look pieces)) view.machine.width (view.directory 12)) (view.mapped file)
    (Confirm.byteAt view (Confirm.look pieces)) 20 (view.directory 1) now soon := by decide +kernel

/-- **Windows reads the file as `view` says.** -/
theorem sound : Sound file view :=
  Confirm.sound 120 now later soon late titles (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (show (view.mapped file).Allows (·.execute) 4096 1 by decide +kernel) (by decide +kernel) rows (by decide +kernel)
    (by decide +kernel) (show Confirm.Exporting (view.mapped file) (Confirm.byteAt view (Confirm.look pieces)) (view.directory 0) "t.dll" view.exports.toList (titles.get rfl) by
      decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem formed : Formed (Confirm.read file view) (Confirm.runtime view) file := Confirm.formed sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms formed
end PeLink.Meaning.ShownDll
