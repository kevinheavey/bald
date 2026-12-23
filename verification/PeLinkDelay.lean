import PeLinkLive
import PeLinkTablesRead
import PeLinkOptions

/-! The parts of sections and symbols that the linker makes itself, and what it
makes to load a DLL at the first call to it.

Until then, each slot of the DLL points to a stub, which gives the address of the slot to code that all stubs of the
DLL share. That code saves the arguments of the call and asks `__delayLoadHelper2` of the library `delayimp`
to load the DLL, find the function and fill the slot. Then it goes on to the function. -/
namespace PeLink.Link
open CoreLink

def global (name : String) (location : Location) (value : Nat := 0) : Symbol :=
  ⟨name,location,value,2,false,none⟩

def static (name : String) (location : Location) : Symbol := ⟨name,location,0,3,false,none⟩

def object (path : String) (sections : List Section) (symbols : List Symbol) : ObjectFile :=
  ⟨path,none,sections.toArray,symbols.toArray,[],0,#[]⟩

def piece (name : String) (flags align : Nat) (data : ByteArray) (fixups : List Fixup := []) : Section :=
  ⟨name,flags,some align,data.size,data,fixups.toArray,none⟩

/-- Readable data, and writable data. -/
def constant : Nat := 0x40000040
def writable : Nat := 0xc0000040

/-- The IMAGE_REL_* type of an RVA. -/
def addressRva : Machine → Nat
  | .x64 => 3
  | .i386 => 7
  | .arm64 => 2

/-- The type of a pointer. -/
private def pointer : Machine → Nat
  | .x64 => 1
  | .i386 => 6
  | .arm64 => 14

/-- A jump to the address in the slot, which is symbol 0. -/
def importThunk : Machine → Section
  -- `jmp *slot(%rip)`
  | .x64 => piece ".text" 0x60000020 2 ⟨#[0xff,0x25,0,0,0,0]⟩ [{ offset := 2, kind := 4, target := 0 }]
  -- `jmp *slot`
  | .i386 => piece ".text" 0x60000020 2 ⟨#[0xff,0x25,0,0,0,0]⟩ [{ offset := 2, kind := 6, target := 0 }]
  -- `adrp x16, slot; ldr x16, [x16, :lo12:slot]; br x16`
  | .arm64 => piece ".text" 0x60000020 4 (le 4 0x90000010 ++ le 4 0xf9400210 ++ le 4 0xd61f0200)
    [{ offset := 0, kind := 4, target := 0 },{ offset := 4, kind := 7, target := 0 }]

private def code : Nat := 0x60000020

/-- Whether the job asks for a DLL to be loaded late. Case does not matter in names of DLLs. -/
def Job.delays (j : Job) (library : String) : Bool := j.delayed.any (·.toLower == library.toLower)

/-- The name of the code that all stubs of a DLL share. No file can use such a name. -/
def delayTail (library : String) : String := s!"<delay {library.toLower}>"

/-- The code that all stubs of a DLL share. -/
private structure Tail where
  code : ByteArray
  /-- Where it refers to the helper, symbol 1, and to the DLL's row of the directory, symbol 2. -/
  fixups : List Fixup
  /-- The helper's name. On i386 it is `__stdcall`. -/
  helper : String := "__delayLoadHelper2"
  /-- What an exception needs to pass through the code. It is empty for i386. -/
  unwind : ByteArray := .empty

private def tail : Machine → Tail
  -- `rax` is the address of the slot. The function's arguments are saved: four registers in the space
  -- that the caller left for them, and `xmm0` to `xmm3` above the space for the helper.
  | .x64 => { fixups := [{ offset := 54, kind := 4, target := 2 },{ offset := 59, kind := 4, target := 1 }]
              -- The prolog has 24 bytes, and the last instruction makes room for 0x68.
              unwind := ⟨#[1,24,1,0,24,0xc2,0,0]⟩, code := ⟨#[
  0x48,0x89,0x4c,0x24,0x08, 0x48,0x89,0x54,0x24,0x10, 0x4c,0x89,0x44,0x24,0x18, 0x4c,0x89,0x4c,0x24,0x20, -- mov %rcx, 8(%rsp) and so on
  0x48,0x83,0xec,0x68, -- sub $0x68, %rsp
  0x66,0x0f,0x7f,0x44,0x24,0x20, 0x66,0x0f,0x7f,0x4c,0x24,0x30, 0x66,0x0f,0x7f,0x54,0x24,0x40, 0x66,0x0f,0x7f,0x5c,0x24,0x50, -- movdqa %xmm0, 0x20(%rsp)
  0x48,0x8b,0xd0, -- mov %rax, %rdx
  0x48,0x8d,0x0d,0,0,0,0, -- lea row(%rip), %rcx
  0xe8,0,0,0,0, -- call __delayLoadHelper2
  0x66,0x0f,0x6f,0x44,0x24,0x20, 0x66,0x0f,0x6f,0x4c,0x24,0x30, 0x66,0x0f,0x6f,0x54,0x24,0x40, 0x66,0x0f,0x6f,0x5c,0x24,0x50,
  0x48,0x8b,0x4c,0x24,0x70, 0x48,0x8b,0x54,0x24,0x78, 0x4c,0x8b,0x84,0x24,0x80,0,0,0, 0x4c,0x8b,0x8c,0x24,0x88,0,0,0,
  0x48,0x83,0xc4,0x68, -- add $0x68, %rsp
  0xff,0xe0]⟩ } -- jmp *%rax
  -- `eax` is the address of the slot, and only `ecx` and `edx` can hold arguments. The helper removes its own from the stack.
  | .i386 => { fixups := [{ offset := 4, kind := 6, target := 2 },{ offset := 9, kind := 20, target := 1 }], helper := "___delayLoadHelper2@8", code := ⟨#[
  0x51,0x52, -- push %ecx, push %edx
  0x50, -- push %eax
  0x68,0,0,0,0, -- push $row
  0xe8,0,0,0,0, -- call ___delayLoadHelper2@8
  0x5a,0x59, -- pop %edx, pop %ecx
  0xff,0xe0]⟩ } -- jmp *%eax
  -- `x17` is the address of the slot. The arguments are in `x0` to `x7`, `q0` to `q7` and `x8`.
  | .arm64 => { fixups := [{ offset := 48, kind := 4, target := 2 },{ offset := 52, kind := 6, target := 2 },
                          { offset := 56, kind := 4, target := 1 },{ offset := 60, kind := 6, target := 1 }]
                -- 116 bytes of code with an epilog before the last instruction. Nine instructions of the prolog only store arguments.
                unwind := ⟨#[0x1d,0,0xa0,0x1a,0xe3,0xe3,0xe3,0xe3,0xe3,0xe3,0xe3,0xe3,0xe3,0xe1,0x9b,0xe4]⟩, code := join ([
  0xa9b27bfd,0x910003fd, -- stp x29, x30, [sp, #-224]! and mov x29, sp
  0xa90107e0,0xa9020fe2,0xa90317e4,0xa9041fe6, -- stp x0, x1, [sp, #16] and so on
  0xf9002be8, -- str x8, [sp, #80]
  0xad0307e0,0xad040fe2,0xad0517e4,0xad061fe6, -- stp q0, q1, [sp, #96] and so on
  0xaa1103e1,0x90000000,0x91000000, -- mov x1, x17, then adrp x0, row and add x0, x0, :lo12:row
  0x90000002,0x91000042,0xd63f0040,0xaa0003f0, -- the same for __delayLoadHelper2 and x2, then blr x2 and mov x16, x0
  0xad461fe6,0xad4517e4,0xad440fe2,0xad4307e0,0xf9402be8,
  0xa9441fe6,0xa94317e4,0xa9420fe2,0xa94107e0,0xa8ce7bfd,
  0xd61f0200].map (le 4)) } -- br x16

/-- The first part of the tables of a delayed DLL, with that code and its
exception row. `$2` is the row of the directory and `$3` its end, `$4` the names to find, `$5`
the slots, `$6` names and `$7` the name of the DLL. `$8` keeps the loaded DLL's handle. -/
def delayStart (m : Machine) (library : String) : ObjectFile :=
  let row := join [le 4 1,le 28 0]
  let address := fun ((offset,target) : Nat × Nat) => ({ offset, kind := addressRva m, target } : Fixup)
  let w := m.width
  let tail := tail m
  let (sections,symbols) := if tail.unwind.isEmpty then ([],[]) else
    let stop : List Fixup := if m == .arm64 then [] else [{ offset := 4, kind := addressRva m, target := 7, addend := tail.code.size }]
    ([piece ".xdata" constant 4 tail.unwind,
      piece ".pdata" constant 4 (le m.unwindStride 0) (address (0,7) :: stop ++ [address (m.unwindStride-4,8)])],
     [static "code" (.inside 0),static "unwind" (.inside 7)])
  object s!"<{library}>(0)"
    ([piece ".text" code 16 tail.code tail.fixups,
      piece ".didat$2" writable 4 row ([(4,5),(8,6),(12,4),(16,3)].map address),piece ".didat$3" writable 4 (le 32 0),
      piece ".didat$4" writable w .empty,piece ".didat$5" writable w .empty,
      piece ".didat$7" writable 2 (plain library ++ le 1 0),piece ".didat$8" writable w (le w 0)] ++ sections)
    ([global (delayTail library) (.inside 0),global tail.helper .undefined,static "row" (.inside 1),
      static "lookup" (.inside 3),static "slots" (.inside 4),static "library" (.inside 5),static "handle" (.inside 6)] ++ symbols)

/-- The last part. -/
def delayEnd (m : Machine) (library : String) : ObjectFile :=
  object s!"<{library}>(2)" [piece ".didat$4" writable m.width (le m.width 0),piece ".didat$5" writable m.width (le m.width 0)] []

/-- Load the address of the slot and go on to the shared code. Symbol 0 is the slot and 3 the code. -/
private def stubTo : Machine → Section
  -- `lea slot(%rip), %rax` and `jmp`
  | .x64 => piece ".text" code 2 ⟨#[0x48,0x8d,0x05,0,0,0,0,0xe9,0,0,0,0]⟩
    [{ offset := 3, kind := 4, target := 0 },{ offset := 8, kind := 4, target := 3 }]
  -- `mov $slot, %eax` and `jmp`
  | .i386 => piece ".text" code 2 ⟨#[0xb8,0,0,0,0,0xe9,0,0,0,0]⟩
    [{ offset := 1, kind := 6, target := 0 },{ offset := 6, kind := 20, target := 3 }]
  -- `adrp x17, slot; add x17, x17, :lo12:slot; b`
  | .arm64 => piece ".text" code 4 (le 4 0x90000011 ++ le 4 0x91000231 ++ le 4 0x14000000)
    [{ offset := 0, kind := 4, target := 0 },{ offset := 4, kind := 6, target := 0 },{ offset := 8, kind := 3, target := 3 }]

/-- An import record for a function of a delayed DLL. The slot is section 1, and
symbols 0 and 1 are the slot and the function, as for other records. -/
def delayObject (i : ImportFile) : ObjectFile :=
  let m := i.machine
  let w := m.width
  let (names,entry,fixups) : List Section × ByteArray × List Fixup := match i.source with
    | .ordinal n => ([],le w (2^(8*w-1)+n),[])
    | .named name hint =>
      ([piece ".didat$6" writable 2 (le 2 hint ++ plain name ++ le 1 0)],le w 0,[{ offset := 0, kind := addressRva m, target := 4 }])
  object s!"<{i.library}>(1)"
    ([piece ".didat$4" writable w entry fixups,piece ".didat$5" writable w (le w 0) [{ offset := 0, kind := pointer m, target := 2 }],
      importThunk m,stubTo m] ++ names)
    ([global ("__imp_" ++ i.symbol) (.inside 1),global i.symbol (.inside 2),static "stub" (.inside 3),global (delayTail i.library) .undefined] ++
      if names.isEmpty then [] else [static "name" (.inside 4)])

end PeLink.Link
