import IndexedList
import LinkReferenceLayout
import LinkReferenceStore
import LinkAudit

/-! A static ELF64 executable with a separate load for each live input
contribution. The linker needs no shell command, object writer or linker
to build the directory. File offsets below are ELF64 structure offsets. -/
namespace LinkReference
open LinkPlan LinkObjects Relr.Elf Relr.Mapping

def partPermissions (p : Part) : Nat :=
  4 + (if p.flags &&& 4 == 4 then 1 else 0) +
    (if p.flags &&& 1 == 1 then 2 else 0)

def Slot.permissions (s : Slot) := partPermissions s.part

def Slot.load (s : Slot) : Segment := ⟨1,s.file,s.base.address,fileSize s.part,s.part.size⟩

structure Program where
  segment : Segment
  flags : Nat
  align : Nat

def programs (j : Job) : List Program :=
  [⟨⟨1,0,origin,beginAt j,beginAt j⟩,4,page⟩] ++
  (slots j).map (fun s => ⟨s.load,s.permissions,page⟩) ++
  [⟨⟨0x6474e551,0,0,0,0⟩,6,16⟩]

def programCells (p : Nat) (d : Program) : List Cell :=
  let s := d.segment
  [⟨p,4,s.kind⟩,⟨p+4,4,d.flags⟩,⟨p+8,8,s.offset⟩,⟨p+16,8,s.vaddr⟩,
   ⟨p+24,8,s.vaddr⟩,⟨p+32,8,s.filesz⟩,⟨p+40,8,s.memsz⟩,⟨p+48,8,d.align⟩]

def elfHeader (entryPoint phnum shoff shnum : Nat) : List Cell :=
  [⟨0,8,0x00010102464c457f⟩,⟨8,8,0⟩,⟨16,2,2⟩,⟨18,2,62⟩,⟨20,4,1⟩,
   ⟨24,8,entryPoint⟩,⟨32,8,64⟩,⟨40,8,shoff⟩,⟨48,4,0⟩,⟨52,2,64⟩,
   ⟨54,2,56⟩,⟨56,2,phnum⟩,⟨58,2,64⟩,⟨60,2,shnum⟩,⟨62,2,shnum-1⟩]

def sectionCells (p name kind flags addr start size link info align stride : Nat) : List Cell :=
  [⟨p,4,name⟩,⟨p+4,4,kind⟩,⟨p+8,8,flags⟩,⟨p+16,8,addr⟩,⟨p+24,8,start⟩,
   ⟨p+32,8,size⟩,⟨p+40,4,link⟩,⟨p+44,4,info⟩,⟨p+48,8,align⟩,⟨p+56,8,stride⟩]

abbrev Name := List Nat

def pool (names : List Name) := 0 :: names.flatMap (fun n => n ++ [0])

def offset (name : Name) : List Name → Nat
  | [] => 1
  | n :: ns => if n == name then 1 else n.length + 1 + offset name ns

def literalCells (p : Nat) (xs : List Nat) :=
  xs.indexed.map fun (i,x) => Cell.mk (p+i) 1 x

structure Symbol where
  name : Name
  info : Nat
  shndx : Nat
  value : Nat
  size : Nat

def symbolCells (names : List Name) (p : Nat) (s : Symbol) : List Cell :=
  [⟨p,4,offset s.name names⟩,⟨p+4,1,s.info⟩,⟨p+5,1,0⟩,⟨p+6,2,s.shndx⟩,
   ⟨p+8,8,s.value⟩,⟨p+16,8,s.size⟩]

def labels (j : Job) : List Symbol :=
  let placed := (slots j).indexed.flatMap fun (i,s) =>
    s.part.symbols.filterMap fun (sym,info) =>
      if labelMatches j s.part sym then
        some (Symbol.mk sym.name info (i+1) (s.base.address+sym.value) sym.size)
      else none
  match j.setting with
  | some x => placed ++ [⟨settingName,16,0xfff1,x,0⟩]
  | none => placed

/-- Only cells before the first load contribution or after the last
contribution belong to the directory. The null rows are also required to be zero. -/
structure Directory where
  body : Nat
  limit : Nat
  shoff : Nat
  shnum : Nat
  head : List Cell
  tail : List Cell

def Directory.cells (d : Directory) := d.head ++ d.tail
def Directory.size (d : Directory) := d.shoff + d.shnum*64

def directory (j : Job) : Directory :=
  let syms := labels j
  let locals := syms.filter (fun s => s.info < 16)
  let ordered := locals ++ syms.filter (fun s => s.info ≥ 16)
  let names := ordered.map Symbol.name
  let str := pool names
  let secs := slots j
  let tables := [".symtab",".strtab",".shstrtab"].map (fun n => n.toList.map Char.toNat)
  let snames := secs.map (fun s => s.part.name) ++ tables
  let shstr := pool snames
  let sy := fileEnd j
  let st := sy + (names.length+1)*24
  let sh := st + str.length
  let shoff := (sh + shstr.length + 7) / 8 * 8
  let count := secs.length + 4
  let hdr := elfHeader (target (layout j) j.start) (programs j).length shoff count
  let ph := (programs j).indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let rows := ordered.indexed.flatMap fun (i,s) => symbolCells names (sy+(i+1)*24) s
  let sections := secs.indexed.flatMap fun (i,s) =>
    sectionCells (shoff+(i+1)*64) (offset s.part.name snames) (if s.part.zeroFill then 8 else 1)
      (s.part.flags &&& 7)
      s.base.address s.file s.part.size 0 0 (max 1 s.part.alignment) 0
  let a := shoff + (secs.length+1)*64
  let index := fun (name : String) => offset (name.toList.map Char.toNat) snames
  let symtab := sectionCells a (index ".symtab") 2 0 0 sy (st-sy) (secs.length+2)
    (locals.length+1) 8 24
  let strtab := sectionCells (a+64) (index ".strtab") 3 0 0 st str.length 0 0 1 0
  let shstrtab := sectionCells (a+128) (index ".shstrtab") 3 0 0 sh shstr.length 0 0 1 0
  ⟨beginAt j,sy,shoff,count,hdr ++ ph,
    literalCells sy (List.replicate 24 0) ++ rows ++ literalCells st str ++ literalCells sh shstr ++
    literalCells shoff (List.replicate 64 0) ++ sections ++ symtab ++ strtab ++ shstrtab⟩

end LinkReference
