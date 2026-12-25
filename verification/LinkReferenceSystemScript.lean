import LinkReferenceStaticLink
import SystemLink

/-! Placement scripts of links that the SystemLink stages carry out. -/
namespace LinkReference.System
open Relr.Dynamic LinkObjects

/-- What INSERT adds to when no script has a SECTIONS command of its own, and what -Ttext, -n and -N change.
Sections that it does not name find a place beside similar ones. -/
def standard (base : Nat) (magic : SystemLink.Magic := .demand) : String :=
  let page := if magic == .demand then ". = ALIGN(CONSTANT(MAXPAGESIZE));" else ""
  let data := if magic == .omagic then "" else ". = DATA_SEGMENT_ALIGN(CONSTANT(MAXPAGESIZE), CONSTANT(COMMONPAGESIZE));"
  s!"
  SECTIONS \{
    PROVIDE(__executable_start = {base}); . = {base} + SIZEOF_HEADERS;" ++ "
    .interp : { *(.interp) }
    .note.gnu.property : { *(.note.gnu.property) }
    .note.gnu.build-id : { *(.note.gnu.build-id) }
    .gnu.hash : { *(.gnu.hash) }
    .hash : { *(.hash) }
    .dynsym : { *(.dynsym) }
    .dynstr : { *(.dynstr) }
    .gnu.version : { *(.gnu.version) }
    .gnu.version_d : { *(.gnu.version_d) }
    .gnu.version_r : { *(.gnu.version_r) }
    .rela.dyn : { *(.rela.dyn) }
    .rela.plt : { *(.rela.plt) *(.rela.iplt) }
    " ++ page ++ "
    .init : { KEEP(*(.init)) }
    .plt : { *(.plt) }
    .plt.sec : { *(.plt.sec) }
    .text : { *(.text .text.* .gnu.linkonce.t.*) }
    .fini : { KEEP(*(.fini)) }
    PROVIDE(__etext = .); PROVIDE(_etext = .); PROVIDE(etext = .);
    " ++ page ++ "
    .rodata : { *(.rodata .rodata.* .gnu.linkonce.r.*) }
    .eh_frame_hdr : { *(.eh_frame_hdr) }
    .eh_frame : { KEEP(*(.eh_frame)) }
    .gcc_except_table : { *(.gcc_except_table .gcc_except_table.*) }
    " ++ data ++ "
    .tdata : { *(.tdata .tdata.* .gnu.linkonce.td.*) }
    .tbss : { *(.tbss .tbss.* .gnu.linkonce.tb.*) }
    .preinit_array : { PROVIDE_HIDDEN(__preinit_array_start = .); KEEP(*(.preinit_array)) PROVIDE_HIDDEN(__preinit_array_end = .); }
    .init_array : {
      PROVIDE_HIDDEN(__init_array_start = .);
      KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*) SORT_BY_INIT_PRIORITY(.ctors.*)))
      KEEP(*(.init_array EXCLUDE_FILE(*crtbegin.o *crtbegin?.o *crtend.o *crtend?.o) .ctors))
      PROVIDE_HIDDEN(__init_array_end = .);
    }
    .fini_array : {
      PROVIDE_HIDDEN(__fini_array_start = .);
      KEEP(*(SORT_BY_INIT_PRIORITY(.fini_array.*) SORT_BY_INIT_PRIORITY(.dtors.*)))
      KEEP(*(.fini_array EXCLUDE_FILE(*crtbegin.o *crtbegin?.o *crtend.o *crtend?.o) .dtors))
      PROVIDE_HIDDEN(__fini_array_end = .);
    }
    .data.rel.ro : { *(.data.rel.ro .data.rel.ro.* .gnu.linkonce.d.rel.ro.*) }
    .dynamic : { *(.dynamic) }
    .got : { *(.got) }
    . = DATA_SEGMENT_RELRO_END(0, .);
    .got.plt : { *(.got.plt) }
    .data : { *(.data .data.* .gnu.linkonce.d.*) }
    PROVIDE(_edata = .); PROVIDE(edata = .);
    PROVIDE(__bss_start = .);
    .bss : { *(.dynbss) *(.bss .bss.* .gnu.linkonce.b.*) *(COMMON) }
    PROVIDE(_end = .); PROVIDE(end = .);
    . = DATA_SEGMENT_END(.);
  }"

/-- Read the scripts of a job. `base` is where the image starts if they do not say it. -/
def readScript (text : String) (base : Nat) : ResultOf (ScriptRoots.Roots × SystemLink.Scripted.Source) := do
  let (roots,src) ← ScriptRoots.parse Command.symbol (some text)
  let whole := ScriptSource.whole src
  let (src,_) ← ScriptSource.combine src (standard base) true
  let some src := src | throw "linker script: no SECTIONS"
  return (roots,{← SystemLink.Scripted.read src with adds := !whole})

/-- Whether the freestanding stages can read these scripts. They know
OVERLAY, but not the segment functions, constraints and dynamic segments
that scripts for whole systems use. -/
def freestanding (text : String) : Bool :=
  let read : ResultOf Bool := do
    let (_,src) ← ScriptRoots.parse Command.symbol (some text)
    let (src,_) ← ScriptSource.combine src
    let (src,overlays) ← Overlay.extract src
    if !overlays.isEmpty then return true
    let (src,_) ← ScriptPhdr.extract src none
    let some ts := src.bind Script.layoutTokens | return true
    let some fs := ScriptProvide.pieces (ts.length+1) false ts | return false
    return ((ScriptProvide.render {} fs (ScriptProvide.offers fs)).script.bind Script.script).isSome
  match read with
  | .ok b => b
  | .error _ => false

def segmented (text : String) : Bool :=
  (Script.layoutTokens text).any fun ts => (ts.takeWhile (· != "SECTIONS")).contains "PHDRS"

end LinkReference.System
