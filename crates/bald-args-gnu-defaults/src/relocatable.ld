/* Bald's section collection for -r: every section keeps its name, so that a
   -ffunction-sections object stays collectable, and starts at zero. */
SECTIONS
{
  .note.gnu.build-id 0 : { *(.note.gnu.build-id) }
  .init 0 : { KEEP(*(SORT_NONE(.init))) }
  .plt 0 : { *(.plt) }
  .text 0 : { *(.text .stub) }
  .fini 0 : { KEEP(*(SORT_NONE(.fini))) }
  .rodata 0 : { *(.rodata) }
  .rodata1 0 : { *(.rodata1) }
  .eh_frame 0 : { KEEP(*(.eh_frame)) }
  .sframe 0 : { *(.sframe) }
  .gcc_except_table 0 : { *(.gcc_except_table) }
  .note.GNU-stack 0 : { *(.note.GNU-stack) }
  .note.gnu.property 0 : { *(.note.gnu.property) }
  .note.ABI-tag 0 : { *(.note.ABI-tag) }
  .tdata 0 : { *(.tdata) }
  .tbss 0 : { *(.tbss) }
  .jcr 0 : { KEEP(*(.jcr)) }
  .got 0 : { *(.got) }
  .data 0 : { *(.data) }
  .data1 0 : { *(.data1) }
  .bss 0 : { *(.bss) }
  .lbss 0 : { *(.lbss) }
  .lrodata 0 : { *(.lrodata) }
  .ldata 0 : { *(.ldata) }
  .comment 0 : { *(.comment) }
}
