/* Executed by the three bare-metal guests. The two objects use real
   instruction relocations and machine code for the entire call chain. */
#if __SIZEOF_LONG__ == 8
#define PTR .dword
#define LOAD ld
#else
#define PTR .word
#define LOAD lw
#endif
#define W __SIZEOF_LONG__

#ifdef PROVIDER
.text
.globl choose
.type choose,@gnu_indirect_function
.type private_choose,@gnu_indirect_function
choose:
private_choose:
#ifdef __riscv
    lla a0,.Lhook
#else
    la.local $a0,.Lhook
#endif
    ret

.globl hook
.type hook,@function
hook:
.Lhook:
#ifdef __riscv
    addi a0,a0,7
#else
    addi.w $a0,$a0,7
#endif
    ret

.globl dynamic_pair
.type dynamic_pair,@function
dynamic_pair:
#ifdef __riscv
    la.tls.gd a0,thread
#else
    la.tls.gd $a0,thread
#endif
    ret

.globl descriptor
.type descriptor,@function
descriptor:
#ifdef __riscv
.Ldesc:
    auipc a0,%tlsdesc_hi(thread)
    LOAD t0,%tlsdesc_load_lo(.Ldesc)(a0)
    addi a0,a0,%tlsdesc_add_lo(.Ldesc)
    jalr t0,t0,%tlsdesc_call(.Ldesc)
    add a0,a0,tp
#else
    move $t1,$ra
    la.tls.desc $a0,thread
    move $ra,$t1
    add.w $a0,$a0,$tp
#endif
    ret

.section .data,"aw",@progbits
.balign W
.globl item
.type item,@object
item: PTR item,98765
.size item,.-item
PTR private_choose

.section .tdata,"awT",@progbits
.balign W
PTR item
.globl thread
.type thread,@tls_object
thread: PTR 3456
.size thread,.-thread
.section .tbss,"awT",@nobits
.space 2*W

.section .init_array,"aw",@init_array
PTR hook
.section .fini_array,"aw",@fini_array
PTR hook

#else
.text
.globl _start
.type _start,@function
_start:
#ifdef __riscv
    tail choose@plt
#else
    b choose
#endif

.type preinit,@function
preinit:
#ifdef __riscv
    la.tls.ie t0,thread
    add t0,t0,tp
    LOAD a0,0(t0)
#else
    la.tls.ie $t0,thread
    add.w $t0,$t0,$tp
    ld.w $a0,$t0,0
#endif
    ret

.section .preinit_array,"aw",@preinit_array
PTR preinit
.section .rodata,"a",@progbits
PTR item
#endif
