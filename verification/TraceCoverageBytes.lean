/-! Complete little-endian ELF files for the trace tests, including section headers.
GNU as 2.44 assembled the following as exit.s, with and without --defsym FRAME=1.

    .globl _start
    .type _start,@function
    _start:
    .ifdef FRAME
    .cfi_sections .sframe
    .cfi_startproc
    .endif
    mov $60,%eax
    mov $37,%edi
    syscall
    .ifdef FRAME
    .cfi_endproc
    .endif
    .size _start,.-_start

With ld.bfd a symlink to the release Bald binary, the commands were

    as -o bare.o exit.s
    as --defsym FRAME=1 -o frame.o exit.s
    ./ld.bfd -static -s -z noseparate-code -o bare bare.o
    ./ld.bfd -static -s -z noseparate-code -o frame frame.o

Both programs exit with status 37. Each line below holds up to eight ELF64 words.
-/
namespace TraceCoverage

private def words (xs : List Nat) : ByteArray :=
  ⟨(xs.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w >>> (8*i))).toArray⟩

def object : ByteArray := words [
  0x10102464c457f, 0, 0x1003e0001, 0, 0, 0xb8, 0x4000000000, 0x6000700400000,
  0x25bf0000003cb8, 0x50f0000, 0, 0, 0, 0x1001200000001, 0, 0xc,
  0x74726174735f00, 0x6261746d79732e00, 0x6261747274732e00, 0x7472747368732e00, 0x747865742e006261, 0x2e00617461642e00, 0x737362, 0,
  0, 0, 0, 0, 0, 0, 0, 0x10000001b,
  6, 0, 0x40, 0xc, 0, 1, 0, 0x100000021,
  3, 0, 0x4c, 0, 0, 1, 0, 0x800000027,
  3, 0, 0x4c, 0, 0, 1, 0, 0x200000001,
  0, 0, 0x50, 0x30, 0x100000005, 8, 0x18, 0x300000009,
  0, 0, 0x80, 8, 0, 1, 0, 0x300000011,
  0, 0, 0x88, 0x2c, 0, 1, 0]

def image : ByteArray := words [
  0x10102464c457f, 0, 0x1003e0002, 0x400078, 0x40, 0xa0, 0x38004000000000, 0x2000300400001,
  0x500000001, 0, 0x400000, 0x400000, 0x84, 0x84, 0x1000, 0x25bf0000003cb8,
  0x50f0000, 0x2e00747865742e00, 0x6261747274736873, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0x100000001, 6, 0x400078, 0x78,
  0xc, 0, 1, 0, 0x300000007, 0, 0, 0x88,
  0x11, 0, 1, 0]

def framedObject : ByteArray := words [
  0x10102464c457f, 0, 0x1003e0001, 0, 0, 0x150, 0x4000000000, 0x8000900400000,
  0x25bf0000003cb8, 0x50f0000, 0xf800030002dee2, 0x100000001, 3, 0x14, 0xc, 1,
  0x80300, 0, 0, 0, 0xfff1000000000001, 1, 0, 0x1000300000000,
  0, 0, 0x1001200000007, 0, 0xc, 0x5f00454d41524600, 0x7472617473, 0x1c,
  0x200000002, 0, 0x6261746d79732e00, 0x6261747274732e00, 0x7472747368732e00, 0x747865742e006261, 0x2e00617461642e00, 0x6c65722e00737362,
  0x656d617266732e61, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0x10000001b, 6, 0, 0x40, 0xc, 0,
  1, 0, 0x100000021, 3, 0, 0x4c, 0, 0,
  1, 0, 0x800000027, 3, 0, 0x4c, 0, 0,
  1, 0, 0x100000031, 2, 0, 0x50, 0x33, 0,
  8, 0, 0x40000002c, 0x40, 0, 0xf8, 0x18, 0x400000006,
  8, 0x18, 0x200000001, 0, 0, 0x88, 0x60, 0x300000007,
  8, 0x18, 0x300000009, 0, 0, 0xe8, 0xe, 0,
  1, 0, 0x300000011, 0, 0, 0x110, 0x39, 0,
  1, 0]

def framedImage : ByteArray := words [
  0x10102464c457f, 0, 0x1003e0002, 0x4000b0, 0x40, 0x118, 0x38004000000000, 0x3000400400002,
  0x500000001, 0, 0x400000, 0x400000, 0xf3, 0xf3, 0x1000, 0x46474e554,
  0xc0, 0x4000c0, 0x4000c0, 0x33, 0x33, 8, 0x25bf0000003cb8, 0x50f0000,
  0xf800030102dee2, 0x100000001, 3, 0xfffffff000000014, 0xc, 1, 0x80300, 0x2e00747865742e00,
  0x2e00656d61726673, 0x6261747274736873, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0x100000001, 6, 0x4000b0, 0xb0, 0xc,
  0, 1, 0, 0x100000007, 2, 0x4000c0, 0xc0, 0x33,
  0, 8, 0, 0x30000000f, 0, 0, 0xf8, 0x19,
  0, 1, 0]

end TraceCoverage
