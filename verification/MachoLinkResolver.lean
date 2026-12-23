import MachoLinkInput

/-! Symbols with a resolver, as `.symbol_resolver` makes them. The code
at such a name returns the address of the function to use on this machine.

Each object that has one is changed into one that needs nothing special.
The name moves to a stub, which jumps to the address in a pointer. At first
the pointer leads to a helper that calls the resolver, stores its result in
the pointer and jumps there. Layout, relocation and the audit then see
ordinary code and data. Clang emits the same code for `ifunc` by itself.

Only other images can tell. The export trie names both the stub and the
resolver, and dyld calls the resolver itself when it binds the name. -/
namespace MachoLink
open CoreLink

namespace Resolver

/-- The stub, and the helper after it. The helper keeps every register that can hold an argument. -/
def arm : List Nat := [
  0x90000010,  -- adrp x16, pointer
  0xf9400210,  -- ldr x16, [x16, pointer]
  0xd61f0200,  -- br x16
  0xa9b27bfd,  -- stp x29, x30, [sp, #-224]!
  0x910003fd,  -- mov x29, sp
  0xa90107e0,  -- stp x0, x1, [sp, #16]
  0xa9020fe2,  -- stp x2, x3, [sp, #32]
  0xa90317e4,  -- stp x4, x5, [sp, #48]
  0xa9041fe6,  -- stp x6, x7, [sp, #64]
  0xf9002be8,  -- str x8, [sp, #80]
  0xad0307e0,  -- stp q0, q1, [sp, #96]
  0xad040fe2,  -- stp q2, q3, [sp, #128]
  0xad0517e4,  -- stp q4, q5, [sp, #160]
  0xad061fe6,  -- stp q6, q7, [sp, #192]
  0x94000000,  -- bl resolver
  0x90000010,  -- adrp x16, pointer
  0xf9000200,  -- str x0, [x16, pointer]
  0xaa0003f0,  -- mov x16, x0
  0xad461fe6,  -- ldp q6, q7, [sp, #192]
  0xad4517e4,  -- ldp q4, q5, [sp, #160]
  0xad440fe2,  -- ldp q2, q3, [sp, #128]
  0xad4307e0,  -- ldp q0, q1, [sp, #96]
  0xf9402be8,  -- ldr x8, [sp, #80]
  0xa9441fe6,  -- ldp x6, x7, [sp, #64]
  0xa94317e4,  -- ldp x4, x5, [sp, #48]
  0xa9420fe2,  -- ldp x2, x3, [sp, #32]
  0xa94107e0,  -- ldp x0, x1, [sp, #16]
  0xa8ce7bfd,  -- ldp x29, x30, [sp], #224
  0xd61f0200]  -- br x16

/-- The same for x86-64. `%al` counts the vector registers of a variadic call, and `%r10` belongs to nested functions. -/
def intel : List UInt8 := [
  0xff,0x25,0x00,0x00,0x00,0x00,  -- jmpq *pointer(%rip)
  0x55,  -- pushq %rbp
  0x48,0x89,0xe5,  -- movq %rsp, %rbp
  0x48,0x81,0xec,0xc0,0x00,0x00,0x00,  -- subq $0xc0, %rsp
  0x48,0x89,0x3c,0x24,  -- movq %rdi, (%rsp)
  0x48,0x89,0x74,0x24,0x08,  -- movq %rsi, 0x8(%rsp)
  0x48,0x89,0x54,0x24,0x10,  -- movq %rdx, 0x10(%rsp)
  0x48,0x89,0x4c,0x24,0x18,  -- movq %rcx, 0x18(%rsp)
  0x4c,0x89,0x44,0x24,0x20,  -- movq %r8, 0x20(%rsp)
  0x4c,0x89,0x4c,0x24,0x28,  -- movq %r9, 0x28(%rsp)
  0x48,0x89,0x44,0x24,0x30,  -- movq %rax, 0x30(%rsp)
  0x4c,0x89,0x54,0x24,0x38,  -- movq %r10, 0x38(%rsp)
  0x0f,0x29,0x44,0x24,0x40,  -- movaps %xmm0, 0x40(%rsp)
  0x0f,0x29,0x4c,0x24,0x50,  -- movaps %xmm1, 0x50(%rsp)
  0x0f,0x29,0x54,0x24,0x60,  -- movaps %xmm2, 0x60(%rsp)
  0x0f,0x29,0x5c,0x24,0x70,  -- movaps %xmm3, 0x70(%rsp)
  0x0f,0x29,0xa4,0x24,0x80,0x00,0x00,0x00,  -- movaps %xmm4, 0x80(%rsp)
  0x0f,0x29,0xac,0x24,0x90,0x00,0x00,0x00,  -- movaps %xmm5, 0x90(%rsp)
  0x0f,0x29,0xb4,0x24,0xa0,0x00,0x00,0x00,  -- movaps %xmm6, 0xa0(%rsp)
  0x0f,0x29,0xbc,0x24,0xb0,0x00,0x00,0x00,  -- movaps %xmm7, 0xb0(%rsp)
  0xe8,0x00,0x00,0x00,0x00,  -- callq resolver
  0x48,0x89,0x05,0x00,0x00,0x00,0x00,  -- movq %rax, pointer(%rip)
  0x49,0x89,0xc3,  -- movq %rax, %r11
  0x48,0x8b,0x3c,0x24,  -- movq (%rsp), %rdi
  0x48,0x8b,0x74,0x24,0x08,  -- movq 0x8(%rsp), %rsi
  0x48,0x8b,0x54,0x24,0x10,  -- movq 0x10(%rsp), %rdx
  0x48,0x8b,0x4c,0x24,0x18,  -- movq 0x18(%rsp), %rcx
  0x4c,0x8b,0x44,0x24,0x20,  -- movq 0x20(%rsp), %r8
  0x4c,0x8b,0x4c,0x24,0x28,  -- movq 0x28(%rsp), %r9
  0x48,0x8b,0x44,0x24,0x30,  -- movq 0x30(%rsp), %rax
  0x4c,0x8b,0x54,0x24,0x38,  -- movq 0x38(%rsp), %r10
  0x0f,0x28,0x44,0x24,0x40,  -- movaps 0x40(%rsp), %xmm0
  0x0f,0x28,0x4c,0x24,0x50,  -- movaps 0x50(%rsp), %xmm1
  0x0f,0x28,0x54,0x24,0x60,  -- movaps 0x60(%rsp), %xmm2
  0x0f,0x28,0x5c,0x24,0x70,  -- movaps 0x70(%rsp), %xmm3
  0x0f,0x28,0xa4,0x24,0x80,0x00,0x00,0x00,  -- movaps 0x80(%rsp), %xmm4
  0x0f,0x28,0xac,0x24,0x90,0x00,0x00,0x00,  -- movaps 0x90(%rsp), %xmm5
  0x0f,0x28,0xb4,0x24,0xa0,0x00,0x00,0x00,  -- movaps 0xa0(%rsp), %xmm6
  0x0f,0x28,0xbc,0x24,0xb0,0x00,0x00,0x00,  -- movaps 0xb0(%rsp), %xmm7
  0xc9,  -- leave
  0x41,0xff,0xe3]  -- jmpq *%r11

structure Code where
  bytes : ByteArray
  /-- Where the helper starts. -/
  helper : Nat
  /-- Given the symbols of the pointer and the resolver. -/
  fixups : Nat → Nat → Array Fixup

private def fixup (offset code : Nat) (pcrel : Bool) (symbol : Nat) : Fixup := ⟨offset,⟨code,4,pcrel,none⟩,.symbol symbol,0⟩

/-- With ARM64_RELOC_BRANCH26, PAGE21 and PAGEOFF12, or X86_64_RELOC_SIGNED and BRANCH, by their numbers. -/
def code : Arch → Option Code
  | .arm64 => some ⟨join (arm.map (le 4)),12,fun pointer resolver =>
      #[fixup 0 3 true pointer,fixup 4 4 false pointer,fixup 56 2 true resolver,fixup 60 3 true pointer,fixup 64 4 false pointer]⟩
  | .x64 => some ⟨⟨intel.toArray⟩,6,fun pointer resolver =>
      #[fixup 2 1 true pointer,fixup 0x6d 2 true resolver,fixup 0x74 1 true pointer]⟩
  | .arm64e => none

/-- Records about code belong to the resolver, whose code they describe. -/
def describesCode (s : Section) : Bool :=
  s.segment == "__LD" && s.name == "__compact_unwind" || s.segment == "__TEXT" && s.name == "__eh_frame"

def Target.move (from_ to : Nat) : Target → Target
  | .symbol i => .symbol (if i == from_ then to else i)
  | t => t

/-- Give symbol `i` a stub, a pointer and a helper. -/
def split (f : ObjectFile) (i : Nat) (s : Symbol) : Result ObjectFile := do
  let some code := code f.arch | throw s!"{s.name}: symbol resolvers are unsupported for arm64e"
  let .inside _ := s.location | throw s!"{s.name}: a resolver has to be code in this object"
  let function := f.symbols.size
  let pointer := function+1
  let text := f.sections.size
  -- Any addresses will do that no other section has.
  let address := (f.sections.foldl (fun n t => max n (t.address+t.size)) 0+15)/16*16
  let slot := (address+code.bytes.size+15)/16*16
  let own := fun (name : String) (section_ value desc : Nat) =>
    ({ name, location := .inside section_, value, external := false, hidden := false, desc } : Symbol)
  let sections := f.sections.map fun t => if !describesCode t then t else
    { t with fixups := t.fixups.map fun q =>
        { q with target := Target.move i function q.target, kind := { q.kind with minus := q.kind.minus.map (Target.move i function) } } }
  return { f with
    -- N_SYMBOL_RESOLVER goes away, and N_ALT_ENTRY stays with the function.
    symbols := (f.symbols.set! i { s with location := .inside text, value := address, desc := s.desc &&& 0xfcff }) ++
      #[{ own (s.name++".resolver") 0 s.value (s.desc &&& 0x200) with location := s.location },own (s.name++".pointer") (text+1) slot 0]
    sections := sections ++ #[
      { segment := "__TEXT", name := "__text", flags := 0x80000400, align := 4, address, size := code.bytes.size, data := code.bytes
        fixups := code.fixups pointer function, reserved1 := 0, reserved2 := 0 },
      { segment := "__DATA", name := "__data", flags := 0, align := 8, address := slot, size := 8, data := le 8 (address+code.helper)
        fixups := #[⟨0,⟨0,8,false,none⟩,.section_ text,0⟩], reserved1 := 0, reserved2 := 0 }]
    resolvers := f.resolvers.push (i,function) }

end Resolver

/-- N_SYMBOL_RESOLVER. An undefined or common symbol has other things in these bits, such as an alignment. -/
def Symbol.resolver (s : Symbol) : Bool := !(s.location matches .undefined | .common ..) && s.desc &&& 0x100 != 0

/-- Replace each symbol that has a resolver. -/
def ObjectFile.expand (f : ObjectFile) : Result ObjectFile := label f.path do
  let mut out := f
  for i in [0:f.symbols.size] do
    let s := f.symbols[i]!
    if s.resolver then out ← Resolver.split out i s
  return out

end MachoLink
