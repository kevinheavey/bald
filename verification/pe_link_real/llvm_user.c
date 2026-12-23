// Compile a small function for each target of a static LLVM.
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <llvm-c/Transforms/PassBuilder.h>
#include <stdio.h>
#include <string.h>

static const char text[] =
    "define i32 @sum(ptr %p, i32 %n) {\n"
    "start:\n  %empty = icmp sle i32 %n, 0\n  br i1 %empty, label %done, label %loop\n"
    "loop:\n  %i = phi i32 [ 0, %start ], [ %next, %loop ]\n  %s = phi i32 [ 0, %start ], [ %t, %loop ]\n"
    "  %q = getelementptr i32, ptr %p, i32 %i\n  %v = load i32, ptr %q\n  %t = add i32 %s, %v\n"
    "  %next = add i32 %i, 1\n  %more = icmp slt i32 %next, %n\n  br i1 %more, label %loop, label %done\n"
    "done:\n  %r = phi i32 [ 0, %start ], [ %t, %loop ]\n  ret i32 %r\n}\n";

int main(void) {
  LLVMInitializeAllTargetInfos();
  LLVMInitializeAllTargets();
  LLVMInitializeAllTargetMCs();
  LLVMInitializeAllAsmPrinters();
  int targets = 0;
  for (LLVMTargetRef t = LLVMGetFirstTarget(); t; t = LLVMGetNextTarget(t)) {
    char triple[64];
    snprintf(triple, sizeof triple, "%s-unknown-unknown", LLVMGetTargetName(t));
    LLVMContextRef context = LLVMContextCreate();
    LLVMModuleRef module;
    char *error = 0;
    LLVMMemoryBufferRef input = LLVMCreateMemoryBufferWithMemoryRangeCopy(text, sizeof text - 1, "sum");
    if (LLVMParseIRInContext(context, input, &module, &error)) return puts(error), 1;
    LLVMTargetMachineRef machine =
        LLVMCreateTargetMachine(t, triple, "", "", LLVMCodeGenLevelDefault, LLVMRelocPIC, LLVMCodeModelDefault);
    if (!machine) continue;
    LLVMSetTarget(module, triple);
    LLVMTargetDataRef layout = LLVMCreateTargetDataLayout(machine);
    LLVMSetModuleDataLayout(module, layout);
    LLVMPassBuilderOptionsRef options = LLVMCreatePassBuilderOptions();
    LLVMErrorRef failed = LLVMRunPasses(module, "default<O2>", machine, options);
    if (failed) return puts(LLVMGetErrorMessage(failed)), 2;
    if (!strncmp(triple, "x86-64", 6) || !strncmp(triple, "aarch64-", 8)) {
      LLVMMemoryBufferRef output;
      if (LLVMTargetMachineEmitToMemoryBuffer(machine, module, LLVMAssemblyFile, &error, &output)) return puts(error), 3;
      fwrite(LLVMGetBufferStart(output), 1, LLVMGetBufferSize(output), stdout);
    }
    char *ir = LLVMPrintModuleToString(module);
    unsigned hash = 0;
    for (char *c = ir; *c; ++c) hash = hash * 31 + (unsigned char)*c;
    printf("%s %u %u\n", LLVMGetTargetName(t), (unsigned)strlen(ir), hash);
    ++targets;
  }
  printf("%d targets\n", targets);
  return targets == 0;
}
