/* A closure's code is written at run time, with its own unwind data. */
#include <ffi.h>
#include <stdio.h>
static double add(int a, double b, short c) { return a + b + c; }
static void callback(ffi_cif *cif, void *result, void **args, void *data) { *(ffi_arg *)result = *(int *)args[0] * *(int *)data; }
int main(void) {
    ffi_cif cif, cif2;
    ffi_type *types[] = {&ffi_type_sint, &ffi_type_double, &ffi_type_sshort};
    int a = 3, by = 7;
    double b = 1.5, out;
    short c = -2;
    void *values[] = {&a, &b, &c}, *code;
    if (ffi_prep_cif(&cif, FFI_DEFAULT_ABI, 3, &ffi_type_double, types) || ffi_prep_cif(&cif2, FFI_DEFAULT_ABI, 1, &ffi_type_sint, types)) return 1;
    ffi_call(&cif, FFI_FN(add), &out, values);
    ffi_closure *closure = ffi_closure_alloc(sizeof *closure, &code);
    if (!closure || ffi_prep_closure_loc(closure, &cif2, callback, &by, code)) return 2;
    printf("%g %d\n", out, ((int (*)(int))code)(6));
    ffi_closure_free(closure);
    return 0;
}
