import LinkReferenceDynamicExceptions
import LinkReferenceTls
import LinkReferenceDynamicRuntimeLabels

/-! The part of the Linux x86-64 glibc ABI that a link can name, and
the entry stub that a PIE receives when it starts through glibc. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf
open Relr.Dynamic.PltX86 (disp)

def soname := ascii "libc.so.6"

def function (name version : String) : Import :=
  ⟨ascii name,2,soname,some (ascii version)⟩

def start := function "__libc_start_main" "GLIBC_2.34"

/-- GCC and Clang can turn the same fortified call into different
checked entry points, including a va_list wrapper in Clang. -/
def fortified := ["__memcpy_chk","__memmove_chk","__memset_chk","__printf_chk","__vprintf_chk",
  "__snprintf_chk","__vsnprintf_chk"]

def checks := function "__stack_chk_fail" "GLIBC_2.4" ::
  fortified.map (function · "GLIBC_2.3.4")

/-- The external ABI is explicit. No simulated definition or guessed
address for either glibc or the interpreter is added to the input. -/
def functions :=
  ["pthread_create","pthread_join","dlopen","dlclose","dlsym","dlerror","pthread_key_create",
    "pthread_key_delete","pthread_setspecific"].map (function · "GLIBC_2.34") ++
  ["puts","printf","snprintf","vsnprintf","getenv","getpid","backtrace","write","exit","_Exit","abort",
    "__cxa_atexit",
    "dl_iterate_phdr","free","__errno_location","writev","readlink","strlen","memset","getcwd",
    "close","read","calloc","syscall","mmap64","malloc","bcmp","realloc","munmap","open64",
    "memmove","lseek64","posix_memalign"].map (function · "GLIBC_2.2.5") ++
  [function "realpath" "GLIBC_2.3", function "__xpg_strerror_r" "GLIBC_2.3.4",
    function "memcpy" "GLIBC_2.14", function "__cxa_thread_atexit_impl" "GLIBC_2.18",
    function "statx" "GLIBC_2.28", function "gettid" "GLIBC_2.30",
    function "stat64" "GLIBC_2.33", function "fstat64" "GLIBC_2.33"] ++ checks

def unwind (name version : String) : Import :=
  ⟨ascii ("_Unwind_" ++ name),2,Cxx.resume.provider,some (ascii version)⟩

def unwindFunctions :=
  ["GetRegionStart","GetTextRelBase","RaiseException","GetLanguageSpecificData","GetIP",
    "GetDataRelBase","SetGR","SetIP","DeleteException","Resume"].map (unwind · "GCC_3.0") ++
  [unwind "Backtrace" "GCC_3.3",unwind "GetIPInfo" "GCC_4.2.0"]

def system (rust : Option RustStd.Library) (n : Name) :=
  n == soname || Cxx.functions.any (·.provider == n) || rust.any (·.soname == n)

/-- Pass the interpreter's finalizer in r9. Pop argc and pass argv,
align the stack and push the seventh argument (stack_end). Glibc 2.34+
takes null init/fini. The last instruction here starts lea main(%rip),%rdi. -/
def prologue : List Nat :=
  [0x31,0xed, 0x49,0x89,0xd1, 0x5e, 0x48,0x89,0xe2, 0x48,0x83,0xe4,0xf0,
    0x50,0x54, 0x45,0x31,0xc0, 0x31,0xc9, 0x48,0x8d,0x3d]

def mainPC := prologue.length + 4
def call : Reference := ⟨mainPC+1,1,".text",2^64-4⟩

def stub (entry : Nat) :=
  prologue ++ Relr.serialize 4 false [disp entry mainPC] ++ [0xe8,0,0,0,0,0xf4]

end LinkReference.Dynamic.Libc
