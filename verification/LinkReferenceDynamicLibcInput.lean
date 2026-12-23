import LinkReferenceDynamicExceptions
import LinkReferenceTls
import LinkReferenceDynamicRuntimeLabels

/-! Functions of the Linux x86-64 glibc ABI, with their versions. Those that
compilers call in checked code are listed on their own. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf
open Relr.Dynamic.PltX86 (disp)

def soname := ascii "libc.so.6"

def function (name version : String) : Import :=
  ⟨ascii name,2,soname,some (ascii version)⟩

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

end LinkReference.Dynamic.Libc
