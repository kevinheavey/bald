// The release client walks the loader's program headers on x86-64 Linux.
#define _GNU_SOURCE
#include <link.h>
#include <stddef.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int (*visit)(struct dl_phdr_info *, size_t, void *);
_Static_assert(_Generic(&dl_iterate_phdr, int (*)(visit, void *): 1, default: 0), "loader callback");
_Static_assert(_Generic(&madvise, int (*)(void *, size_t, int): 1, default: 0), "advice");
_Static_assert(sizeof(struct dl_phdr_info) == 64 && _Alignof(struct dl_phdr_info) == 8, "loader record");
_Static_assert(sizeof(Elf64_Phdr) == 56 && _Alignof(Elf64_Phdr) == 8, "program header");
_Static_assert(offsetof(struct dl_phdr_info, dlpi_addr) == 0, "image base");
_Static_assert(offsetof(struct dl_phdr_info, dlpi_name) == 8, "name");
_Static_assert(offsetof(struct dl_phdr_info, dlpi_phdr) == 16, "headers");
_Static_assert(offsetof(struct dl_phdr_info, dlpi_phnum) == 24, "count");
_Static_assert(offsetof(Elf64_Phdr, p_type) == 0 && offsetof(Elf64_Phdr, p_flags) == 4, "segment");
_Static_assert(offsetof(Elf64_Phdr, p_vaddr) == 16 && offsetof(Elf64_Phdr, p_memsz) == 40, "memory");
_Static_assert(PT_LOAD == 1 && PF_W == 2 && MADV_DONTNEED == 4, "release constants");
_Static_assert(STDOUT_FILENO == 1 && STDERR_FILENO == 2, "stream descriptors");
