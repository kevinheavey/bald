// Verify the ABI used by the callback fixture against the installed glibc.
#define _GNU_SOURCE
#include <link.h>
#include <stddef.h>
#include <stdint.h>

typedef struct dl_phdr_info Info;
typedef Elf64_Phdr Header;

#define CHECK_FIELD(T, field, offset, type) \
    _Static_assert(offsetof(T, field) == offset, #T "." #field " offset"); \
    _Static_assert(_Generic(((T *)0)->field, type: 1, default: 0), #T "." #field " type")

_Static_assert(sizeof(Info) == 64 && _Alignof(Info) == 8, "loader record");
CHECK_FIELD(Info, dlpi_addr, 0, uint64_t);
CHECK_FIELD(Info, dlpi_name, 8, const char *);
CHECK_FIELD(Info, dlpi_phdr, 16, const Header *);
CHECK_FIELD(Info, dlpi_phnum, 24, uint16_t);
CHECK_FIELD(Info, dlpi_adds, 32, unsigned long long);
CHECK_FIELD(Info, dlpi_subs, 40, unsigned long long);
CHECK_FIELD(Info, dlpi_tls_modid, 48, size_t);
CHECK_FIELD(Info, dlpi_tls_data, 56, void *);

_Static_assert(sizeof(Header) == 56 && _Alignof(Header) == 8, "ELF program header");
CHECK_FIELD(Header, p_type, 0, uint32_t);
CHECK_FIELD(Header, p_flags, 4, uint32_t);
CHECK_FIELD(Header, p_offset, 8, uint64_t);
CHECK_FIELD(Header, p_vaddr, 16, uint64_t);
CHECK_FIELD(Header, p_paddr, 24, uint64_t);
CHECK_FIELD(Header, p_filesz, 32, uint64_t);
CHECK_FIELD(Header, p_memsz, 40, uint64_t);
CHECK_FIELD(Header, p_align, 48, uint64_t);

typedef int (*Visit)(Info *, size_t, void *);
_Static_assert(_Generic(&dl_iterate_phdr, int (*)(Visit, void *): 1, default: 0), "callback ABI");
