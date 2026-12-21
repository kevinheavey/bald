#include <cassert>
#include <dlfcn.h>
#include <elf.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <cstring>
#include <cstdint>

using Step = int (*)(int (*)(int), int);
extern "C" void __register_frame(const void *);
extern "C" void __deregister_frame(const void *);
extern "C" int catch_rust(Step);
int fail(int n) {throw n;}

static int exercise(Step step) {
    assert(step([](int n) {return n;}, 38) == 42);
    try {
        step(fail, 40);
        return 1;
    } catch (int n) {
        assert(n == 42);
    }
    assert(catch_rust(step) == 42);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 3 && !std::strcmp(argv[1], "--shared")) {
        // The system loader discovers both libraries' PT_GNU_EH_FRAME.
        auto lib = dlopen(argv[2], RTLD_LAZY | RTLD_LOCAL);
        assert(lib);
        auto step = reinterpret_cast<Step>(dlsym(lib, "cpp_step"));
        assert(step);
        int status = exercise(step);
        assert(dlclose(lib) == 0);
        return status;
    }
    assert(argc == 2);
    int fd = open(argv[1], O_RDONLY);
    struct stat st;
    assert(fd >= 0 && fstat(fd, &st) == 0);
    auto file = static_cast<char *>(mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0));
    assert(file != MAP_FAILED);
    // Only load-segment bytes participate. A zero tail after the last
    // load terminates GNU ld's frame stream for __register_frame.
    auto image = static_cast<char *>(mmap(nullptr, st.st_size+4, PROT_READ|PROT_WRITE,
                                         MAP_PRIVATE|MAP_ANONYMOUS, -1, 0));
    assert(image != MAP_FAILED);
    close(fd);
    auto eh = reinterpret_cast<const Elf64_Ehdr *>(file);
    auto ph = reinterpret_cast<const Elf64_Phdr *>(file + eh->e_phoff);
    const char *frames = nullptr;
    uintptr_t origin = 0;
    for (unsigned i = 0; i < eh->e_phnum; ++i) {
        auto p = ph[i];
        if (p.p_type == PT_LOAD) {
            if (!origin) origin = p.p_vaddr-p.p_offset;
            assert(p.p_vaddr == origin+p.p_offset && p.p_filesz == p.p_memsz);
            assert(p.p_offset+p.p_filesz <= static_cast<size_t>(st.st_size));
            std::memcpy(image+p.p_offset, file+p.p_offset, p.p_filesz);
            int prot = PROT_READ | ((p.p_flags & PF_X) ? PROT_EXEC : 0);
            assert(mprotect(image+p.p_offset, p.p_filesz, prot) == 0);
        }
        if (p.p_type == PT_GNU_EH_FRAME) {
            auto ptr = file + p.p_offset + 4;
            int32_t delta;
            std::memcpy(&delta, ptr, 4);
            frames = image + p.p_offset + 4 + delta;
        }
    }
    assert(origin && frames);
    __register_frame(frames);
    auto step = reinterpret_cast<Step>(image + (eh->e_entry-origin));
    int status = exercise(step);
    __deregister_frame(frames);
    munmap(image, st.st_size+4);
    munmap(file, st.st_size);
    return status;
}
