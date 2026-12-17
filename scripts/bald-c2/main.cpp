// Experimental single-use /GL backend for Bald. See clanker-docs/msvc-ltcg.md.
// The interfaces below are private to the tested Hostx64 toolset. Keep
// compiler state and ABI failures isolated from the linker process.
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <winver.h>
#include <algorithm>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <utility>
#include <vector>

#if !defined(_M_X64)
#error Build the backend with the x64 host compiler
#endif

[[noreturn]] static void fail(const char *reason) {
    fprintf(stderr, "bald-c2: %s\n", reason);
    exit(1);
}

static void require(bool ok, const char *reason) {
    if (!ok)
        fail(reason);
}

static const GUID gl_class = {0x0cb3fe38, 0xd9a5, 0x4dab, {0xac,0x9b,0xd6,0xb6,0x22,0x26,0x53,0xc2}};
static const GUID handler_id = {0x0737f2d8, 0x976c, 0x4a67, {0xa9,0x50,0x45,0x6c,0xc5,0xa6,0x5d,0xb4}};
static const GUID generator_id = {0x512179b7, 0xae57, 0x40a2, {0xac,0x1e,0x59,0x86,0x58,0x6a,0x6e,0x4d}};
static const GUID extended_symbol_id = {0xf23aafa9, 0x3655, 0x4b33, {0xa8,0x4d,0x1e,0xeb,0xfc,0xe2,0x32,0xd3}};
static const GUID image_id = {0xa9470bb0, 0x911f, 0x11d1, {0xa7,0x12,0,0x60,8,0x3e,0x8c,0x78}};
static const GUID progress_id = {0xc0c21495, 0x7642, 0x4e6b, {0x81,0x81,0x94,0xca,0x77,0x89,0xb2,0x41}};

// The first three slots follow IUnknown. Remaining slots are specific
// to the requested interface. C2 reuses its enumerators and buffers.
struct Interface {
    void **slots;

    template<class... Args> void call(unsigned slot, Args... args) {
        using Method = HRESULT (*)(Interface *, Args...);
        HRESULT hr = reinterpret_cast<Method>(slots[slot])(this, args...);
        if (FAILED(hr)) {
            fprintf(stderr, "bald-c2: compiler method %u failed (HRESULT 0x%08lx)\n", slot, hr);
            exit(1);
        }
    }

    void release() {
        reinterpret_cast<ULONG (*)(Interface *)>(slots[2])(this);
    }

    Interface *query(const GUID &iid) {
        Interface *out = nullptr;
        call(0, &iid, &out);
        return out;
    }

    Interface *get(unsigned slot) {
        Interface *out = nullptr;
        call(slot, &out);
        require(out != nullptr, "missing compiler interface");
        return out;
    }

    Interface *next() {
        Interface *item = nullptr;
        DWORD count = 0;
        call(3, 1u, &item, &count);
        return count ? item : nullptr;
    }

    DWORD value(unsigned slot) {
        DWORD result = 0;
        call(slot, &result);
        return result;
    }

    void append_to(std::string &out) {
        const char *data = nullptr;
        DWORD length = 0;
        call(3, &data, &length);
        require(!length || data, "null compiler buffer");
        if (length)
            out.append(data, length);
    }

    std::string copy() {
        std::string data;
        append_to(data);
        return data;
    }

    void append_buffer(unsigned slot, std::string &out) {
        Interface *b = get(slot);
        b->append_to(out);
        b->release();
    }

    std::string buffer(unsigned slot) {
        std::string data;
        append_buffer(slot, data);
        return data;
    }
};

#include "coff.h"
#include "inputs.h"
#include "selection.h"

// C2 requests a progress sink even when no progress reporting is needed.
// Host and input buffers are owned by the caller for the entire compilation.
struct Host {
    virtual HRESULT query(const GUID &iid, void **out) {
        *out = iid == progress_id ? this : nullptr;
        return *out ? S_OK : E_NOINTERFACE;
    }
    virtual ULONG add_ref() { return 2; }
    virtual ULONG release() { return 1; }
    virtual HRESULT report(void *) { return E_NOTIMPL; }
    virtual HRESULT progress(DWORD, DWORD) { return S_OK; }
    // VS 2026 reports a type-server record through this additional slot.
    // As with report(), the caller owns and releases the record.
    virtual HRESULT type_server(void *) { return E_NOTIMPL; }
};

struct Handles {
    std::vector<void *> values;
    virtual HRESULT query(const GUID &, void **out) { *out = nullptr; return E_NOINTERFACE; }
    virtual ULONG add_ref() { return 2; }
    virtual ULONG release() { return 1; }
    virtual HRESULT data(void **out, DWORD *length) {
        if (values.size() > UINT32_MAX / sizeof(void *))
            return E_OUTOFMEMORY;
        *length = static_cast<DWORD>(values.size() * sizeof(void *));
        *out = values.empty() ? nullptr : values.data();
        return S_OK;
    }
};

// The private interfaces have no compatibility guarantee. Match all four
// version fields once, before loading code. Only the original toolset has
// also been exercised with Hostx64 cross-target DLLs.
static bool supported(const VS_FIXEDFILEINFO &v, WORD machine) {
    if (HIWORD(v.dwFileVersionMS) != 19)
        return false;
    const WORD minor = LOWORD(v.dwFileVersionMS);
#ifdef BALD_C2_VALIDATE_INSTALLED
    // The validation script tests this helper in isolation before publishing
    // it. Bind it to the compiler that built it, including the patch level.
    static_assert(_MSC_VER >= 1929 && _MSC_VER < 2000);
    return machine == IMAGE_FILE_MACHINE_AMD64 && minor == _MSC_VER % 100 &&
           HIWORD(v.dwFileVersionLS) == _MSC_FULL_VER % 100000 && LOWORD(v.dwFileVersionLS) == _MSC_BUILD;
#else
    if (machine != IMAGE_FILE_MACHINE_AMD64)
        return minor == 44 && v.dwFileVersionLS == MAKELONG(0, 35230);
    struct Build { WORD minor, build, revision; };
    static constexpr Build x64[] = {
        {29, 30159, 0}, {30, 30715, 0}, {31, 31107, 0}, {32, 31342, 0},
        {33, 31631, 0}, {34, 31948, 0}, {35, 32217, 1}, {36, 32548, 0},
        {37, 32826, 1}, {38, 33145, 0}, {39, 33523, 0}, {40, 33821, 0},
        {41, 34123, 0}, {42, 34444, 0}, {43, 34810, 0}, {44, 35217, 0},
        {44, 35230, 0}, {50, 35741, 0}, {51, 36263, 0}, {52, 37032, 0},
        {53, 37101, 0},
    };
    for (const auto &b : x64)
        if (minor == b.minor && v.dwFileVersionLS == static_cast<DWORD>(MAKELONG(b.revision, b.build)))
            return true;
    return false;
#endif
}

struct Compiler {
    Interface *handler;
    Interface *generator;
    bool legacy_weak;
};

static Compiler load_compiler(WORD machine) {
    const wchar_t *path = _wgetenv(L"BALD_C2_DLL");
    require(path && iswalpha(path[0]) && path[1] == ':' && (path[2] == '\\' || path[2] == '/'),
            "set BALD_C2_DLL to the absolute path of a trusted Hostx64 c2.dll");
    DWORD ignored = 0;
    DWORD size = GetFileVersionInfoSizeW(path, &ignored);
    std::vector<char> info(size);
    VS_FIXEDFILEINFO *version = nullptr;
    UINT length = 0;
    require(size && GetFileVersionInfoW(path, 0, size, info.data()) &&
            VerQueryValueW(info.data(), L"\\", reinterpret_cast<void **>(&version), &length) &&
            length >= sizeof(*version) && version->dwSignature == VS_FFI_SIGNATURE,
            "requires MSVC c2.dll with version information");
    if (!supported(*version, machine)) {
        fprintf(stderr, "bald-c2: unsupported MSVC c2.dll %u.%u.%u.%u for machine 0x%04x\n",
                HIWORD(version->dwFileVersionMS), LOWORD(version->dwFileVersionMS),
                HIWORD(version->dwFileVersionLS), LOWORD(version->dwFileVersionLS), machine);
        exit(1);
    }
    const wchar_t *target = machine == IMAGE_FILE_MACHINE_AMD64 ? L" x64 " :
                            machine == IMAGE_FILE_MACHINE_ARM64 ? L" ARM64 " :
                            machine == IMAGE_FILE_MACHINE_I386 ? L" 386 " : nullptr;
    wchar_t *description = nullptr;
    require(target && VerQueryValueW(info.data(), L"\\StringFileInfo\\040904B0\\FileDescription",
                                    reinterpret_cast<void **>(&description), &length) &&
            length && wcsstr(description, target), "c2.dll does not match the /GL target machine");
    HMODULE dll = LoadLibraryExW(path, nullptr, LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_SYSTEM32);
    require(dll != nullptr, "could not load c2.dll and its dependencies");
    using Open = HRESULT (*)(const GUID *, const GUID *, Interface **);
    auto open = reinterpret_cast<Open>(GetProcAddress(dll, "DllGetObjHandler"));
    Interface *handler = nullptr;
    require(open && SUCCEEDED(open(&gl_class, &handler_id, &handler)) && handler,
            "DllGetObjHandler rejected the /GL class or interface");
    const WORD minor = LOWORD(version->dwFileVersionMS);
    Interface *generator = handler->query(generator_id);
    if (minor >= 50) {
        // VS 2026 requires the host to initialize the type-server reader
        // before processing /Zi inputs. Use the DLL beside the selected C2.
        std::wstring pdb(path);
        pdb.erase(pdb.find_last_of(L"\\/") + 1);
        pdb += L"mspdbcore.dll";
        const wchar_t *error = nullptr;
        generator->call(14, pdb.c_str(), &error);
    }
    return {handler, generator, minor < 36};
}

struct Compilation {
    Host host;
    Handles roots;
    Bytes directives;
    Compiler compiler;
    Interface *object = nullptr;
    Inputs &inputs;
    Selection graph;
    struct Definition {
        void *key;
        bool replaceable;
    };
    std::unordered_map<Bytes, Definition> ir_definitions;

    explicit Compilation(Inputs &in) : compiler(load_compiler(in.machine)), inputs(in), graph(compiler.legacy_weak) {
        // Only Bald's CodeView reader needs the module index in the IPDB.
        // For ordinary links use full LTCG and skip incremental state entirely.
        const wchar_t *options[] = {inputs.gc ? L"-optref" : L"-msilDebug", L"-incremental",
                                    L"-ipdbgenerated.ipdb", L"-iobjgenerated.iobj", L"-tsiobj0"};
        DWORD count = inputs.debug ? static_cast<DWORD>(std::size(options)) : 1u;
        compiler.handler->call(4, &host, 0u, count, options);
    }

    void select(Unit &unit) {
        unit.selected = true;
        // C2 may inline a local function and remove the original import
        // reference. Diagnose an already selected competing thunk first.
        if (unit.code_import) {
            for (const auto &name : unit.defines) {
                if (ir_definitions.count(name)) {
                    fprintf(stderr, "bald-c2: duplicate symbol %s defined by /GL and an import library\n",
                            name.c_str());
                    exit(1);
                }
            }
        }
        graph.defined.insert(unit.defines.begin(), unit.defines.end());
        graph.native(unit);
        if (!unit.ir)
            return;
        const wchar_t *path = unit.path.c_str();
        // C2 keys the current IR unit by an opaque, stable identity.
        const void *token = &unit;
        DWORD flags = 0;
        compiler.handler->call(11, path, inputs.machine, unit.offset, unit.size, token, 0u, &object, &flags);
        require(object != nullptr, "C2 did not return an object");
        Interface *options = nullptr;
        object->call(8, &options, token);
        if (options) {
            Bytes text = options->copy();
            text.resize(strnlen(text.data(), text.size()));
            graph.directives(text);
            directives += " " + text;
            options->release();
        }
        Interface *symbols = nullptr;
        object->call(5, &symbols, token);
        while (Interface *symbol = symbols->next()) {
            DWORD kind = symbol->value(7);
            Bytes name = symbol->buffer(6);
            name.resize(strnlen(name.data(), name.size()));
            if (kind == 1) {
                graph.reference(name, false);
            } else if (kind == 6 || kind == 7) {
                // The extended symbol interface exposes the weak default
                // (e.g. a C++ vector deleting destructor's scalar variant).
                Interface *extended = symbol->query(extended_symbol_id);
                Bytes target = extended->buffer(8);
                extended->release();
                target.resize(strnlen(target.data(), target.size()));
                graph.weak_reference(name, kind == 6 ? IMAGE_WEAK_EXTERN_SEARCH_NOLIBRARY :
                                                       IMAGE_WEAK_EXTERN_SEARCH_LIBRARY, std::move(target));
            } else if (kind == 2 || kind == 4) {
                graph.defined.insert(name);
                void *key = nullptr;
                symbol->call(4, &key);
                BOOL comdat = FALSE;
                BYTE selection = 0;
                symbol->call(3, &comdat, &selection);
                bool replaceable = kind == 4 || (comdat && selection == IMAGE_COMDAT_SELECT_ANY);
                auto [it, unique] = ir_definitions.emplace(name, Definition{key, replaceable});
                if (!unique && !(it->second.replaceable && replaceable)) {
                    fprintf(stderr, "bald-c2: duplicate or unsupported competing /GL definition of %s\n",
                            name.c_str());
                    exit(1);
                }
                if (unit.eager && unit.offset)
                    graph.external.insert(name);
            }
            symbol->release();
        }
        symbols->release();
    }

    void run() {
        graph.native(inputs.command);
        for (auto root : inputs.roots) {
            if (inputs.machine == IMAGE_FILE_MACHINE_I386 && root[0] != '?')
                root.insert(0, "_");
            graph.reference(root, true);
        }
        for (const char *entry : {"main", "wmain", "WinMain", "wWinMain", "DllMain", "_main", "_wmain",
                                  "_WinMain@16", "_wWinMain@16", "_DllMain@12"})
            graph.external.insert(entry);
        for (auto &unit : inputs.units) {
            if (unit.eager)
                select(unit);
            else
                for (const auto &name : unit.defines)
                    graph.index.emplace(name, &unit);
        }
        while (auto *unit = graph.next_member())
            select(*unit);
        graph.write_selection();
        if (!object)
            return;
        // Retaining every public definition defeats dead code elimination.
        // C2 follows IR-to-IR calls itself, preserving native calling
        // conventions for the externally reachable definitions we supply.
        for (const auto &[name, definition] : ir_definitions)
            if (graph.external.count(name))
                roots.values.push_back(definition.key);
        Handles empty;
        Interface *modules = nullptr, *extra = nullptr, *metadata = nullptr;
        DWORD status = 0;
        const wchar_t *args[] = {inputs.dll ? L"-GD" : L"-GA"};
        compiler.generator->call(15, 1u, args, &roots, &empty, &empty, &modules, &extra, &status, &metadata);
        Interface *image = object->query(image_id);
        Bytes result = coff(image, inputs.machine, directives);
        std::ofstream output("generated.iobj", std::ios::binary);
        output.write(result.data(), result.size());
        output.close();
        require(output.good(), "failed to write generated.iobj");
    }
};

int wmain(int argc, wchar_t **argv) {
    require(argc == 2 && !wcscmp(argv[1], L"@inputs.c2"), "expected Bald's staged inputs");
    std::ifstream file("inputs.c2", std::ios::binary);
    Inputs inputs(file);
    Compilation job(inputs);
    job.run();
}
