// Version-matched LLVM shared helper. Symbol selection and final object
// linking belong to bald; this library exposes LLVM's resolution LTO API.
#include "llvm/Config/llvm-config.h"
#include "llvm/CodeGen/CommandFlags.h"
#include "llvm/TargetParser/Triple.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Bitcode/BitcodeReader.h"
#include "llvm/Bitcode/LLVMBitCodes.h"
#include "llvm/Bitstream/BitstreamReader.h"
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/IR/ModuleSummaryIndex.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/PassTimingInfo.h"
#include "llvm/Transforms/ObjCARC.h"
#include <map>
#include "llvm/IR/DiagnosticPrinter.h"
#include "llvm/LTO/LTO.h"
#include "llvm/LTO/legacy/LTOCodeGenerator.h"
#include "llvm/Support/CachePruning.h"
#include "llvm/Support/Caching.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/Endian.h"
#if LLVM_VERSION_MAJOR >= 24
#include "llvm/Support/LibraryOptionsContext.h"
#endif
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/Threading.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Support/xxhash.h"
#include <mutex>
#include <optional>
#include <type_traits>
#include "abi.h"
using namespace llvm;

#if LLVM_VERSION_MAJOR >= 24
// LLVM 24 keeps command-line options in contexts instead of global variables.
// These are the ones libLTO parsed.
static cl::LibraryOptionsContext libraryOptions;
BALD_EXPORT void bald_lto_adopt_options(void *generator) {
  libraryOptions.assign(static_cast<LTOCodeGenerator *>(generator)->getContext().getLibraryOptions());
}
#else
static codegen::RegisterCodeGenFlags codeGenFlags;
#endif

static Error fail(const Twine &message) {
  return createStringError(inconvertibleErrorCode(), message);
}
#include "request.h"
// The libLTO entry point returns this exact LLVM-owned static string.
BALD_EXPORT const char *bald_lto_runtime_identity() {
  return LTOCodeGenerator::getVersionString();
}

// Newer LLVM releases return Expected<bool>; older supported SDKs return bool.
template <class T> static Error pruningError(T result) {
  if constexpr (std::is_same_v<T, bool>) return Error::success();
  else return result.takeError();
}

static bool cacheNamespace(StringRef name, StringRef prefix) {
  return name.consume_front(prefix) && name.size() == 64 &&
         name.find_first_not_of("0123456789abcdef") == StringRef::npos;
}

static Error pruneCacheNamespaces(StringRef root, CachePruningPolicy policy,
                                  bool includeProfiles) {
  std::error_code ec;
  for (sys::fs::directory_iterator it(root, ec, false), end; !ec && it != end;
       it.increment(ec)) {
    if (it->type() != sys::fs::file_type::directory_file) continue;
    StringRef name = sys::path::filename(it->path());
    if (cacheNamespace(name, "bald-")) {
      if (auto e = pruningError(pruneCache(it->path(), policy))) return e;
    } else if (includeProfiles && cacheNamespace(name, "bald-profile-")) {
      if (auto e = pruneCacheNamespaces(it->path(), policy, false)) return e;
    }
  }
  return Error::success();
}

static Error pruneBaldCache(StringRef active, CachePruningPolicy policy,
                            bool profileNamespace) {
  StringRef root = sys::path::parent_path(active);
  if (profileNamespace) root = sys::path::parent_path(root);
  if (root.empty()) root = ".";
  // LLVM's timestamp in the root gates the entire sweep. A warm link inside
  // the interval does not enumerate any of the codegen/profile directories.
  Expected<bool> started = pruneCache(root, policy);
  if (!started) return started.takeError();
  if (!*started) return Error::success();
  policy.Interval = std::chrono::seconds(0);
  return pruneCacheNamespaces(root, policy, true);
}

// The cache Bald chose is optional: what is wrong with it may cost a
// recompile, and no more. LLVM's own ends the process when an entry cannot be
// written, and takes an entry as it finds it. Each of these entries ends with
// a mark and the hash of the object before it.
static constexpr size_t checkedTail = 16;
static void checkedEnd(StringRef object, char (&tail)[checkedTail]) {
  memcpy(tail, "BLDTHIN1", 8);
  support::endian::write64le(tail + 8, xxh3_64bits(object));
}
static std::unique_ptr<MemoryBuffer> readChecked(StringRef path) {
  auto file = sys::fs::openNativeFileForRead(path, sys::fs::OF_UpdateAtime);
  if (!file) {
    consumeError(file.takeError());
    return nullptr;
  }
  auto buffer = MemoryBuffer::getOpenFile(*file, path, -1, false);
  (void)sys::fs::closeFile(*file);
  if (!buffer) return nullptr;
  StringRef entry = (*buffer)->getBuffer();
  if (entry.size() <= checkedTail) return nullptr;
  char tail[checkedTail];
  checkedEnd(entry.drop_back(checkedTail), tail);
  if (entry.take_back(checkedTail) != StringRef(tail, checkedTail)) return nullptr;
  return std::move(*buffer);
}
static void writeChecked(StringRef directory, StringRef path, StringRef object) {
  SmallString<256> model(directory);
  sys::path::append(model, "Thin-%%%%%%.tmp.o");
  auto file = sys::fs::TempFile::create(model, sys::fs::owner_read | sys::fs::owner_write);
  if (!file) return consumeError(file.takeError());
  char tail[checkedTail];
  checkedEnd(object, tail);
  bool written;
  {
    raw_fd_ostream out(file->FD, false);
    out << object << StringRef(tail, checkedTail);
    out.flush();
    written = !out.has_error();
    out.clear_error(); // Destroying a stream with an error ends the process.
  }
  consumeError(written ? file->keep(path) : file->discard());
}

#include "coff_prefix.h"
#include "targets.h"
#include "native.h"
#include "selection.h"
// LLVM requires a raw_pwrite_stream. Retain only the current task's bytes;
// Rust owns the completed object collection and deterministic task ordering.
class ObjectStream : public CachedFileStream {
  SmallVector<char, 0> bytes;
  std::function<void(SmallVector<char, 0> &&)> complete;
public:
  ObjectStream(std::function<void(SmallVector<char, 0> &&)> complete)
      : CachedFileStream(nullptr), complete(std::move(complete)) {
    OS = std::make_unique<raw_svector_ostream>(bytes);
  }
  ~ObjectStream() override {
    OS.reset();
    complete(std::move(bytes));
  }
};
// LLVM uses CachedFileStream::ObjectPathName for CodeView S_OBJNAME as well
// as for its cache commit. Keep the physical cache owner intact, but expose
// the same empty logical object name as ObjectStream to COFF code generation.
class CoffCacheStream : public CachedFileStream {
  std::unique_ptr<CachedFileStream> cached;
public:
  CoffCacheStream(std::unique_ptr<CachedFileStream> stream)
      : CachedFileStream(std::move(stream->OS)), cached(std::move(stream)) {}
#if LLVM_VERSION_MAJOR >= 21
  Error commit() override {
    if (Error error = CachedFileStream::commit()) return error;
    OS.reset();
    return cached->commit();
  }
#endif
  ~CoffCacheStream() override {
    // Close the generated stream before its original owner commits the file
    // and calls AddBuffer. That owner retains the real ObjectPathName.
    OS.reset();
    cached.reset();
  }
};
// Forward LLVM's sequential linked-object list writes to the Rust-owned file.
// LLVM requires this concrete stream type but only uses sequential writes.
// A negative descriptor disables native file ownership; Rust owns all I/O.
class LinkedStream : public raw_fd_ostream {
  std::function<void(StringRef)> write;
  uint64_t position = 0;
  void write_impl(const char *data, size_t size) override {
    write(StringRef(data, size)); position += size;
  }
  uint64_t current_pos() const override { return position; }
public:
  LinkedStream(std::function<void(StringRef)> write)
      : raw_fd_ostream(-1, false, true), write(std::move(write)) {}
};
#if LLVM_VERSION_MAJOR < 24
// Turns on WebAssembly exceptions for one run (Rust admits one at a time) unless
// the user's `-wasm-enable-eh` decides it. LLVM wants both that option, which only
// its option parser can set, and the matching exception model.
class WasmExceptions {
  cl::Option *option = nullptr;
public:
  WasmExceptions(lto::Config &config, bool wanted) {
    if (!wanted) return;
    auto &options = cl::getRegisteredOptions();
    auto found = options.find("wasm-enable-eh");
    if (found == options.end() || found->second->getNumOccurrences()) return;
    option = found->second;
    option->addOccurrence(0, "wasm-enable-eh", "true");
    if (config.Options.ExceptionModel == ExceptionHandling::None) config.Options.ExceptionModel = ExceptionHandling::Wasm;
  }
  ~WasmExceptions() { if (option) option->reset(); }
};
#endif
static Error run(const wire::Request &request, Inputs &inputs, void *context, Emit emit, EmitObject emitObject) {
  const bool coff = !inputs.files.empty()
      && Triple(inputs.files.front()->getTargetTriple()).isOSBinFormatCOFF();
  lto::Config config;
#if LLVM_VERSION_MAJOR >= 24
  config.LibraryOptions = &libraryOptions;
  config.Options = codegen::getTargetOptions(libraryOptions, Triple());
  config.CPU = codegen::getCPUStr(libraryOptions);
  config.MAttrs = codegen::getMAttrs(libraryOptions);
  const auto explicitRelocModel = codegen::getExplicitRelocModel(libraryOptions);
#else
  config.Options = codegen::InitTargetOptionsFromCodeGenFlags(Triple());
  config.CPU = codegen::getCPUStr();
  config.MAttrs = codegen::getMAttrs();
  const auto explicitRelocModel = codegen::getExplicitRelocModel();
#endif
  if (request.has(wire::WasmThreads)) config.MAttrs.insert(config.MAttrs.end(), {"+atomics", "+bulk-memory"});
#if LLVM_VERSION_MAJOR < 24 // Later modules carry their exception model.
  WasmExceptions exceptions(config, request.has(wire::WasmExceptions));
#endif
  config.OptLevel = request.opt;
  config.CGOptLevel = static_cast<CodeGenOptLevel>(request.cgo);
  config.PTO.LoopVectorization = config.OptLevel > 1;
  config.PTO.SLPVectorization = config.OptLevel > 1;
  const bool macho = !inputs.files.empty()
      && Triple(inputs.files.front()->getTargetTriple()).isOSBinFormatMachO();
  // As in wasm-ld and ld.lld, an explicit -mllvm -relocation-model wins.
  if (explicitRelocModel && !coff && !macho) config.RelocModel = *explicitRelocModel;
  else if (request.has(wire::PreserveRelocationModel)) config.RelocModel = std::nullopt;
  else if (request.has(wire::Pic)) config.RelocModel = Reloc::PIC_;
  // Native targets need their default model (notably x64 COFF's image base).
  else if (!request.has(wire::Native) && !request.has(wire::PreserveRelocationModel)) config.RelocModel = Reloc::Static;
  config.DisableVerify = request.has(wire::DisableVerify);
  config.DebugPassManager = request.has(wire::DebugPassManager);
  config.DwoDir = request.dwo_dir.str();
  config.SampleProfile = request.sample_profile.str();
  config.CSIRProfile = request.cs_profile.str();
  config.RunCSIRInstr = request.has(wire::CSProfileGenerate);
  config.PGOWarnMismatch = !request.has(wire::NoPGOWarnMismatch);
  config.AlwaysEmitRegularLTOObj = !request.native_object.empty() || request.has(wire::RegularObject);
  if (request.has(wire::RegularObject) && !inputs.files.empty()
      && Triple(inputs.files.front()->getTargetTriple()).getArch() == Triple::wasm32)
    config.PreOptModuleHook = [](unsigned task, const Module &module) {
      // LLVM 18 gives the empty regular module a triple but no layout in a
      // pure ThinLTO job. Before optimization infers memory64 from the default
      // pointer size, initialize this exclusively owned, mutable LTO module.
      if (task == 0 && module.getDataLayoutStr().empty())
        const_cast<Module &>(module).setDataLayout("e-p:32:32");
      return true;
    };
  config.Options.FunctionSections = true;
  config.Options.DataSections = true;
#if LLVM_VERSION_MAJOR < 24 // Later code generation does this itself.
  // ld64's final ARC contraction is required even when optimization leaves
  // clang.arc.noop.use markers behind. Instruction selection cannot lower them.
  if (!inputs.files.empty() && Triple(inputs.files.front()->getTargetTriple()).isOSBinFormatMachO())
    config.PreCodeGenPassesHook = [](legacy::PassManager &passes) {
      passes.add(createObjCARCContractPass());
    };
#endif
  std::mutex diagnostics;
  // A cached module is not compiled and so does not warn again: a link with
  // --fatal-warnings would fail once and then pass. A backend thread asks the
  // cache for a module before it compiles it, so its warnings are that
  // module's, whose entry is removed.
  static thread_local std::string compiling;
  compiling.clear();
  std::vector<std::string> warned;
  config.DiagHandler = [&](const DiagnosticInfo &d) {
    std::lock_guard<std::mutex> lock(diagnostics);
    if (d.getSeverity() == DS_Warning && !compiling.empty()) warned.push_back(compiling);
    std::string text;
    raw_string_ostream stream(text);
    DiagnosticPrinterRawOStream printer(stream);
    d.print(printer);
    emit(context, 3 + uint32_t(d.getSeverity()), text.data(), text.size());
  };
  struct Completed {
    SmallVector<char, 0> bytes;
    std::unique_ptr<MemoryBuffer> cached;
    bool emitted = false;
  };
  std::vector<Completed> completed;
  bool deferObjects = false;
  auto object = [&](unsigned task, SmallVector<char, 0> &&bytes) {
    std::lock_guard<std::mutex> lock(diagnostics);
    if (deferObjects) {
      completed[task].bytes = std::move(bytes);
      completed[task].emitted = true;
    } else {
      emitObject(context, task, bytes.data(), bytes.size());
    }
  };
  // As lld's --lto-emit-llvm: each task's optimized module, not its code.
  if (request.has(wire::EmitLlvm))
    config.PreCodeGenModuleHook = [&](unsigned task, const Module &module) {
      SmallVector<char, 0> bytes;
      raw_svector_ostream stream(bytes);
      WriteBitcodeToFile(module, stream);
      object(task, std::move(bytes));
      return false;
    };
  // As lld's --lto-emit-asm: each task's assembly.
  if (request.has(wire::EmitAsm)) {
#if LLVM_VERSION_MAJOR >= 18
    config.CGFileType = CodeGenFileType::AssemblyFile;
#else
    config.CGFileType = CGFT_AssemblyFile;
#endif
    config.Options.MCOptions.AsmVerbose = true;
  }
  // LLVM's wasm object writer cannot encode the indirect function table
  // indices that -fsanitize=cfi's type-test lowering assigns (`wasm.index`):
  // its code generator crashes on them instead (LLD #53544). Report that.
  if (!request.has(wire::EmitAsm) && !inputs.files.empty()
      && Triple(inputs.files.front()->getTargetTriple()).isWasm()) {
    config.PreCodeGenModuleHook = [&, next = std::move(config.PreCodeGenModuleHook)](
        unsigned task, const Module &module) {
      for (const Function &function : module) {
        if (!function.hasMetadata("wasm.index")) continue;
        std::string text = "control-flow integrity (-fsanitize=cfi) is not supported for WebAssembly: "
            "LLVM cannot emit the table index it assigns to " + function.getName().str();
        std::lock_guard<std::mutex> lock(diagnostics);
        emit(context, 1, text.data(), text.size());
        return false;
      }
      return next ? next(task, module) : true;
    };
  }
  std::string temps = request.temps.str();
  SmallVector<StringRef, 0> selectedTemps;
  request.save_temps_stages.split(selectedTemps, ',', -1, false);
  DenseSet<StringRef> saveTempsArgs(selectedTemps.begin(), selectedTemps.end());
  if (!temps.empty())
    if (auto e = config.addSaveTemps(temps + ".", true, saveTempsArgs)) return e;
  if (!temps.empty() && request.has(wire::StageWasmTemps)) {
    // Keep actual module identities in resolutions, indexes and the optimizer.
    // Only the save-temp filename lookup sees these link-owned private paths.
    std::map<std::string, std::string> paths;
    for (size_t i = 0; i < inputs.files.size(); ++i) {
      StringRef name = inputs.files[i]->getName();
      SmallString<256> path(sys::path::parent_path(temps));
      sys::path::append(path, "modules", std::to_string(i), sys::path::filename(name));
      paths.emplace(name.str(), path.str().str());
    }
    auto stage = [&](lto::Config::ModuleHookFn &hook) {
      if (!hook) return;
      hook = [saved = std::move(hook), paths](unsigned task, const Module &module) {
        auto path = paths.find(module.getModuleIdentifier());
        if (path == paths.end()) return saved(task, module);
        Module &mutableModule = const_cast<Module &>(module);
        std::string original = module.getModuleIdentifier();
        mutableModule.setModuleIdentifier(path->second);
        bool result = saved(task, module);
        mutableModule.setModuleIdentifier(original);
        return result;
      };
    };
    stage(config.PreOptModuleHook);
    stage(config.PostPromoteModuleHook);
    stage(config.PostInternalizeModuleHook);
    stage(config.PostImportModuleHook);
    stage(config.PostOptModuleHook);
    stage(config.PreCodeGenModuleHook);
  }
  bool indexOnly = request.has(wire::IndexOnly);
  bool imports = request.has(wire::EmitImports);
  std::unique_ptr<LinkedStream> linked;
  if (!request.linked_objects.empty())
    linked = std::make_unique<LinkedStream>([&](StringRef bytes) {
      std::lock_guard<std::mutex> lock(diagnostics);
      emit(context, 7, bytes.data(), bytes.size());
    });
  unsigned threads = request.threads;
  auto onIndex = [&](const std::string &name) {
    // LLVM may call from worker threads. Serialize callbacks into Rust; all
    // index notifications finish before generator.run returns.
    std::lock_guard<std::mutex> lock(diagnostics);
    if (request.has(wire::EmitIndexes)) emit(context, 2, name.data(), name.size());
  };
  // wasm-ld uses physical cores for the in-process backend's default.
  // An explicit count (and index-only mode) uses hardware_concurrency.
  auto strategy = hardware_concurrency(threads);
  if (request.has(wire::BackendDefaultThreads)) {
    if (!indexOnly && !inputs.files.empty() && Triple(inputs.files.front()->getTargetTriple()).isWasm())
      strategy = heavyweight_hardware_concurrency(threads);
    strategy.Limit = true; // An embedding host's ceiling may narrow the default.
  }
  auto backend = indexOnly
      ? lto::createWriteIndexesThinBackend(
#if LLVM_VERSION_MAJOR >= 20
          strategy,
#endif
          request.old_prefix.str(), request.new_prefix.str(),
          request.native_prefix.str(), imports, linked.get(), onIndex)
      : lto::createInProcessThinBackend(strategy, onIndex,
          request.has(wire::EmitIndexes), imports);
  unsigned partitions = request.partitions;
  auto &files = inputs.files;
  auto ownedGenerator = std::make_unique<lto::LTO>(std::move(config), backend, partitions);
  auto &generator = *ownedGenerator;
  // Rust has matched and validated resolutions against this exact input set.
  for (size_t i=0; i<files.size(); ++i) {
    std::vector<lto::SymbolResolution> resolutions;
    for (uint8_t bits : request.resolutions[i]) resolutions.push_back(resolution(bits));
    if (auto e = generator.add(std::move(files[i]), resolutions)) return e;
  }

  deferObjects = request.has(wire::ProcessLifetime) && !request.has(wire::Native)
      && threads != 1 && generator.getMaxTasks() > 1;
  if (deferObjects) completed.resize(generator.getMaxTasks());
  auto taskName = [&](unsigned task, const Twine &name) {
    if (request.has(wire::EmitAsm) || !temps.empty()) {
      std::string record = std::to_string(task) + '\0' + name.str();
      std::lock_guard<std::mutex> lock(diagnostics);
      emit(context, 8, record.data(), record.size());
    }
  };
  auto add = [&](unsigned task, const Twine &name) -> Expected<std::unique_ptr<CachedFileStream>> {
    taskName(task, name);
    return std::make_unique<ObjectStream>([&, task](SmallVector<char, 0> &&bytes) { object(task, std::move(bytes)); });
  };
  auto cachePath = request.cache.str();
  auto policy = parseCachePruningPolicy(request.cache_policy.str());
  if (!policy) return policy.takeError();
  bool ownCache = request.has(wire::OwnCache);
  auto entryPath = [&](StringRef key) {
    SmallString<256> path(cachePath);
    sys::path::append(path, "llvmcache-" + key + (ownCache ? ".checked" : ""));
    return path;
  };
  auto contents = [&](const MemoryBuffer &entry) {
    return entry.getBuffer().drop_back(ownCache ? checkedTail : 0);
  };
  auto cachedObject = [&](unsigned task, const Twine &name, std::unique_ptr<MemoryBuffer> buffer) {
    taskName(task, name);
    std::lock_guard<std::mutex> lock(diagnostics);
    if (deferObjects) {
      completed[task].cached = std::move(buffer);
      completed[task].emitted = true;
    } else {
      auto bytes = contents(*buffer);
      emitObject(context, task, bytes.data(), bytes.size());
    }
  };
  FileCache cache;
  if (!cachePath.empty() && ownCache) {
    auto checked = [&](unsigned task, StringRef key, const Twine &name) -> Expected<AddStreamFn> {
      compiling = key.str();
      auto path = entryPath(key);
      if (auto buffer = readChecked(path)) {
        cachedObject(task, name, std::move(buffer));
        return AddStreamFn();
      }
      return [&, path](unsigned task, const Twine &name) -> Expected<std::unique_ptr<CachedFileStream>> {
        taskName(task, name);
        return std::make_unique<ObjectStream>([&, path, task](SmallVector<char, 0> &&bytes) {
          writeChecked(cachePath, path, StringRef(bytes.data(), bytes.size()));
          object(task, std::move(bytes));
        });
      };
    };
#if LLVM_VERSION_MAJOR >= 20
    cache = FileCache(std::move(checked), cachePath);
#else
    cache = std::move(checked);
#endif
  } else if (!cachePath.empty()) {
    auto c = localCache("bald ThinLTO", "bald-cache", cachePath, cachedObject);
    if (!c) return c.takeError();
    auto wrapped = [&, original = std::move(*c)](unsigned task, StringRef key, const Twine &name)
        mutable -> Expected<AddStreamFn> {
      compiling = key.str();
      auto stream = original(task, key, name);
      if (!stream) return stream.takeError();
      if (!*stream) return AddStreamFn(); // A hit keeps LLVM's buffer path.
      if (!coff) return std::move(*stream);
      return [create = std::move(*stream)](unsigned task, const Twine &name)
          -> Expected<std::unique_ptr<CachedFileStream>> {
        auto result = create(task, name);
        if (!result) return result.takeError();
        return std::make_unique<CoffCacheStream>(std::move(*result));
      };
    };
#if LLVM_VERSION_MAJOR >= 20
    cache = FileCache(std::move(wrapped), cachePath);
#else
    cache = std::move(wrapped);
#endif
  }
  auto failed = generator.run(add, cache);
  for (auto &key : warned) (void)sys::fs::remove(entryPath(key));
  if (failed) return failed;
  // LLVM prints what `-time-passes` measured as its process shuts it down, as
  // LLD does, and Bald's never does. Before LLVM 22 that is only the code
  // generator's report, and from then on the whole of it.
  if (TimePassesIsEnabled) reportAndResetTimings();
  // All LLVM workers have joined. Keep Rust object copies on the caller's
  // allocator magazine, rather than first-touching one per backend worker.
  for (unsigned task = 0; task < completed.size(); ++task) {
    auto &result = completed[task];
    if (!result.emitted) continue;
    auto bytes = result.cached ? contents(*result.cached)
        : StringRef(result.bytes.data(), result.bytes.size());
    std::lock_guard<std::mutex> lock(diagnostics);
    emitObject(context, task, bytes.data(), bytes.size());
    result = Completed{};
  }
  // Release cache mappings before pruning, including on Windows.
  completed.clear();
  if (!cachePath.empty())
    if (auto e = pruneBaldCache(cachePath, *policy, request.has(wire::CacheProfileNamespace))) {
      if (!ownCache) return e;
      consumeError(std::move(e));
    }
  // As with Bald's ProcessLifetime owners, a one-shot CLI can let exit reclaim
  // the completed graph. It is unreachable afterward: all streams, callbacks,
  // cache writes and diagnostics have finished. Reusable embedded callers keep
  // normal destruction, including the repeated-call library tests.
  if (request.has(wire::ProcessLifetime)) (void)ownedGenerator.release();
  return Error::success();
}
BALD_EXPORT const char *bald_lto_version() { return LLVM_VERSION_STRING; }
BALD_EXPORT uint32_t bald_lto_abi_version() { return BALD_LTO_ABI_VERSION; }
// Consumes the InputFiles; Rust destroys the handle afterward, even on failure.
BALD_EXPORT uint32_t bald_lto_run_configured(
    const RunRequest *request, Inputs *inputs, void *context, Emit emit, EmitObject emitObject) {
  return report(run(wire::adapt(*request), *inputs, context, emit, emitObject), context, emit);
}

// Rust owns paths and files; LLVM only serializes the distributed skip marker.
BALD_EXPORT void bald_lto_skip_index(void *context, Emit emit) {
  SmallVector<char, 0> bytes;
  raw_svector_ostream stream(bytes);
  ModuleSummaryIndex index(false);
  index.setSkipModuleByDistributedBackend();
  writeIndexToFile(index, stream);
  emit(context, 0, bytes.data(), bytes.size());
}
