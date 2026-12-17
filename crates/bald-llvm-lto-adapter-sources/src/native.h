// Opaque LLVM inputs. Rust owns their lifetime and orchestrates compilation;
// LLVM objects and rewritten bitcode buffers never cross the C boundary.
struct Inputs {
  std::vector<std::unique_ptr<MemoryBuffer>> buffers;
  std::vector<std::unique_ptr<lto::InputFile>> files;
  // Each file's current bitcode: a file can hold several modules (split LTO
  // units), which only the whole buffer lists.
  std::vector<MemoryBufferRef> sources;
  mutable DenseMap<size_t, StringSet<>> prefixed;
  mutable bool inspectedPrefixes = false;
};
static void inspectCoffPrefixes(const Inputs &inputs) {
  if (inputs.inspectedPrefixes || inputs.files.size() < 2 || !x64Coff(*inputs.files.front()))
    return;
  inputs.inspectedPrefixes = true;
  StringMap<bool> duplicates;
  for (const auto &file : inputs.files)
    if (x64Coff(*file))
      for (auto [name, kind] : file->getComdatTable())
        if (kind == Comdat::Any) {
          auto [entry, inserted] = duplicates.try_emplace(name, false);
          if (!inserted) entry->second = true;
        }
  for (size_t i = 0; i < inputs.files.size(); ++i) {
    const auto &file = *inputs.files[i];
    if (!x64Coff(file) ||
        !any_of(file.getComdatTable(), [&](const auto &group) {
          return group.second == Comdat::Any && duplicates.lookup(group.first);
        }))
      continue;
    auto modules = getBitcodeModuleList(inputs.sources[i]);
    if (!modules) {
      consumeError(modules.takeError());
      continue;
    }
    StringSet<> prefixed;
    for (const auto &module : *modules)
      if (auto error = prefixedComdats(module, duplicates, prefixed))
        consumeError(std::move(error));
    if (!prefixed.empty()) inputs.prefixed.try_emplace(i, std::move(prefixed));
  }
}
static lto::SymbolResolution resolution(uint8_t value) {
  lto::SymbolResolution r;
  r.Prevailing = value & 1;
  r.VisibleToRegularObj = (value >> 1) & 1;
  r.FinalDefinitionInLinkageUnit = (value >> 2) & 1;
  r.LinkerRedefined = (value >> 3) & 1;
  r.ExportDynamic = (value >> 4) & 1;
  return r;
}
static uint32_t report(Error error, void *context, Emit emit) {
  if (!error) return 0;
  auto message = toString(std::move(error));
  emit(context, 1, message.data(), message.size());
  return 1;
}
// The caller keeps the original bitcode alive until inputs_destroy, including
// failures. Declaration order ensures files die before their backing buffers.
BALD_EXPORT Inputs *bald_lto_inputs_create(const ModuleInput *modules, size_t count,
                                          void *context, Emit emit) {
  InitializeAllTargetInfos(); InitializeAllTargets(); InitializeAllTargetMCs();
  InitializeAllAsmPrinters(); InitializeAllAsmParsers();
  auto inputs = std::make_unique<Inputs>();
  for (size_t i=0; i<count; ++i) {
    auto buffer = MemoryBuffer::getMemBuffer(wire::view(modules[i].bytes),
                                            wire::view(modules[i].identifier), false);
    auto file = lto::InputFile::create(buffer->getMemBufferRef());
    if (!file) { report(file.takeError(), context, emit); return nullptr; }
    inputs->sources.push_back(buffer->getMemBufferRef());
    inputs->buffers.push_back(std::move(buffer));
    inputs->files.push_back(std::move(*file));
  }
  return inputs.release();
}
BALD_EXPORT void bald_lto_inputs_destroy(Inputs *inputs) { delete inputs; }
BALD_EXPORT uint32_t bald_lto_inputs_inspect(const Inputs *inputs, void *context, Inspect inspect) {
  inspectCoffPrefixes(*inputs);
  const auto &files = inputs->files;
  std::vector<std::vector<NativeGroup>> groups(files.size());
  std::vector<std::vector<NativeSymbol>> symbols(files.size());
  std::vector<NativeFile> descriptors;
  auto bytes = [](StringRef s) -> RunInputBytes { return {s.data(), s.size()}; };
  for (size_t i=0; i<files.size(); ++i) {
    const auto prefixed = inputs->prefixed.find(i);
    for (auto [name, kind] : files[i]->getComdatTable())
      groups[i].push_back({bytes(name), uint32_t(kind != Comdat::Any ||
          (prefixed != inputs->prefixed.end() && prefixed->second.contains(name)))});
    for (const auto &s : files[i]->symbols())
      symbols[i].push_back({bytes(s.getName()), s.isCommon() ? s.getCommonSize() : 0,
          s.getComdatIndex(), uint32_t(s.isUndefined()) | (uint32_t(s.isWeak()) << 1) |
          (uint32_t(s.isCommon()) << 2) | (uint32_t(s.isUsed()) << 3) |
          (uint32_t(Triple(files[i]->getTargetTriple()).isOSBinFormatCOFF()) << 4) |
          (uint32_t(!s.isUndefined() && !s.isExecutable()) << 5)});
    descriptors.push_back({{groups[i].data(), groups[i].size()}, {symbols[i].data(), symbols[i].size()}});
  }
  return inspect(context, descriptors.data(), descriptors.size());
}
