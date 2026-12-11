// A prefixed IR function needs a COFF probe before selecting duplicate ANYs.
// Read module records only. The native linker validates the actual tag and
// relocation in the probe's output.
static Error prefixedComdats(const BitcodeModule &module,
                             const StringMap<bool> &duplicates,
                             StringSet<> &prefixed) {
  BitstreamCursor stream(module.getBuffer());
  std::optional<BitstreamBlockInfo> info;
  SmallVector<StringRef, 16> groups;
  SmallVector<uint64_t, 32> record;
  uint64_t version = 0;
  for (;;) {
    auto entry = stream.advance();
    if (!entry) return entry.takeError();
    if (entry->Kind == BitstreamEntry::Error || entry->Kind == BitstreamEntry::EndBlock)
      return Error::success();
    if (entry->Kind == BitstreamEntry::SubBlock) {
      if (entry->ID == bitc::MODULE_BLOCK_ID) {
        if (auto error = stream.EnterSubBlock(entry->ID)) return error;
      } else if (entry->ID == bitc::BLOCKINFO_BLOCK_ID) {
        auto read = stream.ReadBlockInfoBlock();
        if (!read) return read.takeError();
        info = std::move(*read);
        if (info) stream.setBlockInfo(&*info);
      } else if (auto error = stream.SkipBlock()) {
        return error;
      }
      continue;
    }
    record.clear();
    auto code = stream.readRecord(entry->ID, record);
    if (!code) return code.takeError();
    if (*code == bitc::MODULE_CODE_VERSION && !record.empty()) {
      version = record[0];
    } else if (version == 2 && *code == bitc::MODULE_CODE_COMDAT) {
      // Version 2 uses string table offsets for these one-based group IDs.
      auto strings = module.getStrtab();
      const auto name = record.size() >= 2 && record[0] <= strings.size() &&
                                record[1] <= strings.size() - record[0]
                            ? strings.substr(record[0], record[1])
                            : StringRef();
      groups.push_back(name);
    } else if (version == 2 && *code == bitc::MODULE_CODE_FUNCTION &&
               record.size() >= 16 && record[4] == 0 && record[15] != 0) {
      const auto id = record[14];
      if (id == 0 || id > groups.size()) continue;
      auto name = groups[id - 1];
      name.consume_front("\1");
      if (duplicates.lookup(name)) prefixed.insert(name);
    }
  }
}

static bool x64Coff(const lto::InputFile &file) {
  const Triple triple(file.getTargetTriple());
  return triple.isOSBinFormatCOFF() && triple.getArch() == Triple::x86_64;
}
