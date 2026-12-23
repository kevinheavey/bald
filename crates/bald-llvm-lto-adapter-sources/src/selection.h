// Remove rejected bodies before either full-LTO merging or ThinLTO importing.
// Non-prevailing alone can leave a body available for optimization, which is
// incorrect for non-ODR COMDATs selected by native section size/content.
#include "llvm/Analysis/ModuleSummaryAnalysis.h"
#include "llvm/Analysis/ProfileSummaryInfo.h"
#include "llvm/Transforms/IPO/FunctionImport.h"
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Mangler.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"
#if LLVM_VERSION_MAJOR >= 23
#include "llvm/Transforms/Utils/AssignGUID.h"
#endif
struct DiscardedValue {
  GlobalValue *value;
  std::string group, name, replacement;
  bool local, discard = false;
};
static void discardValue(void *opaque, RunInputBytes name) {
  auto &value = *static_cast<DiscardedValue *>(opaque);
  value.discard = true;
  value.replacement = wire::view(name).str();
}
// Rewrite one module of a file in place.
static Error discardModule(size_t input, Module &module, void *policy, Rewrite rewrite) {
  std::map<const Comdat *, std::string> names;
  Mangler mangler;
  for (auto &entry : module.getComdatSymbolTable()) {
    auto *leader = module.getNamedValue(entry.getKey());
    if (!leader || leader->hasLocalLinkage()) continue;
    SmallString<128> name;
    mangler.getNameWithPrefix(name, leader, false);
    names.emplace(&entry.getValue(), name.str().str());
  }
  // Alias membership can change when its aliasee is rewritten. Snapshot all
  // descriptors before invoking any mutations, including names and linkage.
  std::vector<DiscardedValue> values;
  for (auto &value : module.global_values()) {
    auto *object = dyn_cast<GlobalObject>(&value);
    if (auto *alias = dyn_cast<GlobalAlias>(&value)) object = alias->getAliaseeObject();
    auto group = names.find(object ? object->getComdat() : nullptr);
    if (group != names.end())
      values.push_back({&value, group->second, value.getName().str(), {}, value.hasLocalLinkage()});
    else if (!value.hasLocalLinkage() && !value.isDeclaration()) {
      SmallString<128> name;
      mangler.getNameWithPrefix(name, &value, false);
      values.push_back({&value, std::string("\0", 1) + name.str().str(), value.getName().str(), {}, false});
    }
  }
  for (auto &value : values)
    if (rewrite(policy, input, {value.group.data(), value.group.size()},
                {value.name.data(), value.name.size()}, value.local, &value, discardValue))
      return fail("Rust COMDAT rewrite callback failed");
  // Drop retention entries with their non-prevailing bodies. Filter once for
  // the whole module, before erasing values or replacing aliases.
  SmallPtrSet<GlobalValue *, 16> discarded;
  for (auto &value : values)
    if (value.discard && value.group[0] != '\0') discarded.insert(value.value);
  if (!discarded.empty())
    removeFromUsedLists(module, [&](Constant *value) {
      return discarded.contains(dyn_cast<GlobalValue>(value->stripPointerCasts()));
    });
  for (auto &entry : values) {
    if (!entry.discard) continue;
    auto *value = entry.value;
    if (!entry.replacement.empty()) value->setName(entry.replacement);
    if (!convertToDeclaration(*value)) value->eraseFromParent();
  }
  return Error::success();
}
static Error discardComdats(size_t input, Inputs &inputs, void *policy, Rewrite rewrite) {
  // A split LTO unit (-fsplit-lto-unit, whole-program devirtualization, CFI)
  // holds a ThinLTO and a regular LTO module in one file: rewrite and keep
  // every module, or the other's definitions (vtables) are lost.
  auto list = getBitcodeModuleList(inputs.sources[input]);
  if (!list) return list.takeError();
  LLVMContext context;
  SmallVector<char, 0> bytes;
  BitcodeWriter writer(bytes);
  std::vector<std::unique_ptr<Module>> modules;
  for (auto &bitcode : *list) {
    auto info = bitcode.getLTOInfo();
    if (!info) return info.takeError();
    auto parsed = bitcode.parseModule(context);
    if (!parsed) return parsed.takeError();
    auto &module = **parsed;
    if (auto error = discardModule(input, module, policy, rewrite)) return error;
    std::optional<ModuleSummaryIndex> summary;
    ProfileSummaryInfo profile(module);
#if LLVM_VERSION_MAJOR >= 23
    // The summary is built from the GUIDs that LLVM 23 stores with values;
    // bitcode of an older release has none.
    if (info->HasSummary) AssignGUIDPass::runOnModule(module);
#endif
    if (info->HasSummary) summary.emplace(buildModuleSummaryIndex(module, nullptr, &profile));
    writer.writeModule(module, false, summary ? &*summary : nullptr, true);
    modules.push_back(std::move(*parsed));
  }
  writer.writeSymtab();
  writer.writeStrtab();
  auto buffer = MemoryBuffer::getMemBufferCopy(StringRef(bytes.data(), bytes.size()),
                                             inputs.sources[input].getBufferIdentifier());
  auto replacement = lto::InputFile::create(buffer->getMemBufferRef());
  if (!replacement) return replacement.takeError();
  inputs.sources[input] = buffer->getMemBufferRef();
  inputs.buffers.push_back(std::move(buffer));
  inputs.files[input] = std::move(*replacement);
  return Error::success();
}

BALD_EXPORT uint32_t bald_lto_inputs_discard(Inputs *inputs, size_t module,
    void *context, Emit emit, void *policy, Rewrite rewrite) {
  return report(discardComdats(module, *inputs, policy, rewrite), context, emit);
}
