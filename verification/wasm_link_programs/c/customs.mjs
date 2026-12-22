export default async function main([module], print) {
  for (const s of WebAssembly.Module.customSections(module, 'notes')) print(Buffer.from(s).toString());
  const {exports} = new WebAssembly.Instance(module);
  print(exports.answer() + exports.another());
}
