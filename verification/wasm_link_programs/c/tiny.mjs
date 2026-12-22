export default async function main([module], print) {
  print(new WebAssembly.Instance(module).exports.answer(6));
}
