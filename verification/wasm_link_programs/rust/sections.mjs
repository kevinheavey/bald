export default async function main([module], print) {
  const imports = {
    'host': {
      'log': (at, length) => print(Buffer.from(new Uint8Array(exports.memory.buffer, at, length)).toString()),
      'add-two': x => x + 2n},
    './snippets/other.js': {'log': x => { print(x); return x * 2; }}};
  const {exports} = new WebAssembly.Instance(module, imports);
  // Nothing but the program itself runs its constructors here.
  exports.__wasm_call_ctors?.();
  print(exports.run(5));
  print(exports.run(1));
}
