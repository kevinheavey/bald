export default async function main([module], print) {
  const host = {log: (at, length) =>
    print(Buffer.from(new Uint8Array(exports.memory.buffer, at, length)).toString())};
  const {exports} = new WebAssembly.Instance(module, {host});
  print(exports.describe(5));
  print(exports.fail(2));
  if (exports.ANSWER) print(new Uint32Array(exports.memory.buffer, exports.ANSWER.value, 3));
  try {
    exports.fail(3);
  } catch (error) {
    print(`${error.name}: ${error.message}`);
  }
  if (exports.from_c) print(exports.from_c(4));
}
