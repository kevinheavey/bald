export default async function main([module], print) {
  const {exports} = new WebAssembly.Instance(module);
  print([0, 1, 2].map(i => exports.apply(i, 81n)));
  print(exports.scale(1n << 62n, 1000n, 1024n));
  try {
    exports.apply(3, 1n);
  } catch (error) {
    print(error.name);
  }
}
