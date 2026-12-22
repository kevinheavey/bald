export default async function main([module], print) {
  const memory = new WebAssembly.Memory({initial: 4, maximum: 16});
  const callbacks = [];
  const {exports} = new WebAssembly.Instance(module, {
    env: {memory, unlisted: n => print(`unlisted ${n}`)},
    math: {twice: n => n * 2},
    'odd module': {'odd/name\u00e9': n => n * 3n},
    events: {listen: f => callbacks.push(f)},
  });
  exports['start listening']();
  for (const f of callbacks) exports.__indirect_function_table.get(f)(7);
  print(`seen ${exports.seen()}`);
  print(`odd ${exports.odd(5n)}`);
  print(`address ${exports.address()}`);
  print(`data ${new Int32Array(memory.buffer, exports.data(), 2)}`);
  // The host may add its own functions when the table can grow.
  const at = exports.__indirect_function_table.grow(1);
  exports.__indirect_function_table.set(at, exports.seen);
  print(`grown ${exports.__indirect_function_table.get(at)()}`);
}
