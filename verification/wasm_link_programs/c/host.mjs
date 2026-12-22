// Print what the program reports. `run` or `_start` is its entry.
export default async function main([module], print) {
  let memory;
  // Addresses are BigInts in wasm64.
  const text = address => {
    const bytes = new Uint8Array(memory.buffer).subarray(Number(address));
    return Buffer.from(bytes.subarray(0, bytes.indexOf(0))).toString();
  };
  const host = {
    report: (name, value) => print(`${text(name)}=${value}`),
    report_float: (name, value) => print(`${text(name)}=${value}`),
    // Call back into the program, and say whether it trapped.
    traps: call => {
      try {
        instance.exports[text(call)]();
        return 0;
      } catch (error) {
        if (!(error instanceof WebAssembly.RuntimeError)) throw error;
        return 1;
      }
    },
  };
  const instance = new WebAssembly.Instance(module, {host});
  memory = instance.exports.memory;
  (instance.exports.run ?? instance.exports._start)();
}
