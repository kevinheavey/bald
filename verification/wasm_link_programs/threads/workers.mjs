import {Worker, isMainThread, parentPort, workerData} from 'node:worker_threads';

function start(module, memory) {
  const {exports} = new WebAssembly.Instance(module, {env: {memory}});
  exports.__stack_pointer.value = exports.allocate(16384) + 16384;
  exports.start_thread(exports.new_tls());
  return exports;
}

export default async function main([module], print) {
  const memory = new WebAssembly.Memory({initial: 32, maximum: 64, shared: true});
  const {exports} = new WebAssembly.Instance(module, {env: {memory}});
  // The first instance has thread-locals and a stack from the linker.
  print(`main ${exports.work(0)}`);
  exports.change();
  const results = await Promise.all([0, 1, 2, 3].map(id => new Promise((resolve, reject) => {
    const worker = new Worker(new URL(import.meta.url), {workerData: {module, memory, id}});
    worker.once('message', resolve).once('error', reject);
  })));
  print(`threads ${results.map(r => r.value)}`);
  print(`separate ${new Set([exports.tls_address(), ...results.map(r => r.address)]).size}`);
  print(`total ${exports.read_total()}`);
}

if (!isMainThread) {
  const {module, memory, id} = workerData;
  const exports = start(module, memory);
  parentPort.postMessage({value: exports.work(id), address: exports.tls_address()});
}
