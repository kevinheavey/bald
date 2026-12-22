// Run a WASI program, including one that starts threads (`wasi.thread-spawn`).
import {WASI} from 'node:wasi';
import {Worker, isMainThread, workerData} from 'node:worker_threads';

function system(args) {
  return new WASI({version: 'preview1', args: ['program', ...args], env: {CORPUS: 'yes'},
    preopens: {'/work': process.cwd()}, returnOnExit: true});
}

function imports(module, wasi, threads) {
  const found = {wasi_snapshot_preview1: wasi.wasiImport};
  if (threads) {
    found.env = {memory: threads.memory};
    found.wasi = {'thread-spawn': start => {
      const id = Atomics.add(threads.ids, 0, 1) + 1;
      // A trap in a thread ends the process, as Node reports it here.
      new Worker(new URL(import.meta.url), {workerData: {module, start, id, ...threads}}).unref();
      return id;
    }};
  }
  return found;
}

// Report a trap by the engine's reason for it. The stack trace names addresses.
function guarded(run) {
  try {
    return run();
  } catch (error) {
    if (!(error instanceof WebAssembly.RuntimeError)) throw error;
    process.stdout.write(`trap: ${error.message}\n`);
    return 134;
  }
}

export function wasi(module, file, args) {
  const shared = WebAssembly.Module.imports(module).some(i => i.kind === 'memory');
  // rustc's limits for wasm32-wasip1-threads.
  const threads = shared && {
    memory: new WebAssembly.Memory({initial: 256, maximum: 16384, shared: true}),
    ids: new Int32Array(new SharedArrayBuffer(4))};
  const host = system(args);
  const instance = new WebAssembly.Instance(module, imports(module, host, threads));
  if (instance.exports._start) return guarded(() => host.start(instance));
  // A reactor is a library: initialize it, then call what it exports.
  host.initialize(instance);
  for (const arg of args) process.stdout.write(`${arg}=${instance.exports[arg]()}\n`);
  return 0;
}

if (!isMainThread && workerData?.start !== undefined) {
  const {module, start, id, memory, ids} = workerData;
  const host = system([]);
  const instance = new WebAssembly.Instance(module, imports(module, host, {memory, ids}));
  // The thread shares the memory that the main thread has initialized.
  host.initialize({exports: {memory, _initialize() {}}});
  instance.exports.wasi_thread_start(id, start);
}
