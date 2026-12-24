// Run a module the relink fuzzer linked and print what `run` returns, what
// the module exports, what the exported data `fuzz_shown` starts with, and
// what its custom section `fuzz` holds:
//
//   node run.mjs MODULE [threads] [wasm64]
//
// A position-independent module is loaded as a dynamic loader would: with
// memory and a table at other than their start, and the addresses it
// imports of its own definitions filled in from its exports.
import {readFileSync} from 'node:fs';

const [file, ...traits] = process.argv.slice(2);
const threads = traits.includes('threads');
const wide = traits.includes('wasm64');
const module = new WebAssembly.Module(readFileSync(file));
const pic = WebAssembly.Module.customSections(module, 'dylink.0').length > 0;
const pages = 64;
const base = {memory: 1 << 16, table: 16, stack: (pages << 16) - 16};
const address = value => wide ? BigInt(value) : value;
const pointer = wide ? 'i64' : 'i32';
const env = {
  fuzz_host_a: () => 11,
  fuzz_host_b: () => 0,
};
const got = {};
let table;
const imports = {env, 'GOT.mem': {}, 'GOT.func': {}};
for (const {module: from, name, kind} of WebAssembly.Module.imports(module)) {
  if (from.startsWith('GOT.')) {
    const slot = new WebAssembly.Global({value: pointer, mutable: true}, address(0));
    imports[from][name] = slot;
    (got[from] ??= []).push([name, slot]);
  } else if (kind === 'memory') {
    // The largest that the link flags allow, where they say.
    const limit = threads ? {initial: 16, maximum: 16, shared: true} : {initial: pages};
    env[name] = new WebAssembly.Memory(wide
      ? {...Object.fromEntries(Object.entries(limit).map(([k, v]) => [k, k === 'shared' ? v : BigInt(v)])), address: 'i64'}
      : limit);
  } else if (kind === 'table') {
    env[name] = table = new WebAssembly.Table({initial: address(256), element: 'anyfunc', ...(wide && {address: 'i64'})});
  } else if (kind === 'tag') {
    env[name] = new WebAssembly.Tag({parameters: [pointer]});
  } else if (kind === 'global') {
    const value = {__memory_base: base.memory, __table_base: base.table, __stack_pointer: base.stack,
      __table_base32: base.table}[name];
    if (value === undefined) throw new Error(`unexpected global ${name}`);
    const narrow = name.endsWith('32');
    env[name] = new WebAssembly.Global({value: narrow ? 'i32' : pointer, mutable: name === '__stack_pointer'},
      narrow ? value : address(value));
  } else if (!(name in env)) {
    env[name] = () => { throw new Error(`called ${from}.${name}`); };
  }
}
const {exports} = new WebAssembly.Instance(module, imports);
for (const [name, slot] of got['GOT.mem'] ?? []) {
  if (name in exports) slot.value = exports[name].value + address(base.memory);
}
for (const [name, slot] of got['GOT.func'] ?? []) {
  const target = exports[name] ?? (name.startsWith('fuzz_host') ? env[name] : undefined);
  if (target) {
    // One address for a function, wherever the module already holds it.
    const held = Array.from({length: Number(table.length)}, (_, i) => i).find(i => table.get(address(i)) === target);
    slot.value = address(held ?? Number(table.grow(address(1), target)));
  }
}
if (pic) exports.__wasm_apply_data_relocs?.();
// Exported commands call it themselves unless it is exported too.
exports.__wasm_call_ctors?.();
const names = WebAssembly.Module.exports(module).map(({name, kind}) => `${kind} ${name}`).sort();
// What the host reads through an exported address, which is itself layout.
const {fuzz_shown: shown, memory = env.memory} = exports;
const at = shown && Number(shown.value) + (pic ? base.memory : 0);
const held = shown ? [new DataView(memory.buffer).getUint32(at, true)] : [];
const custom = WebAssembly.Module.customSections(module, 'fuzz').map(b => Buffer.from(b).toString());
console.log([(exports.run() >>> 0).toString(16), ...names, ...held, ...custom].join('\n'));
