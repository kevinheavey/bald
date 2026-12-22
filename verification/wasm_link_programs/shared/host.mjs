// A small dynamic loader for modules with a `dylink.0` section.
function dylink(module) {
  const bytes = new Uint8Array(WebAssembly.Module.customSections(module, 'dylink.0')[0]);
  let at = 0;
  const leb = () => {
    let value = 0;
    for (let shift = 0; ; shift += 7) {
      const byte = bytes[at++];
      value += (byte & 127) * 2 ** shift;
      if (byte < 128) return value;
    }
  };
  const info = {memory: 0, align: 0, table: 0, needed: []};
  while (at < bytes.length) {
    const kind = leb(), end = leb() + at;
    if (kind === 1) {
      info.memory = leb();
      info.align = leb();
      info.table = leb();
    } else if (kind === 2) {
      for (let n = leb(); n; n--) {
        const length = leb();
        info.needed.push(Buffer.from(bytes.subarray(at, at + length)).toString());
        at += length;
      }
    }
    at = end;
  }
  return info;
}

export default async function main(modules, print) {
  const memory = new WebAssembly.Memory({initial: 4});
  const table = new WebAssembly.Table({initial: 1, element: 'anyfunc'});
  const immutable = value => new WebAssembly.Global({value: 'i32'}, value);
  const mutable = value => new WebAssembly.Global({value: 'i32', mutable: true}, value);
  const stack = mutable(65536);
  let next = 65536;
  const functions = {print}, addresses = {}, slots = {}, tableSlots = {};
  const slot = (space, name) => (space[name] ??= mutable(0));
  const instances = [];
  // The library comes last on the command line and is loaded first.
  for (const module of modules.toReversed()) {
    const info = dylink(module);
    print(`needs ${info.needed.map(n => n.split('/').pop())}`);
    const base = Math.ceil(next / 2 ** info.align) * 2 ** info.align;
    next = base + info.memory;
    const tableBase = table.grow(info.table);
    const env = {memory, __indirect_function_table: table, __stack_pointer: stack,
      __memory_base: immutable(base), __table_base: immutable(tableBase)};
    const imports = {env, 'GOT.mem': {}, 'GOT.func': {}};
    for (const {module: from, name, kind} of WebAssembly.Module.imports(module)) {
      if (from === 'GOT.mem') imports[from][name] = slot(slots, name);
      else if (from === 'GOT.func') imports[from][name] = slot(tableSlots, name);
      else if (kind === 'function') env[name] = (...args) => functions[name](...args);
      else if (!(name in env)) throw new Error(`unknown import ${from}.${name}`);
    }
    const {exports} = new WebAssembly.Instance(module, imports);
    for (const [name, item] of Object.entries(exports)) {
      if (typeof item === 'function') functions[name] ??= item;
      else if (item instanceof WebAssembly.Global) addresses[name] ??= base + item.value;
    }
    instances.push(exports);
  }
  for (const [name, global] of Object.entries(slots)) {
    if (!(name in addresses)) throw new Error(`no data ${name}`);
    global.value = addresses[name];
  }
  for (const [name, global] of Object.entries(tableSlots)) {
    global.value = table.grow(1);
    table.set(global.value, functions[name]);
  }
  for (const exports of instances) exports.__wasm_apply_data_relocs?.();
  for (const exports of instances) exports.__wasm_call_ctors?.();
  instances.at(-1).run();
}
