// Describe and run modules for the option campaign. Prints one JSON line per
// module: what it needs and offers, whether it is valid, and what each `t*`
// export returns. PIC modules are loaded as Emscripten's loader does it.
const fs = require('fs');
const KINDS = ['func', 'table', 'memory', 'global', 'tag'];

function describe(b) {
  let p = 8;
  const text = new TextDecoder();
  const leb = () => { let v = 0n, s = 0n, x; do { x = b[p++]; v |= BigInt(x & 127) << s; s += 7n; } while (x & 128); return Number(v); };
  const name = () => { const n = leb(); p += n; return text.decode(b.subarray(p - n, p)); };
  const limits = () => { const f = b[p++], min = leb(), max = f & 1 ? leb() : null, page = f & 8 ? leb() : 16; return { shared: !!(f & 2), wide: !!(f & 4), min, max, page }; };
  const list = f => Array.from({ length: leb() }, f);
  const m = { types: [], imports: [], exports: [], functions: [], tables: [], memories: [], globals: 0, customs: [], features: null };
  const type = () => { p++; const a = list(() => b[p++]), r = list(() => b[p++]); return a.join() + '>' + r.join(); };
  while (p < b.length) {
    const id = b[p++], size = leb(), end = p + size;
    if (id === 0) {
      const n = name();
      m.customs.push(n);
      if (n === 'target_features') m.features = list(() => String.fromCharCode(b[p++]) + name()).sort();
      if (n === 'dylink.0') {
        while (p < end) {
          const kind = b[p++], length = leb(), stop = p + length;
          if (kind === 1) m.dylink = { size: leb(), align: leb(), table: leb(), tableAlign: leb() };
          else if (kind === 2) m.needed = list(name);
          p = stop;
        }
      }
    } else if (id === 1) m.types = list(type);
    else if (id === 2) m.imports = list(() => {
      const module = name(), field = name(), kind = KINDS[b[p++]];
      let desc;
      if (kind === 'func') { desc = m.types[leb()]; m.functions.push(desc); }
      else if (kind === 'table') { desc = { type: b[p++], ...limits() }; m.tables.push(desc); }
      else if (kind === 'memory') { desc = limits(); m.memories.push(desc); }
      else if (kind === 'global') { desc = { type: b[p++], mutable: b[p++] }; m.globals++; }
      else { p++; desc = m.types[leb()]; }
      return { module, name: field, kind, desc };
    });
    else if (id === 3) m.functions.push(...list(() => m.types[leb()]));
    else if (id === 4) m.tables.push(...list(() => ({ type: b[p++], ...limits() })));
    else if (id === 5) m.memories.push(...list(limits));
    else if (id === 7) m.exports = list(() => { const n = name(), kind = KINDS[b[p++]], index = leb(); return { name: n, kind, desc: kind === 'func' ? m.functions[index] : null }; });
    p = end;
  }
  return m;
}

// Load a program: one module, or a PIC module and the library that it needs.
function load(modules) {
  const [m] = modules;
  const pic = m.customs.includes('dylink.0');
  const wide = m.memories.some(x => x.wide);
  const address = v => wide ? BigInt(v) : v;
  // A module with its own memory has little of it.
  const spare = m.imports.some(i => i.kind === 'memory');
  const pages = v => v === null ? undefined : wide ? BigInt(v) : v;
  let memory, table;
  const stack = new WebAssembly.Global({ value: wide ? 'i64' : 'i32', mutable: true }, address(spare ? 1 << 19 : 4096));
  // Names bind to the first module that has them.
  const owner = name => modules.find(l => l.live && l.live[name] !== undefined);
  const got = [];
  modules.forEach((l, n) => {
    l.memoryBase = spare ? (1 << 20) * (n + 1) : 4096;
    l.tableBase = 8 + 200 * n;
  });
  for (const l of modules) {
    const imports = l.imported = {};
    for (const i of l.imports) {
      let value;
      const base = { __memory_base: l.memoryBase, __table_base: l.tableBase, __table_base32: l.tableBase, number: 77 }[i.name];
      if (i.kind === 'func') {
        const wideResult = i.desc.endsWith('126');
        value = (...a) => {
          // A function of the program, unless nothing defines it.
          const found = i.module === 'env' && owner(i.name);
          if (found) return found.live[i.name](...a);
          if (i.name === 's4' && i.desc.endsWith('>')) {
            // It returns a structure through its first argument.
            new Int32Array((memory ?? Object.values(m.live).find(x => x instanceof WebAssembly.Memory)).buffer, Number(a[0]), 2).fill(0);
          }
          // Not from the arguments, which may be addresses.
          const n = 7 + i.module.length + i.name.length;
          return wideResult ? BigInt(n) : n;
        };
      } else if (i.kind === 'memory') {
        const d = i.desc, min = Math.max(d.min, pic ? 80 : 0);
        value = memory ??= new WebAssembly.Memory({ initial: pages(min), maximum: pages(d.max), shared: d.shared, ...(d.wide ? { address: 'i64' } : {}) });
      } else if (i.kind === 'table') {
        const d = i.desc, min = d.min + (pic ? 500 : 0);
        value = table ??= new WebAssembly.Table({ element: 'anyfunc', initial: d.wide ? BigInt(min) : min, ...(d.max === null ? {} : { maximum: d.wide ? BigInt(d.max) : d.max }), ...(d.wide ? { address: 'i64' } : {}) });
      } else if (i.kind === 'global' && i.name === '__stack_pointer') value = stack;
      else if (i.kind === 'global') {
        const t = { 127: 'i32', 126: 'i64', 125: 'f32', 124: 'f64' }[i.desc.type];
        value = new WebAssembly.Global({ value: t, mutable: !!i.desc.mutable }, t === 'i64' ? BigInt(base ?? 0) : base ?? 0);
        if (i.module.startsWith('GOT.')) got.push([i, value]);
      } else value = tag;
      (imports[i.module] ??= {})[i.name] = value;
    }
  }
  // A library's functions first, for the constants that the main module starts from.
  for (const l of [...modules].reverse()) l.live = new WebAssembly.Instance(l.module, l.imported).exports;
  const e = m.live;
  if (!pic) {
    // Another thread: the same memory, with a thread-local block of its own.
    if (e.__wasm_init_tls && memory && !e.__wasm_call_ctors) {
      const block = Number(memory.grow(pages(1))) * 65536;
      const other = new WebAssembly.Instance(m.module, m.imported).exports;
      other.__wasm_init_tls(address(block));
      m.thread = {};
      for (const name of tests(e)) if (name.endsWith('_tls') || name.endsWith('_string')) m.thread[name] = call(other, name);
    }
    return;
  }
  const slot = v => typeof table.length === 'bigint' ? BigInt(v) : v;
  const slots = new Map();
  for (const [i, global] of got) {
    const l = owner(i.name), found = l?.live[i.name];
    let v = 0;
    if (i.module === 'GOT.mem' && found instanceof WebAssembly.Global) v = Number(found.value) + l.memoryBase;
    else if (i.module === 'GOT.func' && typeof found === 'function') {
      if (!slots.has(i.name)) {
        for (v = Number(table.length) - 1; v > 0 && table.get(slot(v)) !== found; v--);
        if (!v) { v = Number(table.grow(slot(1))); table.set(slot(v), found); }
        slots.set(i.name, v);
      }
      v = slots.get(i.name);
    }
    global.value = typeof global.value === 'bigint' ? BigInt(v) : v;
  }
  for (const start of ['__wasm_apply_data_relocs', '__wasm_call_ctors']) for (const l of [...modules].reverse()) l.live[start]?.();
}

const tag = new WebAssembly.Tag({ parameters: ['i32'] });
// Thread-locals come last: wasm-ld can place them over other data.
const last = name => name.endsWith('_tls');
const tests = e => Object.keys(e).filter(name => /^t\d+_\d+_|^ta_/.test(name) && typeof e[name] === 'function')
  .sort((a, b) => last(a) - last(b) || (a < b ? -1 : 1));

function call(e, name) {
  try { return String(e[name]()); } catch (x) { return x instanceof WebAssembly.RuntimeError ? 'trap' : String(x); }
}

// Each argument is a module, or a module and its library with a comma between them.
for (const argument of process.argv.slice(2)) {
  const modules = argument.split(',').map(path => {
    const bytes = fs.readFileSync(path), m = describe(bytes);
    try { m.module = new WebAssembly.Module(bytes); } catch (x) { m.reason = String(x).replace(/ @\+\d+/, ''); }
    return m;
  });
  const [m] = modules;
  const out = { ...m, valid: !!m.module };
  if (modules.every(l => l.module)) {
    out.results = {};
    try {
      load(modules);
      for (const l of [...modules].reverse()) for (const name of tests(l.live)) out.results[name] = call(l.live, name);
      out.thread = m.thread;
    } catch (x) { out.results = { load: String(x).replace(/\d+/g, 'N') }; }
  }
  for (const name of ['types', 'functions', 'module', 'imported', 'live', 'memoryBase', 'tableBase']) delete out[name];
  console.log(JSON.stringify(out));
}
