// The parts of WASI 0.2 that component.rs needs, in the form that a component
// runtime gives them to the module inside.
class Exit extends Error {}

export default async function main([module], print) {
  let text = '';
  const view = () => new DataView(exports.memory.buffer);
  const string = (at, value) => {
    const bytes = new TextEncoder().encode(value);
    const place = exports.cabi_realloc(0, 0, 1, bytes.length);
    new Uint8Array(exports.memory.buffer, place, bytes.length).set(bytes);
    view().setUint32(at, place, true);
    view().setUint32(at + 4, bytes.length, true);
  };
  // A list of tuples of `width` strings.
  const list = (at, strings, width) => {
    const place = exports.cabi_realloc(0, 0, 4, 8 * strings.length);
    strings.forEach((s, i) => string(place + 8 * i, s));
    view().setUint32(at, place, true);
    view().setUint32(at + 4, strings.length / width, true);
  };
  const write = (stream, at, length, result) => {
    text += Buffer.from(new Uint8Array(exports.memory.buffer, at, length)).toString();
    view().setUint8(result, 0);
  };
  const functions = {
    'get-arguments': at => list(at, ['program', 'one', 'three'], 1),
    'get-environment': at => list(at, ['CORPUS', 'yes'], 2),
    'get-stdout': () => 1,
    'get-terminal-stdout': at => view().setUint8(at, 0),
    '[method]output-stream.check-write': (stream, at) => {
      view().setUint8(at, 0);
      view().setBigUint64(at + 8, 4096n, true);
    },
    '[method]output-stream.write': write,
    '[method]output-stream.blocking-write-and-flush': write,
    '[method]output-stream.blocking-flush': (stream, at) => view().setUint8(at, 0),
    '[resource-drop]output-stream': () => {},
    'exit': failed => { throw new Exit(`exit ${failed}`); },
    'exit-with-code': code => { throw new Exit(`exit ${code}`); },
  };
  const imports = {};
  for (const {module: from, name} of WebAssembly.Module.imports(module)) {
    imports[from] ??= {};
    imports[from][name] = functions[name] ?? (() => { throw new Error(`called ${from} ${name}`); });
  }
  const {exports} = new WebAssembly.Instance(module, imports);
  const run = Object.keys(exports).find(name => /^wasi:cli\/run@.*#run$/.test(name));
  try {
    print(`returned ${exports[run]()}`);
  } catch (error) {
    if (!(error instanceof Exit)) throw error;
    text += error.message;
  }
  print(text);
}
