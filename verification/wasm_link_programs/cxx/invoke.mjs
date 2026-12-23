// The part of Emscripten's runtime that throws and catches.
class Thrown extends Error {
  constructor(object, type) { super(); Object.assign(this, {object, type}); }
}
export default async function main([module], print) {
  let exports, last, second = 0;
  const text = address => {
    const bytes = new Uint8Array(exports.memory.buffer).subarray(address);
    return Buffer.from(bytes.subarray(0, bytes.indexOf(0))).toString();
  };
  const report = (name, value) => print(`${text(name)}=${value}`);
  // No class here has a base.
  const match = (...types) => {
    second = types.find(type => type === 0 || type === last.type) ?? 0;
    return last.object;
  };
  const env = {
    __cxa_throw: (object, type) => { throw last = new Thrown(object, type); },
    __resumeException: () => { throw last; },
    llvm_eh_typeid_for: type => type,
    getTempRet0: () => second,
    setTempRet0: value => { second = value; },
  };
  for (const {module: from, name} of WebAssembly.Module.imports(module)) {
    if (from !== 'env') continue;
    if (name.startsWith('__cxa_find_matching_catch_')) env[name] = match;
    if (name.startsWith('invoke_')) env[name] = (index, ...args) => {
      try {
        return exports.__indirect_function_table.get(index)(...args);
      } catch (error) {
        if (!(error instanceof Thrown)) throw error;
        exports.setThrew(1, 0);
      }
    };
  }
  ({exports} = new WebAssembly.Instance(module, {env, host: {report, report_float: report}}));
  exports.run();
}
