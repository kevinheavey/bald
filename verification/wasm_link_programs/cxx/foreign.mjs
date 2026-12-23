// The program exports its tag, so both sides can throw and catch by it.
export default async function main([module], print) {
  let tag;
  const other = new WebAssembly.Tag({parameters: ['i32']});
  const host = {
    report: (name, value) => print(`cleanup ${value}`),
    throw_number: n => { if (n) throw new WebAssembly.Exception(n < 100 ? tag : other, [n]); },
  };
  const {exports} = new WebAssembly.Instance(module, {host});
  tag = exports.__cpp_exception;
  const attempt = (what, call) => {
    try {
      print(`${what} returned ${call()}`);
    } catch (error) {
      if (!(error instanceof WebAssembly.Exception)) throw error;
      print(`${what} threw ${error.is(tag) ? `ours ${error.getArg(tag, 0)}` : `other ${error.getArg(other, 0)}`}`);
    }
  };
  attempt('quiet', () => exports.pass(0));
  attempt('ours', () => exports.pass(5));
  attempt('other', () => exports.pass(105));
  attempt('ours into C++', () => exports.caught(6));
  // C++ catches only its own tag, even by `catch (...)`.
  attempt('other into C++', () => exports.caught(106));
  attempt('from C++', () => exports.raise(7));
}
