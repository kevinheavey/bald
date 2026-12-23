// Run a linked module and write what it does to standard output.
//
//   node run.mjs INTERFACE HOST MODULE [ARGUMENT...]
//
// A MODULE may be a component, which stands for the first module in it.
// HOST is `wasi`, or a script whose default export receives the modules and
// `print`. INTERFACE names a file for the modules' imports and exports.
import {readFileSync, writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const [interfaceFile, host, ...rest] = process.argv.slice(2);
const files = rest.filter(name => name.endsWith('.wasm'));

function moduleIn(bytes) {
  // Bytes 6 and 7 tell a component, whose sections look like those of a module.
  if (!bytes[6]) return bytes;
  for (let at = 8; at < bytes.length;) {
    const id = bytes[at++];
    let size = 0;
    for (let shift = 0, more = true; more; shift += 7) {
      size += (bytes[at] & 127) * 2 ** shift;
      more = bytes[at++] > 127;
    }
    if (id === 1) return bytes.subarray(at, at + size);
    at += size;
  }
  throw new Error('a component without a module');
}

const modules = files.map(name => new WebAssembly.Module(moduleIn(readFileSync(name))));
const names = items => items.map(i => [i.kind, i.module, i.name].filter(x => x !== undefined).join(' ')).sort();
writeFileSync(interfaceFile, JSON.stringify(modules.map(m => ({
  imports: names(WebAssembly.Module.imports(m)), exports: names(WebAssembly.Module.exports(m))})), null, 1));

if (host === 'wasi') {
  const {wasi} = await import('./wasi.mjs');
  process.exitCode = wasi(modules[0], files[0], rest.filter(name => !name.endsWith('.wasm')));
} else {
  const {default: main} = await import(pathToFileURL(host));
  await main(modules, line => process.stdout.write(`${line}\n`), files);
}
