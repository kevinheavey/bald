// Run a linked module and write what it does to standard output.
//
//   node run.mjs INTERFACE HOST MODULE [ARGUMENT...]
//
// HOST is `wasi`, or a script whose default export receives the modules and
// `print`. INTERFACE names a file for the modules' imports and exports.
import {readFileSync, writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

const [interfaceFile, host, ...rest] = process.argv.slice(2);
const files = rest.filter(name => name.endsWith('.wasm'));
const modules = files.map(name => new WebAssembly.Module(readFileSync(name)));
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
