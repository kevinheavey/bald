import run from './host.mjs';
export default async function main(modules, print) {
  await run(modules, print);
  const {keep, fetch} = new WebAssembly.Instance(modules[0], {host: {report() {}, report_float() {}}}).exports;
  keep(3, {word: 'reference'});
  print(fetch(3).word);
}
