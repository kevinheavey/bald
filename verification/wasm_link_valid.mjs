// Write WebAssembly modules that probe a validator, with Node's verdicts.
//
// node wasm_link_valid.mjs probe OUT    every opcode with every operand type
// node wasm_link_valid.mjs random OUT   programs grown one instruction at a time
// node wasm_link_valid.mjs modules OUT  every section with each entry in turn
// node wasm_link_valid.mjs judge IN     only print verdicts for a batch
//
// A batch holds modules, each after its size in four bytes. The verdicts go to
// standard output, a line for each module.
import {readFileSync, writeFileSync} from 'node:fs'

const [mode, path] = process.argv.slice(2)
const batch = []
const verdicts = []

function leb(n) {
  const out = []
  for (; n > 127; n = Math.floor(n / 128)) out.push(n % 128 + 128)
  return [...out, n]
}
const vec = items => [...leb(items.length), ...items.flat()]
const section = (id, body) => [id, ...leb(body.length), ...body]
const name = text => vec([...Buffer.from(text)].map(c => [c]))

const [I32, I64, F32, F64, V128, FUNC, EXTERN, EXN] = [0x7f, 0x7e, 0x7d, 0x7c, 0x7b, 0x70, 0x6f, 0x69]
// Each type, and an instruction that pushes one.
const operands = [
  [[I32], [0x41, 0]], [[I64], [0x42, 0]], [[F32], [0x43, 0, 0, 0, 0]],
  [[F64], [0x44, 0, 0, 0, 0, 0, 0, 0, 0]], [[V128], [0xfd, 12, ...Array(16).fill(0)]],
  [[FUNC], [0xd0, 0x70]], [[EXTERN], [0xd0, 0x6f]], [[EXN], [0xd0, 0x69]],
  [[0x64, 0], [0xd2, 0]], [[0x63, 0], [0xd0, 0]], [[0x63, 1], [0xd0, 1]], [[0x6d], [0xd0, 0x6d]],
]
const locals = vec(operands.map(([type]) => [1, ...type]))
const func = (params, results) => [0x60, ...vec(params), ...vec(results)]

const before = [
  0, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
  // Type 4 has the shape of type 1, and types 5 and 6 refer to them.
  ...section(1, vec([func([], []), func([[I32], [I64]], [[F32]]), func([[I32]], []), func([[I32]], [[I32]]),
    func([[I32], [I64]], [[F32]]), func([[0x63, 1]], []), func([[0x63, 4]], [])])),
  ...section(2, vec([
    [...name('m'), ...name('t'), 4, 0, 2], [...name('m'), ...name('g'), 3, I32, 0],
    [...name('m'), ...name('f'), 0, 1]])),
  ...section(3, vec([[0], [2]])),
  ...section(4, vec([[FUNC, 0, 1], [EXTERN, 5, 1, 2], [0x63, 1, 0, 1]])),
  ...section(5, vec([[0, 1], [7, 1, 2]])),
  ...section(13, vec([[0, 0]])),
  ...section(6, vec([[I32, 1, 0x41, 0, 0x0b], [EXTERN, 1, 0xd0, 0x6f, 0x0b], [F64, 0, ...operands[3][1], 0x0b]])),
  ...section(7, vec([[...name('f'), 0, 0]])),
  ...section(9, vec([[1, 0, 1, 0], [5, 0x63, 1, 1, 0xd0, 1, 0x0b]])),
  ...section(12, [1]),
]
const after = section(11, vec([[1, 1, 0]]))

function judge(bytes) {
  const good = WebAssembly.validate(bytes)
  verdicts.push(good ? 'valid' : 'invalid')
  return good
}

/** A module whose first function has this code, without the last `end`. */
function program(code) {
  const body = [...locals, ...code, 0x0b]
  return Uint8Array.from([
    ...before, ...section(10, vec([[...leb(body.length), ...body], [2, 0, 0x0b]])), ...after])
}

function test(code) {
  const bytes = program(code)
  batch.push(bytes)
  return judge(bytes)
}

const UNREACHABLE = 0

// V8 is more lenient than the specification in unreachable code. It takes the
// result of ref.as_non_null and br_on_null for a value of any type, not only a
// reference, and forgets that br_if leaves values of the label's types. In any
// code it lets br_on_non_null name a label that takes nothing, and not only one
// that takes a reference. The random programs avoid these cases.
const nullTests = new Set([0xd4, 0xd5, 0xd6])
const BR_IF = 0x0d

/** Find the operands from the top down, and then the results if asked. */
function probe(op, results) {
  let stack = []
  for (let depth = 0; depth < 6; depth++) {
    const good = operands.filter(([, push]) => test([UNREACHABLE, ...push, ...stack, ...op, UNREACHABLE]))
    test([...stack, ...op])
    test([...stack, ...op, UNREACHABLE])
    if (good.length === 0 || good.length === operands.length) break
    stack = [...good[0][1], ...stack]
  }
  if (!results) return
  for (const start of [[UNREACHABLE], operands[0][1]]) {
    for (let drops = []; drops.length < 3; drops.push(0x1a)) {
      for (let i = 0; i < operands.length; i++) test([...start, ...stack, ...op, ...drops, 0x21, i, UNREACHABLE])
    }
  }
}

const immediates = [[0], [1], [2], [3], [0, 0], [1, 0], [0, 1], [1, 1], [2, 1], [2, 0], [3, 0], [4, 0], [5, 0],
  [0x41, 1, 0], [0x43, 1, 0], [0, 0, 0], [0, 0, 15], [0, 0, 16], [1, 0, 7], [2, 0, 3], [3, 0, 1], [3, 0, 2], [15], [16],
  [0x70], [0x6f], [0x7f], [1, 0x7f], [1, 0x7b], [1, 0x70], [2, 0x7f, 0x7f], Array(16).fill(31),
  Array(16).fill(32), [2, 0x80, 0x80, 0x80, 0x80, 0x10], [2, 0xff, 0xff, 0xff, 0xff, 0x0f]]

// Structured instructions, or those that end one, need more than immediates.
const structured = new Set([0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x0b, 0x18, 0x19, 0x1f])

function probeAll() {
  const ops = []
  for (let x = 0; x < 256; x++) if (x < 0xfb && !structured.has(x) && !nullTests.has(x)) ops.push([x])
  for (const [prefix, count] of [[0xfc, 24], [0xfd, 290], [0xfe, 90]]) {
    for (let n = 0; n < count; n++) ops.push([prefix, ...leb(n)])
  }
  const accepts = op => test([UNREACHABLE, ...op, 0x1a, 0x1a, 0x1a, UNREACHABLE])
  for (const op of ops) {
    if (accepts(op)) {
      probe(op, true)
      continue
    }
    const good = immediates.map(more => [...op, ...more]).filter(accepts)
    good.slice(0, 6).forEach((op, i) => probe(op, i < 2))
  }
}

/** A fixed sequence of numbers below n (xorshift). */
let state = 0x2545f491
function below(n) {
  state ^= state << 13
  state ^= state >>> 17
  state ^= state << 5
  return (state >>> 0) % n
}
const pick = list => list[below(list.length)]

const blockTypes = [[0x40], [0x40], [I32], [F64], [0x64, 0], [1], [2], [3], [5]]
const clauses = () => vec(Array.from({length: below(3)}, () =>
  pick([() => [0, below(3), below(4)], () => [1, below(3), below(4)], () => [2, below(4)], () => [3, below(4)]])()))
const pieces = [
  ...Array(4).fill(() => pick(operands)[1]),
  () => [0x20, below(operands.length + 1)], () => [0x21, below(operands.length)], () => [0x22, below(operands.length)],
  () => [0x02, ...pick(blockTypes)], () => [0x03, ...pick(blockTypes)], () => [0x04, ...pick(blockTypes)],
  () => [0x06, ...pick(blockTypes)], () => [0x1f, ...pick(blockTypes), ...clauses()],
  () => [0x05], () => [0x07, below(3)], () => [0x19], () => [0x18, below(5)],
  () => [0x0b], () => [0x0b], () => [0x0b], () => [0x1a], () => [0x1a], () => [0x1b], () => [0x1c, 1, ...pick(operands)[0]],
  () => [0x0c, below(5)], () => [0x0d, below(5)], () => [0x0e, 2, below(4), below(4), below(4)],
  () => [0x0f], () => [0x00],
  () => [0x08, below(3)], () => [0x09, below(4)], () => [0x0a],
  () => [0x10, below(4)], () => [0x12, below(4)], () => [0x14, below(7)], () => [0x15, below(7)],
  () => [0x11, below(7), below(3)], () => [0x13, below(7), below(3)],
  () => [0xd1], () => [0xd4], () => [0xd5, below(4)], () => [0xd6, below(4)], () => [0xd6, below(4)], () => [0x6a], () => [0x7c],
]

/** How many `end`s are missing, when every added piece was accepted. */
const opens = piece => ({0x02: 1, 0x03: 1, 0x04: 1, 0x06: 1, 0x1f: 1, 0x0b: -1, 0x18: -1})[piece[0]] ?? 0

function grow() {
  let code = []
  let depth = 0
  for (let i = 0; i < 160; i++) {
    const piece = pick(pieces)()
    const next = [...code, ...piece]
    const after = depth + opens(piece)
    if (after < 0 || after > 6) continue
    // `unreachable` before each `end` accepts whatever is on the stack.
    const ends = Array.from({length: after}, () => [UNREACHABLE, 0x0b]).flat()
    if (nullTests.has(piece[0]) || piece[0] === BR_IF) {
      const accepts = more => WebAssembly.validate(program([...code, ...more, ...ends, UNREACHABLE]))
      const unreachable = accepts(Array(200).fill(0x1a))
      // No label takes a vector, so only one that takes nothing accepts this.
      const empty = accepts([...operands[4][1], 0x0c, piece[1]])
      if (piece[0] === BR_IF ? unreachable && !empty : unreachable || piece[0] === 0xd6 && empty) continue
    }
    if (test([...next, ...ends, UNREACHABLE])) {
      test([...next, ...Array(after).fill(0x0b)])
      code = next
      depth = after
    }
  }
}

// Entries for each section of a module, good and bad, by section number.
const wide = [0x80, 0x80, 0x80, 0x80]
const offsets = [
  [0x41, 0], [0x42, 0], [0x23, 0], [0x23, 1], [0x23, 2], [0x23, 3], [0x23, 4], [0x23, 9], [0x41, 1, 0x41, 2, 0x6a],
  [0x41, 1, 0x41, 2, 0x6c], [0x41, 1, 0x41, 2, 0x6d], [0x42, 1, 0x42, 2, 0x7d], [0x42, 1, 0x42, 2, 0x7f], [], [0x01, 0x41, 0],
  [0x41, 0, 0x1a, 0x41, 0], [0x41, 0, 0x41, 0], [0x00], [0x10, 0], [0x02, 0x40, 0x0b, 0x41, 0], [0x20, 0], [0xd0, 0x70],
  [0xd0, 0x6f], [0xd0, 0], [0xd0, 9], [0xd2, 0], [0xd2, 1], [0xd2, 9], [0xd0, 0x73], operands[2][1], operands[4][1],
  [0x41, 0xff, 0xff, 0xff, 0xff, 0x07], [0x41, 0xff, 0xff, 0xff, 0xff, 0x08], [0x41, 0x80, 0x80, 0x80, 0x80, 0x78],
].map(code => [...code, 0x0b])
const refs = [[0x70], [0x6f], [0x69], [0x73], [0x72], [0x74], [0x6e], [0x64, 0], [0x63, 0], [0x64, 0x70], [0x63, 0x6f], [0x63, 1],
  [0x63, 2], [0x63, 9], [0x63, 0xff, 0x7f], [0x63, 0x40]]
const types = [[I32], [V128], [0x78], [0x40], [0x68], ...refs]
// V8 allows no table of this size, whatever its type says.
const huge = [0, ...wide, 1]
const sizes = [[0, 0], [0, 1], [1, 1, 0], [1, 1, 1], [1, 0, 5], [2, 1], [3, 1, 2], [3, 2, 1], [4, 1], [5, 1, 1], [5, 2, 1], [6, 1],
  [7, 1, 2], [16, 1], [0, 0x80, 0x80, 4], [0, 0x81, 0x80, 4], [1, 0, 0x80, 0x80, 4], [1, 0, 0x81, 0x80, 4],
  [0, ...wide, 0x10], huge, [0, 0x80, 0], [0, ...wide, 0], [0, ...wide, 0x80, 0], [4, ...wide, 0x80, 0], [0, 0, 0]]
const names = [name(''), name('f'), name('g'), [2, 0xc3, 0xa9], [2, 0xc1, 0x81], [1, 0x80], [2, 0xc3, 0x41], [3, 0xed, 0xa0, 0x80],
  [3, 0xed, 0x9f, 0xbf], [3, 0xe0, 0x9f, 0x80], [3, 0xe0, 0xa0, 0x80], [4, 0xf4, 0x8f, 0xbf, 0xbf], [4, 0xf4, 0x90, 0x80, 0x80],
  [4, 0xf0, 0x8f, 0x80, 0x80], [4, 0xf0, 0x90, 0x80, 0x80], [1, 0xff], [3, 0xe2, 0x82], [4, 0xf5, 0x80, 0x80, 0x80]]
const entries = {
  1: [...types.map(t => func([t], [])), ...types.map(t => func([], [t])), func([[0x63, 3]], []), func([[0x63, 4]], []),
    [0x61, 0, 0], func([[I32], [I32]], [[I32], [I32]])],
  2: [...names.flatMap(n => [[...name('m'), ...n, 0, 0], [...n, ...name('m'), 0, 0]]),
    ...[[0, 0], [0, 9], [1, FUNC, 0, 1], [1, I32, 0, 1], [1, 0x64, 0, 0, 1], [1, 0x63, 9, 0, 1], [3, I32, 0], [3, I32, 1], [3, I32, 2],
      [3, 0x64, 0, 0], [3, 0x63, 9, 0], [4, 0, 0], [4, 0, 1], [4, 0, 2], [4, 0, 9], [4, 1, 0], [5, 0]].map(x => [...name('m'), ...name('n'), ...x]),
    ...sizes.map(x => [...name('m'), ...name('n'), 2, ...x])],
  4: [...refs.map(t => [...t, 0, 1]), [I32, 0, 1], ...sizes.filter(x => x !== huge).map(x => [FUNC, ...x]), [FUNC, 1, 0, 0xff, 0xff, 0xff, 0xff, 0x0f]],
  5: sizes,
  13: [[0, 0], [0, 1], [0, 2], [0, 9], [1, 0]],
  6: [...offsets.flatMap(e => [[I32, 0, ...e], [I64, 1, ...e]]), ...types.flatMap(t => offsets.slice(20).map(e => [...t, 0, ...e])),
    [I32, 2, 0x41, 0, 0x0b]],
  7: [...names.map(n => [...n, 0, 0]),
    ...[0, 1, 2, 3, 4, 5].flatMap(k => [0, 1, 2, 3, 4, 5].map(i => [...name('x'), k, i]))],
  9: [...offsets.flatMap(e => [[0, ...e, 1, 0], [2, 1, ...e, 0, 1, 0], [2, 2, ...e, 0, 0], [4, ...e, 0]]),
    ...refs.flatMap(t => offsets.slice(20, 29).map(e => [5, ...t, 1, ...e])),
    ...refs.flatMap(t => [0, 1, 2, 9].map(table => [6, table, 0x41, 0, 0x0b, ...t, 0])),
    [1, 0, 1, 0], [1, 1, 0], [1, 0, 1, 9], [3, 0, 1, 1], [7, 0x70, 1, 0xd2, 1, 0x0b], [8, 0], [2, 0, 0x41, 0, 0x0b, 0, 1, 0]],
  11: [...offsets.flatMap(e => [[0, ...e, 1, 7], [2, 1, ...e, 0]]), [2, 9, 0x41, 0, 0x0b, 0], [1, 1, 0], [1, 2, 0], [3, 0], [0x81, 0, 0]],
}
const first = {
  1: [func([], []), func([], [[I32]]), func([[I32]], [])],
  2: [[...name('m'), ...name('f'), 0, 0], [...name('m'), ...name('g'), 3, I32, 0], [...name('m'), ...name('h'), 3, I64, 0],
    [...name('m'), ...name('v'), 3, I32, 1]],
  3: [[0], [1], [2]],
  4: [[FUNC, 0, 1], [EXTERN, 0, 1], [0x63, 0, 0, 1]],
  5: [[0, 1], [4, 1]],
  13: [[0, 0]],
  6: [[I32, 0, 0x41, 0, 0x0b]],
  7: [[...name('f'), 0, 0]],
  8: null,
  9: [],
  12: null,
  10: [[2, 0, 0x0b], [4, 0, 0x41, 0, 0x0b], [2, 0, 0x0b]],
  11: [[1, 1, 0]],
}

/** Judge a module with these sections in this order. */
function whole(sections) {
  const bytes = Uint8Array.from([0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...sections.flat()])
  batch.push(bytes)
  return judge(bytes)
}
const order = [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11]
const build = changes => order.flatMap(id => {
  const content = id in changes ? changes[id] : first[id] && vec(first[id])
  return content ? [section(id, content)] : []
})

function modules() {
  whole(build({}))
  for (const [id, list] of Object.entries(entries)) {
    for (const entry of list) {
      whole(build({[id]: vec([...first[id], entry])}))
      whole(build({[id]: vec([entry, ...first[id]])}))
      whole(build({[id]: vec([entry])}))
    }
    whole(build({[id]: [...vec(first[id]), 0]}))
    whole(build({[id]: [first[id].length + 1, ...first[id].flat()]}))
  }
  for (let i = 0; i < 6; i++) {
    whole(build({8: [i]}))
    whole(build({12: [i]}))
    whole(build({3: vec(Array(i).fill([0]))}))
  }
  // Only a module with a data count section may name its data.
  for (const count of [null, [1], [0]]) whole(build({12: count, 10: vec([[4, 0, 0xfc, 9, 0, 0x0b], ...first[10].slice(1)].map(
    b => b.length > 5 ? [5, ...b.slice(1)] : b))}))
  whole(build({10: null}))
  whole(build({3: null}))
  whole(build({3: null, 10: null, 7: null}))
  whole(build({3: [0], 10: null, 7: null}))
  const all = build({8: [0], 9: vec([[1, 0, 0]]), 12: [1]})
  for (let i = 0; i < all.length; i++) {
    whole(all.toSpliced(i, 0, all[i]))
    whole(all.toSpliced(i, 1))
    if (i) whole(all.toSpliced(i - 1, 2, all[i], all[i - 1]))
    for (const n of names) whole(all.toSpliced(i, 0, section(0, n)))
    whole(all.toSpliced(i, 0, section(0, [])))
    whole(all.toSpliced(i, 0, section(14, [])))
  }
}

if (mode === 'judge') {
  const all = readFileSync(path)
  for (let p = 0; p < all.length;) {
    const size = all.readUInt32LE(p)
    judge(all.subarray(p + 4, p + 4 + size))
    p += 4 + size
  }
} else {
  if (mode === 'probe') probeAll()
  else if (mode === 'modules') modules()
  else for (let i = 0; i < 400; i++) grow()
  writeFileSync(path, Buffer.concat(batch.flatMap(bytes => {
    const size = Buffer.alloc(4)
    size.writeUInt32LE(bytes.length)
    return [size, bytes]
  })))
}
process.stdout.write(verdicts.join('\n') + '\n')
