#!/usr/bin/env python3
"""Lower the RELR edit transaction from rustc 1.100 dev MIR.

Enumerate normal paths up to the iterator back edge, threading local values
through copies and reborrows. Rust allocation, iteration, deref and conversions
have their usual contracts. Only the call patterns below are supported.
Unwind cleanup is outside the successful-allocation model. Check arithmetic
assertions separately in Lean. Reject any unrecognised instruction or edge.
"""
import argparse
from collections import Counter
from pathlib import Path
import re


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def normal(text):
    text = re.sub(r"\{closure@[^}]+\}", "Closure", text)
    text = re.sub(r"\b(?:no_retag |move |copy )", "", text)
    for prefix in ("bald_elf_replace_elf::", "bald_elf_replace_spans::cursor::", "std::vec::"):
        text = text.replace(prefix, "")
    return text


def paths(source, name, params):
    """A path records every non-trivial expression as well as branch choices.
    Aliases point to the same abstract object, including the mutated vectors.
    The two loops can only jump back to the borrow of the same iterator.
    """
    prefix = r"edit::<impl at [^>]+>::" if name.startswith("edit.") else ""
    pat = rf"^fn {prefix}{re.escape(name.split('.')[-1])}\(([^\n]*)\) -> [^\n]+ \{{\n(.*?)^\}}"
    functions = re.findall(pat, source, re.M | re.S)
    require(len(functions) == 1, name)
    args, body = functions[0]
    variables = re.findall(r"(?:^|, )(_\d+): ", args)
    require(len(variables) == len(params), args)
    blocks = {}
    for key, ops in re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S):
        blocks[key] = [normal(s.strip()) for s in ops.strip().splitlines()]
    visited = set()

    def walk(bb, env, trail, seen):
        if bb in seen:
            require(blocks[bb][0].endswith(" = &mut " + seen[bb][0] + ";"), (bb, trail))
            # All live references from the preheader must still point at
            # the same objects. Mutations via push/extend are recorded
            # in the trace. A silent reassignment is not such an effect.
            var, before = seen[bb]
            require(all(env[k] == v for k, v in before.items()), "loop input changed")
            yield (*trail, "again " + before[var])
            return
        visited.add(bb)
        lines = blocks[bb]
        borrow = re.fullmatch(r"_\d+ = &mut (_\d+);", lines[0])
        var = borrow[1] if borrow else ""
        seen = {**seen, bb: (var, env)}
        env = env.copy()
        for j, line in enumerate(lines):
            require(line.endswith(";"), line)
            op, arrow, edge = line[:-1].partition(" -> [")
            require((j == len(lines)-1) == (bool(arrow) or op.startswith("goto -> ") or op in ("return", "unreachable")), line)

            def subst(expr):
                return re.sub(r"(?<!\w)_\d+\b", lambda x: env[x[0]], expr)

            if op == "return":
                yield (*trail, "return " + env["_0"])
                return
            if op == "unreachable":
                yield (*trail, "unreachable")
                return
            if op.startswith("switchInt"):
                selector = subst(op)
                require(re.fullmatch(r"(?:\d+: bb\d+, )+otherwise: bb\d+\]", edge), line)
                for key, dst in re.findall(r"(\w+): bb(\d+)", edge):
                    yield from walk(dst, env, (*trail, selector + "=" + key), seen)
                return
            if op.startswith("goto -> "):
                edge = op[8:]
                require(re.fullmatch("bb[0-9]+", edge), line)
                yield from walk(edge[2:], env, trail, seen)
                return
            if op.startswith("drop("):
                # No user-defined Drop impls on the supported containers.
                trail = (*trail, subst(op))
            elif op.startswith("assert("):
                guard = re.fullmatch(r'assert\(!\((_\d+)\.1: bool\), "attempt to compute [^"]+", .+\)', op)
                require(guard, line)
                trail = (*trail, "safe " + env[guard[1]])
            else:
                local, rhs = op.split(" = ", 1)
                require(re.fullmatch("_[0-9]+", local), line)
                expression = subst(rhs)
                alias = re.fullmatch(r"(?:&(?:mut )?|\(\*)?(_\d+)\)?", rhs)
                if alias:
                    env[local] = env[alias[1]]
                elif rhs in ("const true", "const false") and local != "_0":
                    env[local] = rhs  # drop flag, relevant only if read
                else:
                    value = "t" + str(len(trail))
                    trail = (*trail, value + "=" + expression)
                    env[local] = value
            if arrow:
                edge_match = re.fullmatch(r"(success|return): bb(\d+), unwind(?:: bb\d+| continue)\]", edge)
                require(edge_match and (edge_match[1] == "success") == op.startswith("assert("), line)
                yield from walk(edge_match[2], env, trail, seen)
    result = list(walk("0", {**({"_0":"unit"} if name == "edit.push" else {}), **dict(zip(variables, params, strict=True))}, (), {}))
    require(visited == set(blocks), (name, set(blocks) - visited))
    return result


FUNCTIONS = {
    "packable": ["r", "relative"],
    "retained": ["p", "gone"],
    "route": ["r", "relative", "map"],
    "edit.push": ["plan", "action", "queue"],
    "edit.publish": ["ready", "queue"],
    "edit.finish": ["plan", "area"],
    "edit.rewrite": ["table", "area", "map", "gone", "input", "relative", "queue"],
    "edit.rewrite::{closure#0}": ["closure", "p"],
}


def chain(*ops):
    """Instructions name their inputs by index on the current path."""
    return tuple(ops)


def check_tree(traces, *branches):
    expected = Counter()
    for branch in branches:
        numbered = []
        for i, op in enumerate(branch):
            if not op.startswith(("switchInt(", "drop(", "safe ", "again ", "return ", "unreachable")):
                op = f"t{i}={op}"
            numbered.append(op)
        expected[tuple(numbered)] += 1
    actual = Counter(traces)
    require(actual == expected, ("unexpected MIR path", list(actual - expected)[:1]))


def cast(i):
    return f"t{i} as &[u8] (PointerCoercion(Unsize, Implicit))"


def le(i, kind="u64"):
    return f"core::num::<impl {kind}>::to_le_bytes(t{i})"


def vector(i):
    return f"slice::<impl [u8]>::to_vec(t{i})"


def extract(paths):
    # Extract parameters, then check all paths with the SAME operands.
    def operand(fn, pat):
        values = {m[1] for trace in paths[fn] for instruction in trace
                  if (m := re.fullmatch(pat, instruction))}
        require(len(values) == 1, (fn, pat, values))
        return values.pop()

    symbol = operand("packable", r"t4=Eq\(t3, const (\d+)_u32\)")
    mask = operand("packable", r"t7=BitAnd\(t6, const (\d+)_u64\)")
    bit = operand("packable", r"t8=Eq\(t7, const (\d+)_u64\)")
    relative = chain("((*r).2: u32)", "Eq(t0, relative)")
    local = relative + chain("switchInt(t1)=otherwise", "((*r).1: u32)", f"Eq(t3, const {symbol}_u32)")
    check_tree(paths["packable"],
               relative + chain("switchInt(t1)=0", "const false", "return t3"),
               local + chain("switchInt(t4)=0", "const false", "return t6"),
               local + chain("switchInt(t4)=otherwise", "((*r).0: u64)",
                             f"BitAnd(t6, const {mask}_u64)", f"Eq(t7, const {bit}_u64)", "return t8"))
    check_tree(paths["retained"],
               chain("(p,)", "<impl Fn(u64) -> bool as Fn<(u64,)>>::call(gone, t0)", "Not(t1)",
                     "core::bool::<impl bool>::then_some::<u64>(t2, p)", "return t3"))
    check_tree(paths["edit.rewrite::{closure#0}"],
               chain("((*closure).0: &impl Fn(u64) -> bool)", "retained::<impl Fn(u64) -> bool>(p, t0)", "return t1"))
    option = "Option::<Route<'_>>::Some"
    check = chain("packable(r, relative)")
    lookup = check + chain("switchInt(t0)=otherwise", "((*r).0: u64)", "(t2,)",
                           "<impl Fn(u64) -> Option<u64> as Fn<(u64,)>>::call(map, t3)",
                           "<Option<u64> as Try>::branch(t4)", "discriminant(t5)")
    check_tree(paths["route"],
               check + chain("switchInt(t0)=0", "Route::<'_>::Unpacked(r)", option + "(t2)", "return t3"),
               lookup + chain("switchInt(t6)=0", "((t5 as Continue).0: u64)",
                              "Route::<'_>::Packed { at: t8, record: r }", option + "(t9)", "return t10"),
               lookup + chain("switchInt(t6)=1",
                              "<Option<Route<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)",
                              "return t8"),
               lookup + chain("switchInt(t6)=otherwise", "unreachable"))
    check_tree(paths["edit.push"],
               chain("discriminant(action)", "switchInt(t0)=0", "((action as Packed).0: u64)",
                     "((action as Packed).1: &Rela)", "((*t3).3: i64)", le(4, "i64"), cast(5), vector(6),
                     "Writes::put(queue, t2, t7)", "&mut ((*plan).0: Vec<u64>)", "((*t3).0: u64)",
                     "Vec::<u64>::push(t9, t10)", "return unit"),
               chain("discriminant(action)", "switchInt(t0)=1", "((action as Unpacked).0: &Rela)",
                     "&mut ((*plan).1: Vec<Rela>)", "Vec::<Rela>::push(t3, t2)", "return t4"),
               chain("discriminant(action)", "switchInt(t0)=otherwise", "unreachable"))

    # Ready::publish. Read both field projections, checked constants and
    # value sources from MIR in dispatch order.
    publication, stores, bounds = (), [], []
    for i in (0, 10):
        tag = operand("edit.publish", rf"t{i}=\(\(\(ready.2: edit::EditPlan\).2: Tags\).([01]): u64\)")
        n = operand("edit.publish", rf"t{i+1}=AddWithOverflow\(t{i}, const (\d+)_u64\)")
        field = operand("edit.publish", rf"t{i+5}=Area::(used|vaddr|offset)\(t{i+4}\)")
        publication += chain(f"(((ready.2: edit::EditPlan).2: Tags).{tag}: u64)",
                             f"AddWithOverflow(t{i}, const {n}_u64)", f"safe t{i+1}", f"(t{i+1}.0: u64)",
                             "(ready.0: Area)", f"Area::{field}(t{i+4})", le(i+5), cast(i+6), vector(i+7),
                             f"Writes::put(queue, t{i+3}, t{i+8})")
        address = ("addr" if tag == "0" else "size") + " + " + n
        source = dict(vaddr="a", used="data.length", offset="offset")[field]
        stores.append(f"⟨{address}, octets 8 {source}⟩")
        bounds.append(address + " < 2^64")
    check_tree(paths["edit.publish"],
               publication + chain("(ready.0: Area)", "Area::offset(t20)", "(ready.1: Vec<u8>)",
                                   "Writes::put(queue, t21, t22)", "((ready.2: edit::EditPlan).1: Vec<Rela>)",
                                   "(ready.0: Area)", "(t24, t25)", "drop(((ready.2: edit::EditPlan).0: Vec<u64>))",
                                   "return t26"))

    # Check both loop cuts. At the back edge the only live changes are
    # the advanced iterator and the single append to its destination.
    scale = operand("edit.finish", r"t5=MulWithOverflow\(t4, const (\d+)_usize\)")
    require(scale == "8", "capacity unit must equal the width of to_le_bytes")
    begin = chain("&mut (plan.0: Vec<u64>)", "<Vec<u64> as DerefMut>::deref_mut(t0)",
                  "Eight", "encode(t1, t2)", "Vec::<u64>::len(t3)", f"MulWithOverflow(t4, const {scale}_usize)",
                  "safe t5", "(t5.0: usize)", "Vec::<u8>::with_capacity(t7)",
                  "<Vec<u64> as IntoIterator>::into_iter(t3)", "<IntoIter<u64> as Iterator>::next(t9)",
                  "discriminant(t10)")
    full = begin + chain("switchInt(t11)=0", "drop(t9)", "Vec::<u8>::len(t8)", "t14 as u64 (IntToInt)",
                         "Area::with_used(area, t15)",
                         """Option::<Area>::ok_or::<&str>(t16, const "the packed relocations' room is full")""",
                         "<Result<Area, &str> as Try>::branch(t17)", "discriminant(t18)")
    check_tree(paths["edit.finish"],
               begin + chain("switchInt(t11)=1", "((t10 as Some).0: u64)", le(13), cast(14),
                             "Vec::<u8>::extend_from_slice(t8, t15)", "again t9"),
               begin + chain("switchInt(t11)=otherwise", "unreachable"),
               full + chain("switchInt(t19)=0", "((t18 as Continue).0: Area)",
                            "edit::Ready { area: t21, bytes: t8, plan: plan }",
                            "Result::<edit::Ready, String>::Ok(t22)", "return t23"),
               full + chain("switchInt(t19)=1", "((t18 as Break).0: std::result::Result<!, &str>)",
                            "<Result<edit::Ready, String> as FromResidual<Result<!, &str>>>::from_residual(t21)",
                            "drop(t8)", "drop(plan)", "return t22"),
               full + chain("switchInt(t19)=otherwise", "unreachable"))

    buf = "((*queue).1: Vec<(u64, Vec<u8>)>)"
    vec = "Vec::<(u64, Vec<u8>)>"
    result = "Result::<(Vec<Rela>, Area), String>::"
    plan = chain("(table.0: Vec<u64>)", "<Vec<u64> as IntoIterator>::into_iter(t0)", "Closure { gone: gone }",
                 "<IntoIter<u64> as Iterator>::filter_map::<u64, Closure>(t1, t2)",
                 "<FilterMap<IntoIter<u64>, Closure> as Iterator>::collect::<Vec<u64>>(t3)",
                 "Vec::<Rela>::new()", "(table.1: Tags)", "EditPlan { places: t4, other: t5, tags: t6 }",
                 "&" + buf, vec + "::len(t8)", "<&[Rela] as IntoIterator>::into_iter(input)",
                 "<std::slice::Iter<'_, Rela> as Iterator>::next(t10)", "discriminant(t11)")
    finish = plan + chain("switchInt(t12)=0", "EditPlan::finish(t7, area)", "discriminant(t14)")
    route = plan + chain("switchInt(t12)=1", "((t11 as Some).0: &Rela)",
                         "route::<impl Fn(u64) -> Option<u64>>(t14, relative, map)", "discriminant(t15)")
    rollback = chain("&mut " + buf, vec + "::truncate(t18, t9)")
    end = chain("drop(gone)", "drop(map)")
    check_tree(paths["edit.rewrite"],
               plan + chain("switchInt(t12)=otherwise", "unreachable"),
               route + chain("switchInt(t16)=otherwise", "unreachable"),
               route + chain("switchInt(t16)=1", "((t15 as Some).0: Route<'_>)",
                             "EditPlan::push(t7, t18, queue)", "again t10"),
               route + chain("switchInt(t16)=0") + rollback +
               chain('const "a packed relocation is outside the file"', "<&str as Into<String>>::into(t20)",
                     result + "Err(t21)", "drop(t7)") + end + ("return t22",),
               finish + chain("switchInt(t15)=otherwise", "unreachable"),
               finish + chain("switchInt(t15)=1", "((t14 as Err).0: std::string::String)") +
               rollback + (result + "Err(t17)",) + end + ("return t20",),
               finish + chain("switchInt(t15)=0", "((t14 as Ok).0: edit::Ready)",
                              "edit::Ready::publish(t17, queue)", result + "Ok(t18)") + end + ("return t19",))
    return symbol, mask, bit, scale, stores, bounds


def lower(source):
    symbol, mask, bit, scale, stores, bounds = extract(
        {name: paths(source, name, args) for name, args in FUNCTIONS.items()})
    return f"""import RelrFileHistory

-- Generated by relr_edit_mir.py. Record.relative represents comparison
-- of the source kind with the supplied relative kind.
namespace Relr.RustEdit.Mir
open History FileHistory Refinement Store

structure Stage where
  places : List Nat
  other : List Record
  writes : List Write

structure Result where
  status : Status
  writes : List Write
  remaining : Option (List Record)

def packable (r : Record) :=
  if r.relative then
    if r.symbol == {symbol} then (r.site &&& {mask}) == {bit} else false
  else false

def retained (gone : Nat → Bool) (p : Nat) : Option Nat :=
  if !gone p then some p else none

def route (locate : Nat → Option Nat) (r : Record) : Option (Option Nat) :=
  if packable r then (locate r.site).map some else some none

def push (s : Stage) (r : Record) : Option Nat → Stage
  | none => {{ s with other := s.other ++ [r] }}
  | some dest => {{ s with places := s.places ++ [r.site]
                          writes := s.writes ++ putAll [⟨dest, octets 8 (r.addend % 2^64)⟩] }}

def consume (locate : Nat → Option Nat) : List Record → Stage → Bool × Stage
  | [], s => (true, s)
  | r :: rest, s =>
    match route locate r with
    | none => (false, s)
    | some action => consume locate rest (push s r action)

def publish (addr size a offset : Nat) (data : List Nat) (s : Stage) : Option Result :=
  if {' ∧ '.join(bounds)} then
    some ⟨.published data.length, s.writes ++ putAll
      [{', '.join(stores)}, ⟨offset, data⟩], some s.other⟩
  else none

def finish (enc : List Nat → Option (List Nat)) (addr size a offset cap checkpoint : Nat)
    (s : Stage) : Option Result := do
  let words ← enc s.places
  if words.length * {scale} < 2^64 then
    let bytes := words.bind (octets 8)
    if bytes.length ≤ cap then publish addr size a offset bytes s
    else some ⟨.tooLarge, s.writes.take checkpoint, none⟩
  else none

def rewrite (enc : List Nat → Option (List Nat)) (addr size a offset cap : Nat)
    (old : List Nat) (gone : Nat → Bool) (rs : List Record)
    (locate : Nat → Option Nat) (prior : List Write) : Option Result :=
  let init := Stage.mk (old.filterMap (retained gone)) [] prior
  let (ok, s) := consume locate rs init
  if ok then finish enc addr size a offset cap prior.length s
  else some ⟨.unmapped, s.writes.take prior.length, none⟩

end Relr.RustEdit.Mir
"""


def controls(source, original):
    # Change one data dependency, guard, effect or edge at a time.
    # A supported variant must change the program, all others must fail closed.
    changes = [
        ("packable", "const 0_u32", "const 7_u32"),
        ("packable", "const 1_u64", "const 3_u64"),
        ("retained", "Not(move _4)", "move _4"),
        ("route", "0: bb8, otherwise: bb2", "0: bb2, otherwise: bb8"),
        ("route", "at: copy _11", "at: const 0_u64"),
        ("push", "to_le_bytes", "to_be_bytes"),
        ("push", "Vec::<Rela>::push", "Vec::<Rela>::insert"),
        ("publish", "const 8_u64", "const 0_u64"),
        ("publish", "Area::used", "Area::vaddr"),
        ("finish", "Eight", "Four"),
        ("finish", "const 8_usize", "const 4_usize"),
        ("finish", "to_le_bytes", "to_be_bytes"),
        ("finish", "goto -> bb7;", "goto -> bb11;"),
        ("rewrite", "EditPlan::push", "EditPlan::discard"),
        ("rewrite", "truncate(move _27, copy _18)", "truncate(move _27, const 0_usize)"),
        ("rewrite", "truncate(move _43, copy _18)", "truncate(move _43, const 0_usize)"),
    ]
    for function, old, new in changes:
        part = function if function in ("route", "retained", "packable") else f"::{function}"
        start = source.index(part + "(_1:")
        stop = source.index("\n}", start)
        code = source[start:stop]
        require(old in code, ("missing control", old))
        attempt = source[:start] + code.replace(old, new, 1) + source[stop:]
        try:
            candidate = lower(attempt)
        except (ValueError, KeyError):
            continue
        require(candidate != original, ("mutation not observed", function, old))
    print(f"Checked {len(changes)} edit MIR mutations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mir", required=True, type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source = args.mir.read_text()
    program = lower(source)
    dest = Path(__file__).with_name("RelrRustEditMir.lean")
    if args.check:
        require(program == dest.read_text(), "Edit program changed, regenerate it and recheck proofs")
        controls(source, program)
    else:
        dest.write_text(program)


if __name__ == "__main__":
    main()
