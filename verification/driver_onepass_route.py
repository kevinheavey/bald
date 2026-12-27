"""python3 verification/driver_onepass_route.py with pinned Lean on PATH.

Standalone proof_mir case like driver_drain_extract. Project normal MIR
successors, stopping at calls outside the slice. The catalog fingerprints
also pin erased instructions, closure captures, types and drops. Review
the operands and edges again before changing the pins. Trust Rust's
variant numbering, iterator/Option/Result primitives and normal returns
of unrelated work (formatting, allocation, etc.). No unwind semantics.
"""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from proof_mir import ROOT, check, emit_mir

HERE = Path(__file__).resolve().parent
NAME = "DriverOnepassRoute"


def body(text, pattern):
    found = [fn for fn in re.findall(r"^(?:fn |static ).*?^}", text, re.M | re.S)
             if re.search(pattern, fn.splitlines()[0])]
    check(len(found) == 1, pattern)
    return found[0]


def blocks(fn):
    pairs = re.findall(r"^    bb(\d+): \{\n(.*?)^    }", fn, re.M | re.S)
    code = {int(i): " ".join(c.split()) for i, c in pairs}
    check(len(code) == len(pairs), "duplicate block")
    return code


def target(c):
    n, = re.findall(r"(?:return: |goto -> |success: )bb(\d+)", c)
    return int(n)


def arm(c, tag):
    edges = dict(re.findall(r"(\d+|otherwise): bb(\d+)", c))
    return int(edges.get(str(tag), edges["otherwise"]))


def branch(c, cond, visit):
    yes, no = (visit(arm(c, i)) for i in (1, 0))
    return f"(if {cond} then {yes} else {no})"


def require(c, *parts):
    for part in parts:
        check(part in c, f"missing {part} in {c}")


def boolean(code, i):
    value, end = re.fullmatch(r"_0 = const (true|false); goto -> bb(\d+);", code[i]).groups()
    check(code[int(end)] == "return;", "predicate exit")
    return value


def loaded(f):
    view, length, member, origin = (f[key] for key in ("view", "length", "member", "origin"))
    for code in (view, length):
        require(code[0], "discriminant((*_1))", "switchInt(move _2)")
        for tag, name in enumerate(("Eager", "Lazy", "Dso")):
            c = code[arm(code[0], tag)]
            if code is view or tag != 2:
                require(c, f"((*_1) as {name}).0:")
    eager = view[arm(view[0], 0)]
    require(eager, "_9 = no_retag copy (*_3)", "::Object(copy _9)")
    require(view[arm(view[0], 1)], "::member(copy _8)")
    require(member[2], "::Summary {", "return;")
    lazy, = re.findall(r"lazy: const (true|false)", member[2])
    require(length[arm(length[0], 0)], "((*_7).7: bald_input_origin::Origin)", "::archive_name_len(move _4)")
    require(length[arm(length[0], 1)], "((*_6).3: u32)")
    require(length[arm(length[0], 2)], "const 0_u32")
    require(origin[0], "_2 = copy (_1.0: u32)", "return;")
    mask, = re.findall(r"BitAnd\(move _2, const (\d+)_u32\)", origin[0])
    return f"""
def extractionView : LoadedFile A → ExtractionView A
  | .eager o => .object o
  | .member .. => .summary {lazy}
  | .dso _ => .dso

def archiveNameLen (word : A → UInt32) : LoadedFile A → UInt32
  | .eager o => word o &&& {mask}
  | .member _ _ n => n
  | .dso _ => 0
"""


def predicates(f):
    lazy, regular = f["lazy"], f["regular"]
    require(lazy[0], "::extraction_view(copy _2)")
    disc = lazy[target(lazy[0])]
    require(disc, "discriminant(_3)")
    summary = lazy[arm(disc, 1)]
    require(summary, "switchInt(copy ((_3 as Summary).4: bool))")
    value = branch(summary, "flag", lambda i: boolean(lazy, i))
    require(regular[0], "::archive_name_len(copy _2)")
    test = regular[target(regular[0])]
    require(test, "Eq(move _4, const 0_u32)")
    obj = regular[arm(test, 1)]
    require(obj, "::extraction_view(copy _2)")
    kind = regular[target(obj)]
    require(kind, "discriminant(_5)")
    return f"""
def isLazy (file : LoadedFile A) : Bool :=
  match extractionView file with
  | .object _ => {boolean(lazy, arm(disc, 0))}
  | .summary flag => {value}
  | .dso => {boolean(lazy, arm(disc, 2))}

def regular (word : A → UInt32) (file : LoadedFile A) : Bool :=
  if archiveNameLen word file = 0 then
    match extractionView file with
    | .object _ => {boolean(regular, arm(kind, 0))}
    | .summary _ => {boolean(regular, arm(kind, 1))}
    | .dso => {boolean(regular, arm(kind, 2))}
  else {boolean(regular, arm(test, 0))}
"""


def guards(f):
    plan, select = f["plan"], f["select"]
    require(plan[0], "::iter(copy _3)")
    all_ = plan[target(plan[0])]
    require(all_, "_6 = &mut _7", ">::all::<", "(move _6, const ZeroSized:")
    guard = plan[target(all_)]
    require(guard, "switchInt(move _5)")

    def reuse(i):
        if "Session::open_derived" in plan[i]:
            return "true"
        require(plan[i], "_0 = Option::<Plan>::None")
        check(plan[target(plan[i])] == "return;", "plan exit")
        return "false"

    def walk(i, scanned=False):
        c = select[i]
        if "::iter(copy _3)" in c:
            any_ = select[target(c)]
            require(any_, "_8 = &mut _9", ">::any::<", "(move _8, const ZeroSized:")
            test = select[target(any_)]
            require(test, "switchInt(move _7)")
            return branch(test, "files.any isLazy", lambda n: walk(n, True))
        if "eligible::" in c:
            require(c, "(copy _1, copy _3, copy _4)")
            return ".eligible"
        require(c, "_0 = Option::<Selection>::None")
        check(select[target(c)] == "return;", "select exit")
        return ".scanned" if scanned else ".skipped"

    require(select[0], "switchInt(copy _6)")
    return f"""
def opensSession (word : A → UInt32) (files : List (LoadedFile A)) : Bool :=
  {branch(guard, "files.all (regular word)", reuse)}

def select (files : List (LoadedFile A)) (simple : Bool) : Select :=
  {branch(select[0], "simple", walk)}
"""


def pipelines(f):
    units, pipes = f["bytes"], f["pipes"]
    require(units[0], "discriminant((*_1))")

    def size(tag):
        c = units[arm(units[0], tag)]
        check(units[target(c)] == "return;", "size exit")
        if "PtrMetadata" in c:
            require(c, "as Lazy).0:", "((*_4).6: &[u8])", "_0 = PtrMetadata(copy _5)")
            return "n"
        n, = re.findall(r"_0 = const (\d+)_usize", c)
        return n

    start = pipes[target(pipes[0])] if "assert(" in pipes[0] else pipes[0]
    scale, shift = re.search(r"Shl\(const (\d+)_usize, const (\d+)_i32\)", start).groups()
    check(int(shift) < 64, "shift")
    require(start, "Ge(copy _2, move _6)", "then::<PreParsed", "move _5, move _")
    # Only follow PreParsed::None. Both subsequent bool::then calls
    # short-circuit before reading the flags or invoking their closures.
    c = pipes[target(start)]
    for name in ("MergePipeline", "GcPipeline"):
        require(c, " = &_4;", "Option::<PreParsed<'_>>::is_some")
        skip = pipes[arm(pipes[target(c)], 0)]
        reg, = re.findall(r"(_\d+) = const false;", skip)
        then = pipes[target(skip)]
        require(then, f"then::<{name}", f"(move {reg},")
        c = pipes[target(then)]
    if start == pipes[0]:
        require(c, "_25 = move _4; _26 = move _9; _0 = (move _25, move _26, copy _17); return;")
    else:
        require(c, "_27 = move _4; _28 = move _11; _0 = (move _27, move _28, copy _19); return;")
    return f"""
def lazyBytes : LoadedFile A → Nat
  | .eager _ => {size(0)}
  | .member _ n _ => {size(1)}
  | .dso _ => {size(2)}

def startsPre (files : List (LoadedFile A)) : Bool :=
  decide ({scale} * 2^{shift} ≤ (files.map lazyBytes).sum)
"""


def selector(f):
    s, wrapper = f["selector"], f["wrapper"]
    require(s[0], "((*_1).0:", "_4 = <Vec<Name> as Deref>::deref(copy _34)")
    require(s[1], "undefined: copy _4", "((*_1).12:", "is_some(copy _46)")
    require(s[5], "((*_1).14:", "then_some::<", "(move _6, copy _8)")
    require(s[6], "((*_1).15:", "is_none(move _11)")
    require(s[8], "((*_1).16:", "is_none(copy _50)")
    require(s[10], "((*_1).17:", "((*_1).18:", "_13 = &_3", "((*_1).19:", "as_ref(copy _54)")
    require(s[11], "_14 = (move _15, copy _5); _16 = copy _9;",
            "bald_resolve_extract_onepass::select::<'_, U>(copy _2, copy _52, copy _53, copy _13, move _14, move _16)")
    disc = s[target(s[11])]
    require(disc, "discriminant(_12)")
    require(s[arm(disc, 1)], "as Some", "::Ok(copy _18)")
    none = s[arm(disc, 0)]
    require(none, "((*_1).20:", "((*_1).17:", "((*_1).18:", "((*_1).19:", "as_ref(copy _58)")
    take = s[target(none)]
    require(take, "((*_1).15:", "_25 = Option::<", "::take(copy _59)")
    call = s[target(take)]
    require(call, "((*_1).16:", ">>::call(copy _55, move _22)")
    args = {"_2": "par", "_23": "storage", "_57": "files", "_3": "roots", "_24": "pre",
            "_5": "hook", "_25": "why", "_26": "globs"}
    actual = re.findall(r"(?:move|copy) (_\d+)", call.split("_22 = (")[1].split(");")[0])
    check(len(actual) == 8, "selector arity")
    require(wrapper[0], "_9 = Option::<&mut Option<DemandCatalog>>::None",
            "_0 = select_live_inputs::<'_, '_, LoadedFile<'_>>")
    check(wrapper[target(wrapper[0])] == "return;", "engine wrapper")
    registers = [args[r] for r in actual] + ["none"]
    operands = re.findall(r"(?:move|copy) _(\d+)", wrapper[0])
    check(len(operands) == 9, "engine arity")
    passed = ", ".join(registers[int(i)-1] for i in operands)
    check([target(s[i]) for i in (0, 1, 3, 4, 5, 6, 8, 9, 10)] == [1, 2, 5, 5, 6, 7, 10, 10, 11], "joins")
    require(s[4], "((*_1).13:", "is_some(copy _47)")
    require(s[3], "_6 = const true;")
    require(s[9], "_9 = const false;")
    hook = branch(s[2], "merge", {3: "true", 4: "gc"}.__getitem__)
    simple = branch(s[7], "why.isNone", {8: "globs.isNone", 9: "false"}.__getitem__)
    return f"""
def selector (par storage : A) (files : List (LoadedFile A)) (roots : Roots A)
    (pre : Option A) (merge gc : Bool) (analyze : A) (why : Option A) (globs : Globs) : Route A :=
  let hook := if {hook} then some analyze else none
  let simple := {simple}
  let step := select files simple
  match step with
  | .eligible => .onepass
  | .skipped | .scanned => .engine simple step ⟨{passed}⟩ none
"""


def consume(f):
    s, c, initial = f["selector"], f["check"], f["initial"]
    require(initial[0], "_1 = Option::<Vec<bool>>::None;", "_0 = bald_par::Mutex::<Option<Vec<bool>>>::new(move _1)")
    require(initial[target(initial[0])], "return;")
    require(c[0], "Option::<Vec<bool>>::take}>(move _4, Option::<Vec<bool>>::take)")
    disc = c[target(c[0])]
    require(disc, "discriminant(_3)")
    check(c[arm(disc, 0)] == "return;", "empty plan")
    compare = c[arm(disc, 1)]
    require(compare, "as Some", "_7 = &_2; _8 = &_1;", "PartialEq<&[bool]>>::eq(move _7, move _8)")
    test = c[target(compare)]
    require(test, "switchInt(move _6)")

    def outcome(i):
        while c[i] != "return;":
            if "panic_fmt" in c[i]:
                return "false"
            i = target(c[i])
        return "true"

    require(s[17], "as Try>::branch(move _21)")
    disc = s[target(s[17])]
    require(disc, "discriminant(_20)")
    err, ok = s[arm(disc, 1)], s[arm(disc, 0)]
    require(err, "((_20 as Break).0:", "::from_residual(copy _28)")
    require(ok, "((_20 as Continue).0:", "_19 = move _29; _32 = &(_19.3:", "deref(copy _32)")
    call = s[target(ok)]
    require(call, "check_plan(copy _31)")
    done = s[target(call)]
    require(done, "_33 = move _19;", "::Ok(move _33)")
    check(s[target(done)] == s[target(err)] == "return;", "selector return")
    return f"""
def initial : Option (List Bool) := none

def checkPlan (planned : Option (List Bool)) (live : List Bool) : Bool :=
  match planned with
  | none => true
  | some v => {branch(test, "v == live", outcome)}

/-- Outer none is the assertion failure. Only success takes the mutex slot. -/
def consume {{E S : Type}} (live : S → List Bool) (planned : Option (List Bool))
    (result : Except E S) : Option (Except E S × Option (List Bool)) :=
  match result with
  | .error e => some (.error e, planned)
  | .ok s => if checkPlan planned (live s) then some (.ok s, none) else none
"""


def no_patterns(f):
    driver, inputs, read, catalog, expand = (f[k] for k in ("driver", "inputs", "read", "catalog", "expand"))
    for code, name in ((driver, "bald_resolve_extract_globs::expand_inputs"), (inputs, "expand_inputs_at_read")):
        require(code[0], "_0 = " + name, "(copy _1, copy _2, copy _3, copy _4, copy _5")
        check(code[target(code[0])] == "return;", name)
    require(read[0], "_7 = catalog_inputs::<'_, T>(copy _2, copy _3, copy _4, copy _5)")
    test = read[target(read[0])]
    require(test, "switchInt(copy _2)")
    done = read[arm(test, 0)]
    require(done, "_0 = move _7;")
    check(read[target(done)] == "return;", "GNU read order")
    require(catalog[0], "::iter(copy _4)")
    require(catalog[target(catalog[0])], ">::filter_map::<")
    call = catalog[target(catalog[target(catalog[0])])]
    require(call, "_5 = expand::", "(copy _1, copy _2, copy _3, move _6)")
    test = catalog[target(call)]
    require(test, "switchInt(copy _1)")
    check(catalog[arm(test, 0)] == "_0 = move _5; return;", "GNU catalog")
    require(expand[0], "_5 = slice::<", ">::to_vec(copy _2)")
    empty = expand[target(expand[0])]
    require(empty, "::is_empty(copy _3)")
    done = expand[arm(expand[target(empty)], 1)]
    require(done, "_0 = move _5;", "drop(_4)")
    check(expand[target(done)] == "return;", "empty glob expansion")


def reports(p):
    require(p[33], "ExtractionReports<'_>).0:", "is_some(move _82)")
    require(p[35], "ExtractionReports<'_>).4:")
    require(p[36], "ExtractionReports<'_>).7:")
    require(p[37], "_80 = const true;")
    require(p[38], "ExtractionReports<'_>).10:", "is_some(move _85)")

    def visit(i):
        if i in (37, 38):
            return {37: "true", 38: "o.backrefs.isSome"}[i]
        return branch(p[i], {34: "o.whyExtract.isSome", 35: "o.linkMap", 36: "o.reportLld"}[i], visit)

    return visit(target(p[33]))


# Fields of PreparationOptions.roots and extract_types::Roots in declaration order.
SOURCE = ("excludedLibraries expressions undefined definitions patterns extractOnly wrap lto "
          "ldLld crossRefFrontiers recordLoadOrder keepCommons skipBackward skipBackwardFromDsos").split()
FIELDS = ("excluded_libraries expressions undefined definitions forced wrap lto ld_lld "
          "record_load_order keep_commons skip_backward skip_backward_from_dsos").split()


def roots(p, s, capture):
    # Chase the initial struct's operands back to _5.5, then the
    # closure environment back to those operands. The promoted empty
    # undefined slice is replaced by the dereference of the new Vec.
    local = {reg: "o." + SOURCE[int(index)] for reg, index in re.findall(
        r"(_\d+) = (?:no_retag )?copy \(\(_5\.5: Roots<'_>\)\.(\d+):", p[48])}
    init = dict(re.findall(r"(\w+): (?:copy|move) (_\d+)", p[48].split("_103 = ")[1]))
    env = {reg: FIELDS[int(index)] for reg, index in re.findall(r"(_\d+) = &\(_103\.(\d+):", capture)}
    slots = re.findall(r"(\w+): (?:copy|move) (_\d+)",
                       "roots:" + capture.split("} { roots:")[1])
    check([name for name, _ in slots[12:]] == ["merge_pipeline", "gc_pipeline", "analyze", "why",
          "globs", "storage", "units", "pre", "select_live"], "selector captures")
    values = {"_4": "names"}
    for reg, index in re.findall(r"(_\d+) = no_retag copy \(\(\*_1\)\.(\d+):", s[1]):
        if int(index) < 12:
            field = env[slots[int(index)][1]]
            values[reg] = local[init[field]]
    final = dict(re.findall(r"(\w+): copy (?:\(\*)?(_\d+)", s[1].split("_3 = ")[1]))
    return ", ".join(values[final[key]] for key in FIELDS)


CASES = {
    "resolve-extract-types": {"view": r"::extraction_view\(_1: &LoadedFile",
                              "length": r"::archive_name_len\(_1: &LoadedFile",
                              "member": r"::member\(_1: &MemberUnit"},
    "input-origin": {"origin": r"::archive_name_len\(_1: Origin"},
    "resolve-extract-onepass": {"select": r"^fn select\(", "lazy": r"^fn select::\{closure#0\}",
                                "initial": "^static PLANNED:", "check": r"^fn check_plan\("},
    "elf-archive-reuse": {"plan": r"::open\(", "regular": r"::open::\{closure#0\}\("},
    "elf-archive-prepare": {"prepare": r"^fn prepare_population\(", "adapter": r"^fn prepare_loaded\(",
                            "selector": r"^fn prepare_population::\{closure#3\}\(",
                            "pipes": r"^fn parse_pipelines\(", "bytes": r"::lazy_bytes\(_1: &LoadedFile"},
    "resolve-extract": {"wrapper": r"^fn select_live_pipelined_globs\("},
    "elf-driver-inputs": {"driver": r"^fn expand_undefined_globs\("},
    "resolve-extract-globs": {k: "^fn " + v + r"\(" for k, v in
                              (("inputs", "expand_inputs"), ("read", "expand_inputs_at_read"),
                               ("catalog", "catalog_inputs"), ("expand", "expand"))},
}


def extract(mir):
    parts = {name: body(mir[pkg], pat) for pkg, items in CASES.items() for name, pat in items.items()}
    for outer, inner in (("plan", "regular"), ("select", "lazy"), ("prepare", "selector")):
        location, = re.findall(r"\{closure@[^}]+}", parts[inner].splitlines()[0])
        require(parts[outer], location)
    alloc, = re.findall(r"const \{(alloc\d+): &bald_par::Mutex", parts["check"])
    require(mir["resolve-extract-onepass"], f"{alloc} (static: PLANNED,")
    digest = hashlib.sha256("\n".join(parts.values()).encode()).hexdigest()
    return digest, {name: blocks(fn) for name, fn in parts.items()}


def population(f):
    p, outer = f["prepare"], f["adapter"]
    require(outer[0], "prepare_population::<'_, LoadedFile<'_>",
            "(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6, copy _7, select_live_pipelined_globs,")
    require(p[0], "_14 = &_7; _13 = Vec::<U>::as_slice(move _14)")
    require(p[1], "::iter(copy _13)")
    require(p[2], "::map::<usize", "(move _17, <U as ArchiveUnit<'_>>::lazy_bytes)")
    require(p[3], "_15 = ", "::sum::<usize>(move _16)")
    require(p[4], "parse_pipelines::<'_>(move _22, copy _15, move _23)")
    require(p[5], "_18 = move (_21.0:", "_19 = move (_21.1:", "_20 = move (_21.2:")
    # All normal paths through policy formatting rejoin at want_why.
    def joins(i, stop, seen=()):
        if i == stop:
            return
        check(i not in seen, "policy loop")
        c = p[i]
        for j in ({arm(c, 0), arm(c, 1)} if "switchInt" in c else {target(c)}):
            joins(j, stop, (*seen, i))

    joins(0, 33)
    joins(33, 41)
    require(p[43], "Plan::open::<'_, U>(copy _1, move _91, copy _13, copy _92)")
    require(p[44], "&_90;", "::as_ref(move _96)")
    require(p[45], "_94 = ", "::and_then::<", "(move _95, move _97)")
    require(p[46], "_98 = Vec::<WhyExtract<'_>>::new()")
    require(p[47], "_101 = copy _80; _102 = &mut _98;", "::then_some::<", "(move _101, move _102)")
    check(all(target(p[i]) == i + 1 for i in range(41, 48)), "plan to root options")

    # GNU arm, no undefined-glob patterns. Validate the callee all the
    # way to to_vec and both extend_from_slice operations.
    no_patterns(f)
    require(p[48], "_114 = copy ((_5.5: Roots<'_>).8: bool); switchInt(move _114)")
    expand = p[arm(p[48], 0)]
    require(expand, "expand_undefined_globs::<'_, U>(copy _1, move _116,", "copy _13)")
    test = p[target(p[target(expand)])]
    require(test, "Roots<'_>).8: bool)")
    deref = p[arm(test, 0)]
    require(deref, "&_113;", "deref(copy _120)")
    assign = p[target(deref)]
    require(assign, "_117 = copy _119")
    capacity = p[target(p[target(assign)])]
    require(capacity, "Roots<'_>).5:", "PtrMetadata", "Add")
    alloc = capacity if "with_capacity" in capacity else p[target(capacity)]
    require(alloc, "_121 = Vec::<Name>::with_capacity")
    first = p[target(alloc)]
    second = p[target(first)]
    require(first, "&mut _121;", "copy _117;", "extend_from_slice")
    require(second, "&mut _121;", "Roots<'_>).5:", "extend_from_slice")
    glob_test = p[target(second)]
    require(glob_test, "Roots<'_>).8: bool)")
    skipped = p[arm(glob_test, 0)]
    require(skipped, "const false;")
    then = p[target(p[target(skipped)])]
    require(then, "::then_some::<(&[String], usize)>")
    opt = p[target(then)]
    require(opt, "::is_some")
    capture = p[arm(p[target(opt)], 0)]
    require(capture, "= &_121;", "= &_19;", "= &_20;", "= &mut _100;",
            "= &_2;", "units: copy _13", "= &_18;", "= &_8;", "discriminant(_94)")
    # Plan::open returned None, so Option::and_then never loads.
    fresh = p[arm(capture, 0)]
    require(fresh, "&_20;", "Option::<GcPipeline<'_>>::as_ref")
    direct = p[arm(p[target(fresh)], 0)]
    offset = int(alloc == capacity)
    require(direct, f"_{200-offset} = &mut _{152-offset}; _{201-offset} = (copy _1,);",
            f"FnMut<(&Par,)>>::call_mut(move _{200-offset}, move _{201-offset})")
    tried = p[target(direct)]
    require(tried, f"as Try>::branch(move _{199-offset})")
    result = p[target(tried)]
    require(p[arm(result, 0)], "as Continue", f"_{173-offset} = move _{204-offset};")
    require(p[arm(result, 1)], "as Break", "::from_residual")
    fields = roots(p, f["selector"], capture)
    return f"""
def wantWhy (o : Options A) : Bool :=
  {reports(p)}

/-- Normal path projection for GNU with no glob patterns. Stop before
any session or preparse work. records denotes the fresh report vector. -/
def prepareLoaded (word : A → UInt32) (par storage records analyze : A)
    (o : Options A) (files : List (LoadedFile A)) : Route A :=
  if o.ldLld || !o.patterns.isEmpty then .outside
  else if startsPre files then .pipeline
  else if opensSession word files then .session
  else
    let names := o.undefined ++ o.extractOnly
    let roots : Roots A := ⟨{fields}⟩
    let why := if wantWhy o then some records else none
    selector par storage files roots none false false analyze why none
"""


def translate(f):
    return ("import DriverOnepassRouteOps\nnamespace DriverOnepassRoute\nvariable {A : Type}\n" +
            "".join(step(f) for step in (loaded, predicates, guards, pipelines, selector, consume, population)) +
            "\nend DriverOnepassRoute\n")


def verify(work, catalog, source, reject=None):
    for module in catalog["modules"]:
        path = work / f"{module}.lean"
        if module == NAME + "Mir":
            path.write_text(source)
        elif reject and module == NAME + "Ops":
            continue
        else:
            shutil.copyfile(HERE / "aeneas" / path.name, path)
        run = subprocess.run(["lean", "-DwarningAsError=true", "-o", f"{module}.olean", path.name],
                             cwd=work, env=dict(os.environ, LEAN_PATH=str(work)),
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject and module == NAME:
            lines = path.read_text().splitlines()
            start, = [i for i, line in enumerate(lines, 1) if line.startswith(f"theorem {reject} ")]
            end = lines.index("", start) + 1
            errors = re.findall(rf"^{path.name}:(\d+):\d+: error", run.stdout, re.M)
            check(run.returncode == 1 and any(start <= int(i) < end for i in errors), run.stdout)
            print("rejected MIR change at", reject, flush=True)
            return
        print(run.stdout, end="", flush=True)
        run.check_returncode()
    audits = re.findall(r"'DriverOnepassRoute\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",
                        run.stdout)
    check([name for name, _ in audits] == catalog["audit"], "missing audit")
    for name, axioms in audits:
        check(not axioms or set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name)


def controls(work, catalog, f):
    # Exercise the translation after checking drift. These are MIR
    # faults, not assertions about the type correctness of altered Rust.
    for key, i, before, after, proof in [
        ("lazy", 2, "const false", "const true", "eager"),
        ("select", 3, "0: bb5", "0: bb4", "bypass"),
        ("plan", 2, "otherwise: bb3", "otherwise: bb4", "noReuse"),
        ("selector", 16, "move _24, copy _5", "copy _5, move _24", "operands"),
        ("prepare", 48, ".2: &[bald_script_name::Name]", ".5: &[bald_script_name::Name]", "routed"),
        ("check", 3, "0: bb5", "0: bb4", "controls"),
    ]:
        old = f[key][i]
        check(old.count(before) == 1, before)
        changed = f | {key: f[key] | {i: old.replace(before, after)}}
        verify(work, catalog, translate(changed), proof)
    for key, i, before, after in [
        ("adapter", 0, ", select_live_pipelined_globs,", ", select_live_raw_pipelined,"),
        ("selector", 15, "::take(copy _59)", "::as_ref(copy _59)"),
        ("selector", 20, "_19.3:", "_19.2:"),
        ("wrapper", 0, ">>::None", ">>::Some"),
    ]:
        old = f[key][i]
        check(old.count(before) == 1, before)
        try:
            translate(f | {key: f[key] | {i: old.replace(before, after)}})
        except ValueError:
            print("rejected operand", before, flush=True)
        else:
            raise ValueError("accepted " + after)


def main():
    catalog = tomllib.loads(Path(__file__).with_suffix(".toml").read_text())["prepare_loaded"]
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    os.environ.pop("BALD_MIR_DIR", None)
    os.environ["RUSTUP_TOOLCHAIN"] = catalog["toolchain"]
    subprocess.run(["rustc", "--version"], check=True)
    for mode in ("true", "false"):
        print("overflow checks and debug assertions:", mode, flush=True)
        os.environ.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0",
                          CARGO_PROFILE_DEV_OVERFLOW_CHECKS=mode, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=mode)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            mir = {}
            for package in CASES:
                path = work / f"{package}.mir"
                emit_mir("bald-" + package, path)
                mir[package] = path.read_text()
            digest, f = extract(mir)
            check(digest == catalog[mode], f"MIR drift in {mode}: {digest}")
            verify(work, catalog, translate(f))
            controls(work, catalog, f)


if __name__ == "__main__":
    main()
