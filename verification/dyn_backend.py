"""Translate dynamic input relocation decision paths from normal dev MIR."""
import argparse
from collections import defaultdict
from copy import deepcopy
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from lean_replay import lean_command
from relr_encode_mir import ROOT, check, functions

HERE = Path(__file__).resolve().parent
DEST = HERE / "DynBackendMir.lean"
ARCH = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text().split("pub enum Arch {")[1].split("}")[0]
ARCHES = re.findall(r"^    (\w+),", ARCH, re.M)
check(len(ARCHES) == 21, "Arch discriminants")
FAMILIES = "is_ppc64 is_sh4 is_arm is_aarch64 is_loongarch is_riscv".split()
SPECS = {
    "elf-types": " ".join(FAMILIES),
    "elf-sparc64": "r_type",
    "elf-ppc64": "absolute34 absolute_field",
    "reloc-scan": "loader_type_word module_tls_word tp_word nopie_weak_words",
    "elf-arch-dynamic": "typed_relative_site",
    "reloc": ("size_site loader_type_site got_address_site relr_word_site unaligned_dynamic_word "
              "relr_packable relr_input_alignment relr_input_packable relative_record "
              "base_relative_site irelative_site symbolic_word_gidx"),
    "got-types": "own_module_dynamic",
    "output-dyn-relocs": ("symbolic_type unaligned_type pie_file_relocations non_pie_file_symbolic "
                          "write_dynamic_impl write_imports_and_ifuncs write_ifunc_records"),
    "output-dyn-records": "write_impl",
}
PINS = {'absolute34': '1f67d232e72138ee7208d1ea',
 'absolute_field': 'fdbab9b4b5c8f89b2aa75256',
 'base_relative_site': 'e3f7f9d6cce9c1a158cb2acb',
 'got_address_site': '0d2a2cb638c0a4a1ea9b1fe3',
 'irelative_site': '02040f33e960c508011e640a',
 'is_aarch64': '36322b9bfca08937996d28b7',
 'is_arm': '48ab46d6cd795c460fcbe5c5',
 'is_loongarch': '644f5c0ccb7647cc301c9d58',
 'is_ppc64': '806ff135698a34e689aa2c91',
 'is_riscv': '2bba2ff5b19ff669f2b1ac7c',
 'is_sh4': '9f4cd0bd4e5f96be47c30d60',
 'loader_type_site': 'e1393c6cc50c226deb9fe8eb',
 'loader_type_word': 'f9aeb194d40628c8e989662b',
 'module_tls_word': '83c02f976df6d4c3e5570165',
 'non_pie_file_symbolic': '1b1a49e47a683c827d5da283',
 'nopie_weak_words': 'bb8a3e56a2e0f4cf5f581d3d',
 'own_module_dynamic': 'cfc744a9f94f22281e504f3c',
 'pie_file_relocations': '9127fbfe8e2ced6d7ec96373',
 'r_type': '2c2e1769319825aae00568d0',
 'relative_record': '11c4984469424d1692cb160a',
 'relr_input_alignment': '4f2c4d07b0534ee4d684a2ff',
 'relr_input_packable': 'e3d5465ea96de8928e1a4586',
 'relr_packable': '19767fa4f6b705ee6b93860f',
 'relr_word_site': 'd2a650adaa67610b2d143dad',
 'size_site': 'd23b666c361cd83ef90388b3',
 'symbolic_type': '890db1f6ebf6fa17ca5b1243',
 'symbolic_word_gidx': '883f2b97ac0e9a8da823ec8b',
 'tp_word': '9c3051502a886211a06bca84',
 'typed_relative_site': '6d8993ac7f6cc9bc59fbd4bb',
 'unaligned_dynamic_word': 'd722186e5a4ae61dcd113ac5',
 'unaligned_type': 'b5c48b7d277ab278a758c6d4',
 'write_dynamic_impl': '820799c2c8aea193adc24e78',
 'write_ifunc_records': '34921b4f905b689e16757be8',
 'write_impl': 'ba8e06480c70a860417a02eb',
 'write_imports_and_ifuncs': 'ab1e344da97a3216407f8060'}

def digest(g):
    return hashlib.sha256(repr(g).encode()).hexdigest()[:24]


def load(root, build):
    gs, promoted = {}, {}
    for crate, methods in SPECS.items():
        path = root / (crate + ".mir")
        if build:
            subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-"+crate,
                            "--", "--emit=mir="+str(path)], cwd=ROOT, check=True)
        src = path.read_text()
        for name in methods.split():
            body = re.search(r"^fn (?:<impl at [^\n]*>::)?" + name + r"\(.*?^\}", src, re.M|re.S)
            check(body is not None, name)
            gs[name], = functions(body[0]).values()
        for name, val in re.findall(r"^const (\w+::promoted\[\d+\]): &Arch = \{[^}]*?_1 = (?:bald_elf_types::Arch::)?(\w+);",src,re.M):
            check(val in ARCHES, val)
            promoted[name] = val
    return gs, promoted


def const(expr):
    crate, key = expr.split("::")
    s = (ROOT / "crates" / crate.replace("_","-") / "src/lib.rs").read_text()
    return re.search(r"\b"+key+r"(?:: u32)? = (\d+)\b",s)[1]


def choose(term, yes, no):
    if term == "true" or yes == no:
        return yes
    if term == "false":
        return no
    if yes == "true" and no == "false":
        return term
    if yes == "false" and no == "true":
        return "(!"+term+")"
    if yes == "true":
        return f"({term} || {no})"
    if no == "false":
        return f"({term} && {yes})"
    return f"(if {term} then {yes} else {no})"


def subset(x, values):
    if x == "a":
        values = ["."+ARCHES[int(i)] for i in values]
    if len(values) == 1:
        return f"({x} == {values[0]})"
    return f"([{','.join(values)}].contains {x})"


def scalar(graph, promoted, name, args):
    """Follow each outgoing label. Locals on different branches do not alias."""
    def eval_expr(s, reg):
        if m := re.fullmatch(r"(?:copy |move |&|discriminant\()(_\d+)\)?", s):
            return reg[m[1]]
        if s.startswith("const "):
            v = s[6:]
            if v in promoted:
                return "."+promoted[v]
            return const(v) if "::" in v else v.split("_")[0]
        if m := re.fullmatch(r"(.+)\((.*)\)",s):
            fn = m[1].split("::")[-1]
            operands = [eval_expr(x,reg) for x in m[2].split(", ")]
            ops = {"Eq":"==","Ne":"!=","eq":"==","ne":"!=","BitAnd":"&&&","BitOr":"|||"}
            if fn in ops:
                x,y = operands
                return f"({x} {ops[fn]} {y})"
            if fn in ("Le","Ge"):
                x,y = operands if fn == "Le" else operands[::-1]
                return f"(decide ({x} ≤ {y}))"
            if fn == "Not":
                return f"(!{operands[0]})"
            if fn == "is_multiple_of":
                return f"({operands[0]} % {operands[1]} == 0)"
            if fn in ("word_size","r_abs64"):
                return "((layout a).t."+("width" if fn == "word_size" else "absolute")+")"
            check(fn in SPEC_ARGS, fn)
            return f"({fn} {' '.join(operands)})"
        raise ValueError(s)

    def step(pc, loc, depth=0):
        check(depth <= len(graph), f"cycle in {name}")
        loc = loc.copy()
        for ins in graph[pc]:
            if ins == "return":
                return loc["_0"]
            if ins.startswith("goto ->"):
                return step(int(ins.split("bb")[-1]), loc, depth+1)
            if m := re.fullmatch(r"switchInt\((.*)\) -> \[(.*)\]",ins):
                val = eval_expr(m[1],loc)
                groups = defaultdict(list)
                for k,v in re.findall(r"(\w+): bb(\d+)",m[2]):
                    groups[int(v)].append(k)
                other, = (n for n in groups if "otherwise" in groups[n])
                if "0" in m[2] and len(groups) == 2 and ["0"] in groups.values():
                    zero, = (n for n in groups if n != other)
                    return choose(val,step(other,loc,depth+1),step(zero,loc,depth+1))
                if graph[other] == ["unreachable"]:
                    check(val == "a" and sum(map(len,groups.values())) == 22, "nonexhaustive arch")
                    del groups[other]
                    other = max(groups,key=lambda n:len(groups[n]))
                del groups[other]
                result = step(other,loc,depth+1)
                for n,keys in reversed(list(groups.items())):
                    result = choose(subset(val,keys),step(n,loc,depth+1),result)
                return result
            lhs,rhs = ins.split(" = ",1)
            part = rhs.split(" -> [return: bb")
            loc[lhs] = eval_expr(part[0],loc)
            if len(part)>1:
                return step(int(part[1].split(",")[0]),loc,depth+1)
        raise ValueError(graph[pc])
    return step(0,{"_"+str(i+1):x for i,x in enumerate(args.split())})


SPEC_ARGS = {
    **{n:"a" for n in FAMILIES},
    "r_type":"k","absolute34":"k","absolute_field":"k",
    "size_site":"a k","loader_type_word":"a k","loader_type_site":"a k",
    "got_address_site":"a k","module_tls_word":"a k","tp_word":"a k",
    "typed_relative_site":"a lld k","relr_word_site":"a k",
    "unaligned_dynamic_word":"a lld p","symbolic_type":"a k",
    "unaligned_type":"a lld p k","nopie_weak_words":"a lld",
    "own_module_dynamic":"a lld shared pie",
    "relr_packable":"align p _word",
}
HEADER = """-- Generated by dyn_backend.py from Bald's architecture and site predicates.
import DynOrderInput

namespace Relr.Dynamic.Backend
open Wire

namespace Mir
"""


def generate(gs, pro):
    parts = [HEADER]
    for name,args in SPEC_ARGS.items():
        params = " ".join("("+x+" : "+("Arch" if x=="a" else "Bool" if x in ("lld","shared","pie") else "Nat")+")"
                          for x in args.split())
        result = "Nat" if name in ("symbolic_type","unaligned_type","r_type") else "Bool"
        term = scalar(gs[name],pro,name,args)
        parts.append(f"def {name} {params} : {result} :=\n  {term}\n")
    parts.append(routes(gs))
    parts.append("end Mir\nend Relr.Dynamic.Backend\n")
    return "\n".join(parts)

def branch(g, start, tests, exits):
    """Lower control from a selected block to a named join or record sink."""
    def walk(n, seen):
        if n in exits:
            return exits[n]
        check(n not in seen, "cycle outside modeled loop")
        step = lambda i: walk(int(i), seen | {n})
        edge = g[n][-1]
        if edge.startswith("switchInt"):
            cases = dict(re.findall(r"(\w+): bb(\d+)",edge))
            test = tests[n]
            if test == "a":
                keys = [k for k in cases if k != "otherwise"]
                check(len(set(cases[k] for k in keys)) == 1,"arch dispatch")
                return choose(subset("a",keys),step(cases[keys[0]]),step(cases["otherwise"]))
            if isinstance(test, tuple):
                label, term = test
                return choose(term,step(cases[label]),step(cases["otherwise"]))
            return choose(test,step(cases.get("1",cases["otherwise"])),step(cases["0"]))
        return step(re.search(r"(?:goto -> |return: |success: )bb(\d+)",edge)[1])
    return walk(start,set())


def routes(gs):
    def bools(g,n,t,y,f):
        return branch(gs[g],n,t,{**dict.fromkeys(y,"true"),**dict.fromkeys(f,"false")})
    names = {"relative_record": "def route (typed unaligned packing wide aligned : Bool) : Route",
             "pie_file_relocations":"def piePath (base localTLS symbolic tp eligible resolver : Bool) : Action",
             "non_pie_file_symbolic":"def fixedPath (v1 x64 abs64 zero resolver symbolic base : Bool) : Action"}
    out = ["""inductive Route where
  | typed | unaligned | ordinary | packed
  deriving DecidableEq, Repr

inductive Action where
  | base | localTLS | symbolic | tp | irel | skip
  deriving DecidableEq, Repr
"""]
    def emit(sig,term):
        out.append(sig+" :=\n  "+term+"\n")
    base = "base_relative_site"
    pie = "pie_file_relocations"
    fixed = "non_pie_file_symbolic"
    families = ["(is_arm a)","(is_aarch64 a)","(is_riscv a)","(is_ppc64 a)","a"]
    emit("def resolverArch (a : Arch) : Bool",bools(base,8,dict(zip([8,10,12,14,16],families)),[15,18],[17]))
    emit("def eligible (a : Arch) : Bool",bools(pie,187,dict(zip([187,189,191,193,194],families)),[198,196],[195]))
    emit("def rejectGlobal (a : Arch) (both canonical noninterpose relax resolver zero extra : Bool) : Bool",
         bools(base,26,{26:"both",28:"(a == .Ppc64V1)",30:"canonical",31:"noninterpose",32:"a",
                        35:"true",36:"relax",37:"resolver",38:"zero",40:"extra"},[41],[42,33]))
    emit("def baseGlobal (moving noninterpose dynamic empty assigned preserve : Bool) : Bool",
         branch(gs[base],42,{42:"moving",43:"noninterpose",44:"dynamic",46:"empty",49:"assigned",50:"(!dynamic)"},
                {51:"false",52:"true",54:"(!preserve)"}))
    emit("def rejectLocal (ifunc resolver zero extra canonical : Bool) : Bool",
         bools(base,57,{57:"ifunc",58:"resolver",59:"zero",61:"extra",63:"canonical"},[64],[65]))
    emit("def useBase (valid tp isGlobal rejectG globalBase rejectL undef absolute got : Bool) : Bool",
         branch(gs[base],1,{1:"(!valid)",3:"tp"},
                {4:"false",5:branch(gs[base],19,{19:"isGlobal"},
                   {20:"(if rejectG then false else globalBase || got)",
                    55:"(if rejectL then false else (!undef && !absolute) || got)"})}))
    emit("def ifuncGlobal (ifunc moving noninterpose power v2 relax canonical : Bool) : Bool",
         branch(gs["irelative_site"],14,{14:"ifunc",15:"moving",16:"noninterpose",17:"power",18:"v2",19:"relax"},
                {20:"(!canonical)",21:"false"}))
    emit("def ifuncLocal (ifunc undef canonical : Bool) : Bool",
         branch(gs["irelative_site"],24,{24:"ifunc",26:"undef"},{27:"(!canonical)",28:"false"}))
    emit("def symbolicWord (localSym invalid dynamic preempt interFunc relax power v2 weakWords weak interpose writable noText : Bool) : Bool",
         branch(gs["symbolic_word_gidx"],1,
                {1:"localSym",2:"invalid",10:"dynamic",12:"preempt",15:"interFunc",18:"relax",19:"power",20:"v2",
                 22:"weakWords",25:("4","weak"),28:"true",31:"interpose",34:"writable"},
                {3:"false",21:"true",26:"false",33:"false",35:"true",36:"noText"}))
    emit(names["relative_record"],branch(gs["relative_record"],1,
         {1:"typed",4:"unaligned",6:"packing",8:"wide",10:"aligned"},
         {i:"."+gs["relative_record"][i][0].split("::")[-1].lower() for i in [2,5,11,12]}))
    emit(names[pie],branch(gs[pie],82,{82:"base",161:"localTLS",171:"symbolic",178:"tp",199:"resolver"},
         {83:".base",162:".localTLS",172:".symbolic",179:".tp",186:"(if eligible && resolver then .irel else .skip)",11:".skip"}))
    emit(names[fixed],branch(gs[fixed],35,{35:"v1",36:"x64",38:"abs64",39:"zero",41:"resolver",76:"symbolic",79:"base"},
         {42:".irel",14:".skip",80:".symbolic"}))
    emit("def tpSlot (dynamic shared : Bool) : Bool",
         bools("write_impl",49,{49:"dynamic",56:"shared"},[50,57],[18]))
    emit("def dtpSlot (dynamic : Bool) : Bool",
         bools("write_impl",73,{73:"dynamic"},[74],[18]))
    emit("def indexSlots (dynamic loader own : Bool) : Nat",
         branch(gs["write_impl"],82,{82:"dynamic",98:"loader",100:"own"},{83:"2",101:"1",18:"0"}))
    emit("def ldSlot (loader own : Bool) : Bool",
         bools("write_impl",30,{30:"loader",106:"own"},[107],[18]))
    emit("def descSlot (plt plain lazy : Bool) : Bool",
         bools("write_impl",112,{112:"plt",113:("7","plain"),116:"true",118:"lazy"},[119,114],[18]))
    return "\n".join(out)


def replay(tmp,linker):
    from dyn_abi import fixtures
    from link_probe import build_probe
    probe = tmp / "abi"
    build_probe(HERE / "dyn_abi_probe.rs",probe,{"bald_elf_types","bald_elf_arch_dynamic"})
    records = subprocess.check_output([probe],text=True).splitlines()
    fixtures(linker,tmp,records)
    source = (ROOT / "crates/bald-output-dyn-relocs/src/lib.rs").read_text()
    functions = []
    for name in ["unaligned_type","symbolic_type"]:
        body = source[source.index("fn "+name+"("):]
        functions.append(body[:body.index("\n}")+2])
    src = (HERE / "dyn_backend_probe.rs").read_text()
    (tmp/"probe.rs").write_text(src.replace("// PRIVATE_WRITERS","\n".join(functions)))
    build_probe(tmp/"probe.rs",tmp/"probe",{"bald_elf_types","bald_elf_arch_dynamic",
                "bald_layout_merge_types","bald_reloc","bald_reloc_scan","bald_got_types","bald_elf_ppc64"})
    (tmp/"results").write_bytes(subprocess.check_output([tmp/"probe"]))
    subprocess.run([*lean_command("DynBackendReplay"), tmp], check=True)


def verify(tmp):
    gs,promoted = load(tmp,True)
    check({k:digest(v) for k,v in gs.items()} == PINS,"Bald relocation MIR changed")
    definitions = generate(gs,promoted)
    check(DEST.read_text() == definitions,"stale backend projection")
    count=0
    for name,blocks in {
        "typed_relative_site":[1,8], "base_relative_site":[3,26,44],
        "symbolic_word_gidx":[10,18], "irelative_site":[15,26],
        "loader_type_site":[1], "unaligned_dynamic_word":[0,2],
        "unaligned_type":[0,11,14,16], "relative_record":[1,4,6,10],
        "pie_file_relocations":[82,161,178],"non_pie_file_symbolic":[38,39,79],
        "write_impl":[56,98,100,118],
    }.items():
        for n in blocks:
            copy=deepcopy(gs)
            term = copy[name][n][-1]
            copy[name][n][-1] = re.sub(r"(0: bb)(\d+)(, otherwise: bb)(\d+)",r"\g<1>\4\3\2",term)
            check(definitions != generate(copy,promoted),f"undetected branch {name} bb{n}")
            count+=1
    print(f"Dynamic backend selection: {len(gs)} Rust MIR graphs, {count} changed branches distinguished")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check",action="store_true")
    mode.add_argument("--linker",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        if args.check:
            verify(Path(work))
        else:
            replay(Path(work),args.linker.resolve())
