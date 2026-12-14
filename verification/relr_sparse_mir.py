#!/usr/bin/env python3
"""Read rustc 1.100 dev MIR for in_place and its twelve closures.

The instruction patterns describe the supported normal graph. Keep the
arguments of calls and the destinations of branches, including the two
failure exits inside the loop. Only cleanup on panic is out of scope.
Compare after erasing source locations and standard library path prefixes.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def functions(mir):
    matches = re.findall(r"^fn (in_place(?:::\{closure#\d+\})*)\(([^\n]*)\) -> [^\n]+ \{\n(.*?)^\}",
                         mir, re.MULTILINE | re.DOTALL)
    result, closures = {}, {}
    for name, args, body in matches:
        name = re.sub(r"::\{closure#(\d+)\}", r".\1", name).replace("in_place.", "c")
        if name != "in_place":
            closure = re.search(r"\{closure@[^}]+\}", args)[0]
            require(closure not in closures, closure)
            closures[closure] = name
        require(name not in result, name)
        start = body.index("    bb0: {")
        result[name] = (args, body[start:])
    require(len(result) == 13, "missing closure or extra implementation")
    const = re.findall(r"^const SIZE: usize = \{(.*?)^\}", mir, re.MULTILINE | re.DOTALL)
    require(len(const) == 1 and const[0].split() ==
            "let mut _0: usize; bb0: { _0 = const bald_elf_replace_elf::RELA_SIZE; return; }".split(),
            "changed record width")
    return result, closures


def simplify(line, closures):
    line = re.sub(r"\{closure@[^}]+\}", lambda m: closures[m[0]], line)
    for path in ("bald_elf_replace_elf::", "bald_elf_replace_image::", "bald_elf_replace_arch::",
                 "bald_elf_replace_spans::cursor::", "std::vec::", "std::option::"):
        line = line.replace(path, "")
    line = re.sub(r"\b(?:no_retag |copy |move )", "", line)
    for path, alias in (
        ("std::ops::RangeFrom", "RangeFrom"), ("std::ops::Range", "Range"),
        ("std::iter::", ""), ("std::slice::Iter", "Iter"), ("core::slice::<impl ", "<"),
        ("std::slice::<impl ", "<"), ("const in_place::SIZE", "SIZE"),
        ("<Option<(Area, u64)> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)", "fail"),
        ("dyn std::ops::Fn(u64) -> bool + std::marker::Sync", "dyn Fn(u64) -> bool + Sync"),
    ):
        line = line.replace(path, alias)
    if " -> [" in line and "unwind" in line:
        require((" -> [success: " in line) == line.startswith("assert("), line)
    line = re.sub(r" -> \[(return|success): bb(\d+), unwind(?: continue|: bb\d+)\]$", r" =>\2", line)
    line = re.sub(r"\b_(\d+)\b", r"v\1", line)
    line = re.sub(r'"attempt to compute .+?, which would overflow"', '"overflow"', line)
    return line.replace(" ", "")


def blocks(body, closures):
    """One pattern per normal block, retaining original successor numbers."""
    output = {}
    while body.strip():
        match = re.match(r"\s*bb(\d+)( \(cleanup\))?: \{\n(.*?)^    \}\n", body, re.MULTILINE | re.DOTALL)
        require(match, body[:128])
        num, cleanup, code = match.groups()
        body = body[match.end():]
        if cleanup:
            continue
        require(num not in output, num)
        lines = [s.strip() for s in code.strip().splitlines()]
        require(all(s.endswith(";") for s in lines), lines)
        output[num] = ";".join(simplify(s[:-1], closures) for s in lines)
    return output


def normalized(mir):
    funcs, closures = functions(mir)
    graph = {}
    for name, (args, body) in funcs.items():
        graph[name] = simplify(args, closures)
        for n, line in blocks(body, closures).items():
            graph[f"{name}:{n}"] = line
    return graph


def lower(mir):
    # Operators and bounds are read, not merely hashed. The control-flow
    # patterns below pin every use before inserting expressions into Lean.
    flow = normalized(mir)

    def operand(block, pattern, table):
        found = re.findall(pattern, flow[block])
        require(len(found) == 1 and found[0] in table, (block, pattern, found))
        return found[0], table[found[0]]

    setters = {"Eq": "=", "Ne": "≠", "Lt": "<", "Gt": ">", "Le": "≤", "Ge": "≥"}
    split_check, split_pred = operand("in_place:36", r"v63=(\w+)\(", setters)
    suffix_check, suffix_pred = operand("in_place:40", r"v64=(\w+)\(", setters)
    limit, exponent = operand("in_place:40", r"Shl\(const1_usize,const(\d+)_i32", {str(n): n for n in range(64)})
    kind_check, kind_true = operand("c2:0", r"v0=(\w+)\(v3,v4\)", {"Eq": True, "Ne": False})
    search, missing = operand("c9:2", r"::(\w+)\(v3\)", {"is_err": "!", "is_ok": ""})
    dest_check, dest_pred = operand("c10:0", r"v0=(\w+)\(v3,v4\)", setters)
    minimum, amount = operand("in_place:55", r"::(\w+)\(", {"min": "min", "max": "max"})
    positions = {"v49": "splitAt", "v87": "n", "v97": "filled"}
    begin, lo = operand("in_place:64", r"start:(v\d+)", positions)
    end, hi = operand("in_place:64", r"end:(v\d+)", positions)
    source, start = operand("in_place:60", r"start:(v\d+)", positions)
    skip, skip_n = operand("in_place:66", r"start:(v\d+)", positions)
    border, bound = operand("in_place:68", r"v131=&(v\d+)", positions)
    append, base = operand("in_place:63", r"v118=&(v\d+)", positions)
    whole = {"v49": "old.length", "v87": "n"}
    size_base, nsize = operand("in_place:87", r"AddWithOverflow\((v\d+),", whole)
    suffix_base, nsuffix = operand("in_place:94", r"MulWithOverflow\((v\d+),", whole)
    split_out, nout = operand("in_place:100", r"v185=(v\d+)asu64", whole)

    def expect(key, shape):
        actual = flow.pop(key, None)
        require(shape == actual, (key, "expected", shape, "got", actual))

    def top(n, shape, dest=None):
        expect(f"in_place:{n}", shape + (f"=>{dest}" if dest is not None else ""))

    def seq(n, *steps):
        for i, shape in enumerate(steps, n):
            top(i, shape, i + 1)

    def branch(n, d, r, yes, no):
        top(n, f"v{d}=discriminant(v{r});switchInt(v{d})->[0:bb{yes},1:bb{no},otherwise:bb4]")

    def checked(op, reg, x, y):
        return f'v{reg}={op}WithOverflow({x},{y});assert(!(v{reg}.1:bool),"overflow",{x},{y})'

    def shift(a, b, exp):
        return (f'v{a}=const{exp}_i32asu32(IntToInt);v{b}=Lt(v{a},const64_u32);'
                f'assert(v{b},"attempttoshiftleftby`{{}}`,whichwouldoverflow",const{exp}_i32)')

    # From the six arguments through DT_RELA, DT_RELASZ, span and split.
    expect("in_place", "v1:&Par,v2:&Image<'_>,v3:&State,v4:&dynFn(u64)->bool+Sync,v5:&[Rela],v6:&mutWrites")
    seq(0, "v188=constfalse;v10=<Image<'_>asDeref>::deref(v2)",
        "v9=&((*v10).6:Option<Dynamic>);v8=Option::<Dynamic>::as_ref(v9)",
        "v7=<Option<&Dynamic>asTry>::branch(v8)")
    branch(3, 11, 7, 5, 6)
    top(4, "unreachable")
    top(5, "v12=((v7asContinue).0:&Dynamic);v17=<Image<'_>asDeref>::deref(v2)", 7)
    seq(7, "v16=((*v17).4:Option<Machine>);v15=<Option<Machine>asTry>::branch(v16)")
    branch(8, 18, 15, 9, 10)
    top(9, "v19=((v15asContinue).0:Machine);v14=Machine::kinds(v19)", 11)
    seq(11, "v13=(v14.0:u32);v23=((*v3).8:Area);v28=constbald_elf_types::DT_RELAasu64(IntToInt);"
        "v27=Dynamic::get(v12,v28)", "v26=<Option<(u64,u64)>asTry>::branch(v27)")
    branch(13, 29, 26, 14, 15)
    top(14, "v30=((v26asContinue).0:(u64,u64));v25=(v30.1:u64);v34=constbald_elf_types::DT_RELASZasu64(IntToInt);"
        "v33=Dynamic::get(v12,v34)", 16)
    seq(16, "v32=<Option<(u64,u64)>asTry>::branch(v33)")
    branch(17, 35, 32, 18, 19)
    top(18, "v36=((v32asContinue).0:(u64,u64));v31=(v36.1:u64);v24=(v25,v31);v22=(v23,v24);"
        "v20=(v22.0:Area);v21=(v22.1:(u64,u64));v40=<Image<'_>asDeref>::deref(v2)", 20)
    seq(20, "v186=(((*v40).0:Elf<'_>).0:&[u8]);v41=Area::offset(v20)", "v42=Area::used(v20)",
        "v39=span(v186,v41,v42)", "v44=&v21;v45=&v20;v43=c5{tagged:v44,area:v45};v38=Option::<&[u8]>::filter::<c5>(v39,v43)",
        "v37=<Option<&[u8]>asTry>::branch(v38)")
    branch(25, 46, 37, 26, 27)
    top(26, 'v47=((v37asContinue).0:&[u8]);v52=PtrMetadata(v47);v53=Eq(SIZE,const0_usize);'
        'assert(!v53,"attempttodivide`{}`byzero",v52)', 28)
    seq(28, "v51=Div(v52,SIZE);v58=Image::<'_>::relative_count(v2)", "v57=<Option<u64>asTry>::branch(v58)")
    branch(30, 59, 57, 31, 32)
    top(31, "v60=((v57asContinue).0:u64);v56=<usizeasTryFrom<u64>>::try_from(v60)", 33)
    seq(33, "v55=Result::<usize,TryFromIntError>::ok(v56)", "v54=<Option<usize>asTry>::branch(v55)")
    branch(35, 61, 54, 36, 37)
    for n in (6, 10, 15, 19, 27, 32, 37):
        top(n, "v0=fail", 108)
    top(36, "v62=((v54asContinue).0:usize);v50=(v51,v62);v48=(v50.0:usize);v49=(v50.1:usize);"
        f"v63={split_check}(v49,v48);switchInt(v63)->[0:bb38,otherwise:bb41]")
    seq(38, checked("Sub", 66, "v48", "v49"), "v65=(v66.0:usize);" + shift(68, 69, limit))
    top(40, f"v67=Shl(const1_usize,const{limit}_i32);v64={suffix_check}(v65,v67);switchInt(v64)->[0:bb42,otherwise:bb41]")
    top(41, "v0=Option::<(Area,u64)>::None;goto->bb108")

    # Collect holes, partition arrivals, zip, append, then filter donors.
    seq(42, "v70=c0{table:v47};v72=&v70;v71=c1{record:v72,gone:v4};v77=Range::<usize>{start:const0_usize,end:v49};"
        "v76=Par::into_iter::<Range<usize>>(v1,v77)", shift(79, 80, 12),
        "v78=Shl(const1_usize,const12_i32);v75=<rayon::range::Iter<usize>asrayon::iter::IndexedParallelIterator>::with_min_len(v76,v78)",
        "v74=<MinLen<rayon::range::Iter<usize>>asrayon::iter::ParallelIterator>::filter::<c1>(v75,v71)",
        "v73=<rayon::iter::Filter<MinLen<rayon::range::Iter<usize>>,c1>asrayon::iter::ParallelIterator>::collect::<Vec<usize>>(v74)",
        "v84=<[Rela]>::iter(v5)",
        "v86=&v13;v85=c2{relative:v86};v83=<Iter<'_,Rela>asIterator>::partition::<Vec<Rela>,c2>(v84,v85)",
        "v81=(v83.0:Vec<Rela>);v82=(v83.1:Vec<Rela>);v90=&v73;v89=Vec::<usize>::len(v90)",
        checked("Sub", 91, "v49", "v89"), "v88=(v91.0:usize);v93=&v81;v92=Vec::<Rela>::len(v93)",
        checked("Add", 94, "v88", "v92"), "v87=(v94.0:usize);v96=&v20;v95=c6{writes:v6,area:v96};v99=&v73;v98=Vec::<usize>::len(v99)",
        "v101=&v81;v100=Vec::<Rela>::len(v101)", f"v97=<usizeasOrd>::{minimum}(v98,v100)",
        "v106=&v73;v105=<Vec<usize>asDeref>::deref(v106)", "v104=<[usize]>::iter(v105)",
        "v107=&v81;v103=<Iter<'_,usize>asIterator>::zip::<&Vec<Rela>>(v104,v107)",
        "v109=&mutv95;v108=c7{put:v109};v102=<Zip<Iter<'_,usize>,Iter<'_,Rela>>asIterator>::for_each::<c7>(v103,v108)",
        f"v114=&v81;v115=RangeFrom::<usize>{{start:{source}}};v113=<Vec<Rela>asIndex<RangeFrom<usize>>>::index(v114,v115)",
        "v112=<[Rela]>::iter(v113)", "v111=<Iter<'_,Rela>asIterator>::enumerate(v112)",
        f"v117=&mutv95;v118=&{append};v116=c8{{put:v117,split:v118}};"
        "v110=<Enumerate<Iter<'_,Rela>>asIterator>::for_each::<c8>(v111,v116)",
        f"v121=Range::<usize>{{start:{begin},end:{end}}};v120=<Range<usize>asIterator>::rev(v121)",
        "v123=&v73;v122=c9{holes:v123};v119=<Rev<Range<usize>>asIterator>::filter::<c9>(v120,v122)",
        f"v128=&v73;v129=RangeFrom::<usize>{{start:{skip}}};v127=<Vec<usize>asIndex<RangeFrom<usize>>>::index(v128,v129)",
        "v126=<[usize]>::iter(v127)", f"v131=&{border};v130=c10{{relatives:v131}};v125=<Iter<'_,usize>asIterator>::filter::<c10>(v126,v130)",
        "v124=<Filter<Iter<'_,usize>,c10>asIntoIterator>::into_iter(v125)")

    # The loop consumes one hole per pass. A missing donor or failed read
    # returns through the cleanup sequence, not the successful join.
    top(70, "v132=v124;goto->bb71")
    seq(71, "v134=&mutv132;v133=<Filter<Iter<'_,usize>,c10>asIterator>::next(v134)")
    branch(72, 135, 133, 74, 73)
    top(73, "v187=((v133asSome).0:&usize);v136=(*v187);v138=&mutv95;v144=&v70;v148=&mutv119;"
        "v147=<Filter<Rev<Range<usize>>,c9>asIterator>::next(v148)", 75)
    seq(75, "v146=<Option<usize>asTry>::branch(v147)")
    branch(76, 149, 146, 77, 78)
    top(77, "v150=((v146asContinue).0:usize);v145=(v150,);v143=<c0asFn<(usize,)>>::call(v144,v145)", 79)
    top(78, "v0=fail", 115)
    seq(79, "v142=<Option<Rela>asTry>::branch(v143)")
    branch(80, 151, 142, 81, 82)
    top(81, "v152=((v142asContinue).0:Rela);v141=v152;v140=&v141;v139=(v136,v140);"
        "v137=<c6asFnMut<(usize,&Rela)>>::call_mut(v138,v139)", 116)
    top(82, "v0=fail", 117)
    top(115, "goto->bb105")
    top(116, "goto->bb71")
    top(117, "goto->bb105")

    # Splice retained nonrelatives at offset zero. Finalize after put.
    top(74, "v155=Range::<usize>{start:v49,end:v48};v154=<Range<usize>asIterator>::filter_map::<Rela,c0>(v155,v70)", 83)
    seq(83, "v156=c3{gone:v4};v153=<FilterMap<Range<usize>,c0>asIterator>::filter::<c3>(v154,v156)",
        "v158=&mutv82;v159=Range::<usize>{start:const0_usize,end:const0_usize};"
        "v157=Vec::<Rela>::splice::<Range<usize>,Filter<FilterMap<Range<usize>,c0>,c3>>(v158,v159,v153)",
        "drop(v157)", "v164=&v82;v163=Vec::<Rela>::len(v164)", checked("Add", 165, size_base, "v163"),
        "v162=(v165.0:usize);" + checked("Mul", 166, "v162", "SIZE"),
        "v161=(v166.0:usize);v160=v161asu64(IntToInt);v171=&v82;v170=<Vec<Rela>asDeref>::deref(v171)",
        "v169=<[Rela]>::iter(v170)", "v168=<Iter<'_,Rela>asIterator>::flat_map::<[u8;24],c4>(v169,constZeroSized:c4)",
        "v167=<FlatMap<Iter<'_,Rela>,[u8;24],c4>asIterator>::collect::<Vec<u8>>(v168)",
        "v188=consttrue;v174=Area::offset(v20)", checked("Mul", 177, suffix_base, "SIZE"),
        "v176=(v177.0:usize);v175=v176asu64(IntToInt);" + checked("Add", 178, "v174", "v175"),
        "v173=(v178.0:u64);v188=constfalse;v179=v167;v172=Writes::put(v6,v173,v179)",
        "v182=Area::with_used(v20,v160)", "v181=<Option<Area>asTry>::branch(v182)")
    branch(99, 183, 181, 100, 101)
    top(100, f"v184=((v181asContinue).0:Area);v185={split_out}asu64(IntToInt);"
        "v180=(v184,v185);v0=Option::<(Area,u64)>::Some(v180);v188=constfalse;drop(v82)", 103)
    seq(101, "v0=fail")
    top(102, "v188=constfalse;goto->bb105")
    seq(103, "drop(v81)")
    top(104, "drop(v73)", 108)
    seq(105, "drop(v82)", "drop(v81)", "drop(v73)")
    top(108, "return")

    def closure(name, args, *lines):
        expect(name, args)
        for n, shape in enumerate(lines):
            expect(f"{name}:{n}", shape + (f"=>{n+1}" if n+1 < len(lines) else ""))

    closure("c5", "v1:c5,v2:&&[u8]", "v9=(v1.0:&(u64,u64));v10=(v1.1:&Area);v6=(*v10);v5=Area::vaddr(v6)",
            "v11=(v1.1:&Area);v8=(*v11);v7=Area::used(v8)",
            "v4=(v5,v7);v3=&v4;v0=<(u64,u64)asPartialEq>::eq(v9,v3)", "return")
    closure("c0", "v1:&c0,v2:usize", "v5=((*v1).0:&[u8]);" + checked("Mul", 4, "v2", "SIZE"),
            "v3=(v4.0:usize);v0=Rela::read(v5,v3)", "return")
    closure("c1", "v1:&c1,v2:&usize", "v3=(*v2);v7=((*v1).0:&c0);v5=(v3,);v4=<c0asFn<(usize,)>>::call(v7,v5)",
            "v8=((*v1).1:&dynFn(u64)->bool+Sync);v6=c1.0{gone:v8};v0=Option::<Rela>::is_none_or::<c1.0>(v4,v6)", "return")
    closure("c1.0", "v1:c1.0,v2:Rela", "v5=(v1.0:&dynFn(u64)->bool+Sync);v4=(v2.0:u64);v3=(v4,);"
            "v0=<dynFn(u64)->bool+SyncasFn<(u64,)>>::call(v5,v3)", "return")
    closure("c2", "v1:&mutc2,v2:&&Rela", "v5=(*v2);v3=((*v5).2:u32);v6=((*v1).0:&u32);v4=(*v6);"
            f"v0={kind_check}(v3,v4);return")
    closure("c3", "v1:&mutc3,v2:&Rela", "v6=((*v1).0:&dynFn(u64)->bool+Sync);v5=((*v2).0:u64);v4=(v5,);"
            "v3=<dynFn(u64)->bool+SyncasFn<(u64,)>>::call(v6,v4)", "v0=Not(v3);return")
    closure("c4", "v1:&mutc4,v2:&Rela", "v3=(*v2);v0=Rela::encode(v3)", "return")
    closure("c6", "v1:&mutc6,v2:usize,v3:&Rela",
            "v16=((*v1).0:&mutWrites);v17=((*v1).1:&Area);v6=(*v17);v5=Area::offset(v6)",
            checked("Mul", 9, "v2", "SIZE"), "v8=(v9.0:usize);v7=v8asu64(IntToInt);" + checked("Add", 10, "v5", "v7"),
            "v4=(v10.0:u64);v15=(*v3);v14=Rela::encode(v15)",
            "v13=&v14;v12=v13as&[u8](PointerCoercion(Unsize,Implicit));v11=<[u8]>::to_vec(v12)",
            "v0=Writes::put(v16,v4,v11)", "return")
    closure("c7", "v1:&mutc7,v2:(&usize,&Rela)", "v6=(v2.0:&usize);v3=(*v6);v4=(v2.1:&Rela);v7=((*v1).0:&mutc6);"
            "v5=(v3,v4);v0=<c6asFnMut<(usize,&Rela)>>::call_mut(v7,v5)", "return")
    closure("c8", "v1:&mutc8,v2:(usize,&Rela)", "v3=(v2.0:usize);v4=(v2.1:&Rela);v9=((*v1).0:&mutc6);"
            "v10=((*v1).1:&usize);v7=(*v10);" + checked("Add", 8, "v7", "v3"),
            "v6=(v8.0:usize);v5=(v6,v4);v0=<c6asFnMut<(usize,&Rela)>>::call_mut(v9,v5)", "return")
    closure("c9", "v1:&mutc9,v2:&usize", "v6=((*v1).0:&Vec<usize>);v5=<Vec<usize>asDeref>::deref(v6)",
            "v4=<[usize]>::binary_search(v5,v2)", f"v3=&v4;v0=Result::<usize,usize>::{search}(v3)", "return")
    closure("c10", "v1:&mutc10,v2:&&usize", "v5=(*v2);v3=(*v5);v6=((*v1).0:&usize);v4=(*v6);"
            f"v0={dest_check}(v3,v4);return")
    require(not flow, ("unaccounted blocks", list(flow)))
    first, second = ("relative", "fun r => !relative r")
    if not kind_true:
        first, second = second, first
    return f"""import RelrDualScatter

-- Generated by relr_sparse_mir.py from the in_place MIR and its closures.
-- The cut is after the dynamic lookup, span and count conversion.
namespace Relr.Sparse.Mir
open Store Dual.Compact

def admitted (tagged area : Nat × Nat) (count splitAt : Nat) : Bool :=
  tagged == area && !(decide (splitAt {split_pred} count)) && !(decide (count - splitAt {suffix_pred} 2^{exponent}))

variable {{α : Type}}

/-- One next() on the reverse iterator and one checked row read per
remaining destination. Early exit is expressed by none. -/
def donate (read : Nat → Option α) : List Nat → List Nat → Option (List (Nat × α))
  | [], _ => some []
  | _ :: _, [] => none
  | j :: js, i :: is => do
    let r ← read i
    let more ← donate read js is
    return (j,r) :: more

def fill (gone : α → Bool) (old coming : List α) :
    Option (Nat × List (Nat × α)) := do
  let splitAt := old.length
  let hs := (List.range' 0 splitAt).filter fun i => old[i]?.elim true gone
  let n := splitAt - hs.length + coming.length
  let filled := {amount} hs.length coming.length
  let put := hs.zip coming
  let extra := (coming.drop {start}).enumFrom {base}
  let last := (List.range' {lo} ({hi}-{lo})).reverse.filter fun i => {missing}decide (i ∈ hs)
  let remaining := (hs.drop {skip_n}).filter fun i => decide (i {dest_pred} {bound})
  let rest ← donate (fun i => old[i]?) remaining last
  return (n, put ++ extra ++ rest)

structure Staged where
  writes : List Write
  used : Option (Nat × Nat)
  deriving DecidableEq

/-- with_used runs after staging all writes, including the suffix.
It can return none while the caller still owns a nonempty queue. -/
def stage (gone relative : α → Bool) (wire : α → List Nat)
    (offset capacity : Nat) (old other new : List α) : Option Staged := do
  let coming := new.filter {first}
  let others := new.filter {second}
  let (n, puts) ← fill gone old coming
  let tail := other.filter (fun r => !gone r) ++ others
  let bytes := ({nsize} + tail.length) * 24
  let prefixWrites := puts.map fun p => Write.mk (offset + p.1 * 24) (wire p.2)
  let writes := prefixWrites ++ putAll [⟨offset + {nsuffix} * 24, tail.bind wire⟩]
  return ⟨writes, if bytes ≤ capacity then some (bytes, {nout}) else none⟩

end Relr.Sparse.Mir
"""


def observe(variants):
    """Run the generated variants, requiring different observed behavior."""
    # The guards include the equal endpoints (all rows relative and
    # 4,096 others). Reuse with one arrival forces a tail donor and
    # leaves a hole at the first non-live row. Four arrivals extend.
    program = ["import RelrSparseMir"]
    for idx, value in enumerate(variants):
        body = value[value.index("namespace Relr.Sparse.Mir"):]
        program.append(body.replace("Relr.Sparse.Mir", f"Relr.Sparse.V{idx}"))
    program.append("""
open Relr Relr.Sparse

private def projection (admit : Nat × Nat → Nat × Nat → Nat → Nat → Bool)
    (run : (Nat → Bool) → (Nat → Bool) → (Nat → List Nat) → Nat → Nat →
      List Nat → List Nat → List Nat → Option (List Store.Write × Option (Nat × Nat))) :=
  let probe := run (fun n => [1,2,4].contains n) (fun n => n < 10)
    (fun n => List.replicate 24 n) 64 512 [0,1,2,3,4,5] [10,11]
  (admit (0,0) (0,0) 6 6, admit (0,0) (0,0) 4102 6,
    [probe [6], probe [6,7,8,9], probe [6,11]])

def main : IO Unit := do
""")
    for idx, name in enumerate(["Mir", *(f"V{n}" for n in range(len(variants)))]):
        ref = f"projection {name}.admitted (fun g r w o c a b n => ({name}.stage g r w o c a b n).map (fun v => (v.writes, v.used)))"
        if idx == 0:
            program.append(f"  let original := {ref}")
        else:
            program.append(f'  if original == {ref} then throw (IO.userError "undetected sparse variant {idx}")')
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / "Variants.lean"
        target.write_text("\n".join(program) + "\n")
        subprocess.run(["lean", "-DwarningAsError=true", "--run", target], check=True)


def controls(source, original):
    """Check rejection and changes of generated code separately."""
    moves = [
        ("Gt(copy _49, copy _48)", "Ge(copy _49, copy _48)"),
        ("Gt(move _65, move _67)", "Ge(move _65, move _67)"),
        ("Eq(move _3, move _4)", "Ne(move _3, move _4)"),
        ("<usize as Ord>::min(move _98", "<usize as Ord>::max(move _98"),
        ("_118 = &_49;", "_118 = &_87;"),
        ("_115 = std::ops::RangeFrom::<usize> { start: copy _97", "_115 = std::ops::RangeFrom::<usize> { start: copy _49"),
        ("start: copy _87, end: copy _49", "start: copy _49, end: copy _49"),
        ("start: copy _87, end: copy _49", "start: copy _87, end: copy _97"),
        ("_129 = std::ops::RangeFrom::<usize> { start: copy _97", "_129 = std::ops::RangeFrom::<usize> { start: copy _87"),
        ("_131 = &_87;", "_131 = &_49;"),
        ("Lt(copy _3, move _4)", "Le(copy _3, move _4)"),
        ("Result::<usize, usize>::is_err", "Result::<usize, usize>::is_ok"),
        ("_185 = copy _87 as u64", "_185 = copy _49 as u64"),
    ]
    rejects = [
        ("const bald_elf_types::DT_RELASZ", "const bald_elf_types::DT_RELA"),
        ("_5 = Area::vaddr", "_5 = Area::offset"),
        ("switchInt(move _64) -> [0: bb42", "switchInt(move _64) -> [0: bb41"),
        ("_91 = SubWithOverflow", "_91 = AddWithOverflow"),
        ("_94 = AddWithOverflow", "_94 = SubWithOverflow"),
        ("_93 = &_81;", "_93 = &_82;"),
        ("_107 = &_81;", "_107 = &_82;"),
        ("::is_none_or::", "::is_some_and::"),
        ("_120 = <std::ops::Range<usize> as Iterator>::rev", "_120 = <std::ops::Range<usize> as Iterator>::skip"),
        ("_123 = &_73;", "_123 = &_82;"),
        ("::binary_search(copy _5, copy _2)", "::binary_search(copy _5, const 0_usize)"),
        ("_148 = &mut _119;", "_148 = &mut _132;"),
        ("_139 = (copy _136, copy _140)", "_139 = (copy _150, copy _140)"),
        ("_8 = AddWithOverflow(copy _7, copy _3)", "_8 = SubWithOverflow(copy _7, copy _3)"),
        ("goto -> bb71;", "goto -> bb74;"),
        ("[return: bb115, unwind:", "[return: bb116, unwind:"),
        ("_155 = std::ops::Range::<usize> { start: copy _49", "_155 = std::ops::Range::<usize> { start: copy _87"),
        ("_159 = std::ops::Range::<usize> { start: const 0_usize", "_159 = std::ops::Range::<usize> { start: const 1_usize"),
        ("_166 = MulWithOverflow", "_166 = AddWithOverflow"),
        ("_172 = Writes::put(copy _6, move _173", "_172 = Writes::put(copy _6, move _174"),
        ("_182 = Area::with_used(copy _20, copy _160)", "_182 = Area::with_used(copy _20, copy _175)"),
    ]
    start = source.index("fn in_place(")
    stop = source.index("\n}", source.index("fn in_place::{closure#4}"))
    body = source[start:stop]
    variants = []
    for old, new in moves + rejects:
        require(old in body, ("no such control", old))
        changed = source[:start] + body.replace(old, new, 1) + source[stop:]
        try:
            value = lower(changed)
        except (ValueError, KeyError):
            require((old, new) in rejects, ("rejected supported variant", old))
        else:
            require((old, new) in moves and value != original, ("missed mutation", old))
            variants.append(value)
    observe(variants)
    print(f"Checked {len(moves)} sparse programs with changed observations and rejected {len(rejects)} unsupported graph changes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mir", required=True, type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    mir = args.mir.read_text()
    result = lower(mir)
    output = Path(__file__).with_name("RelrSparseMir.lean")
    if args.write:
        output.write_text(result)
    else:
        require(output.read_text() == result, "Sparse MIR changed. Regenerate the translation and recheck the proofs.")
        controls(mir, result)


if __name__ == "__main__":
    main()
