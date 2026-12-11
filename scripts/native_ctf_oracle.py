"""Independent GNU libctf reader and exact semantic oracle for the Rust CTF tests."""

from collections import Counter, defaultdict, deque
import ctypes as C
import ctypes.util
import json
import os
from pathlib import Path
import struct
import sys
import zlib


class Unavailable(Exception):
    pass


class Encoding(C.Structure):
    _fields_ = [("format", C.c_uint32), ("offset", C.c_uint32), ("bits", C.c_uint32)]


class Array(C.Structure):
    _fields_ = [("element", C.c_ulong), ("index", C.c_ulong), ("count", C.c_uint32)]


class Function(C.Structure):
    _fields_ = [("returns", C.c_ulong), ("argc", C.c_uint32), ("flags", C.c_uint32)]


def elf_ctf_model(path):
    """Infer raw-dictionary model from its containing ELF, independently of GNU.

    Raw CTF has no model field. GNU defaults to the caller's LP64 model for
    some ELF32 DYNSTR outputs lacking a dynamic symbol table. Archive models,
    however, are explicit metadata: validate them before any model override.
    """
    with Path(path).open("rb") as stream:
        header = stream.read(64)
        if header[:4] != b"\x7fELF":
            return None
        assert header[4] in (1, 2) and header[5] in (1, 2), "invalid oracle ELF identification"
        elf32, endian = header[4] == 1, "<" if header[5] == 1 else ">"
        model = 1 if elf32 else 2
        shoff = struct.unpack_from(endian + ("I" if elf32 else "Q"), header, 32 if elf32 else 40)[0]
        stride, count, names_index = struct.unpack_from(endian + "HHH", header, 46 if elf32 else 58)
        assert stride >= (40 if elf32 else 64), "invalid oracle ELF section stride"
        stream.seek(shoff)
        first = stream.read(stride)
        if count == 0:
            count = struct.unpack_from(endian + ("I" if elf32 else "Q"), first, 20 if elf32 else 32)[0]
        if names_index == 0xffff:
            names_index = struct.unpack_from(endian + "I", first, 24 if elf32 else 40)[0]
        assert 0 <= names_index < count <= 1000000, "invalid oracle ELF section count"
        stream.seek(shoff)
        sections = stream.read(stride * count)
        assert len(sections) == stride * count, "truncated oracle ELF sections"
        def section(index):
            row = memoryview(sections)[index * stride:(index + 1) * stride]
            offset, size = struct.unpack_from(endian + ("II" if elf32 else "QQ"), row, 16 if elf32 else 24)
            return row, offset, size
        _, offset, size = section(names_index)
        stream.seek(offset)
        names = stream.read(size)
        for index in range(count):
            row, offset, size = section(index)
            name = struct.unpack_from(endian + "I", row)[0]
            end = names.find(b"\0", name)
            assert end != -1, "unterminated oracle ELF section name"
            if names[name:end] != b".ctf":
                continue
            stream.seek(offset)
            prefix = stream.read(min(size, 40))
            flags = struct.unpack_from(endian + ("I" if elf32 else "Q"), row, 8)[0]
            if flags & 0x800:  # SHF_COMPRESSED wraps the CTF dictionary/archive.
                compression = struct.unpack_from(endian + "I", prefix)[0]
                assert compression == 1, "oracle model guard requires zlib ELF compression"
                compression_header = 12 if elf32 else 24
                stream.seek(offset + compression_header)
                prefix = zlib.decompressobj().decompress(stream.read(size - compression_header), 40)
            if prefix[:8] == struct.pack("<Q", 0x8b47f2a4d7623eeb):
                encoded = struct.unpack_from("<Q", prefix, 8)[0]
                assert encoded in (0, model), f"CTF archive model {encoded} contradicts ELF model {model} in {path}"
            return model
        raise AssertionError(f"missing CTF section in oracle ELF input {path}")


def gnu_libctf():
    """The GNU libctf the oracles load: BALD_REFERENCE_LIBCTF, else the system's."""
    name = os.environ.get("BALD_REFERENCE_LIBCTF") or ctypes.util.find_library("ctf")
    if not name:
        raise Unavailable("GNU libctf is required for the test oracle")
    return name


class Oracle:
    """Use GNU's public API, including parent imports and hidden types.

    Decoding is iterative and parent references are canonicalized through GNU.
    Comparisons refine the disjoint union of all input graphs to an exact stable
    partition. No hash equality, fixed unfolding depth, or recursive traversal
    determines equivalence. IDs and dictionary placement are immaterial.
    """

    def __init__(self):
        self.lib = C.CDLL(gnu_libctf())
        ptr, ulong, integer, string = C.c_void_p, C.c_ulong, C.c_int, C.c_char_p
        nextp, namep = C.POINTER(ptr), C.POINTER(string)
        signatures = {
            "open": (ptr, [string, string, C.POINTER(integer)]),
            "close": (None, [ptr]), "dict_close": (None, [ptr]),
            "archive_next": (ptr, [ptr, nextp, namep, integer, C.POINTER(integer)]),
            "type_next": (ulong, [ptr, nextp, C.POINTER(integer), integer]),
            "parent_dict": (ptr, [ptr]), "type_isparent": (integer, [ptr, ulong]),
            "cuname": (string, [ptr]), "parent_name": (string, [ptr]),
            "setmodel": (integer, [ptr, integer]),
            "type_name_raw": (string, [ptr, ulong]),
            "type_kind": (integer, [ptr, ulong]),
            "type_kind_forwarded": (integer, [ptr, ulong]),
            "type_size": (C.c_ssize_t, [ptr, ulong]),
            "type_reference": (ulong, [ptr, ulong]),
            "type_encoding": (integer, [ptr, ulong, C.POINTER(Encoding)]),
            "array_info": (integer, [ptr, ulong, C.POINTER(Array)]),
            "func_type_info": (integer, [ptr, ulong, C.POINTER(Function)]),
            "func_type_args": (integer, [ptr, ulong, C.c_uint32, C.POINTER(ulong)]),
            "member_next": (C.c_ssize_t, [ptr, ulong, nextp, namep, C.POINTER(ulong), integer]),
            "enum_next": (string, [ptr, ulong, nextp, C.POINTER(integer)]),
            "variable_next": (ulong, [ptr, nextp, namep]),
            "symbol_next": (ulong, [ptr, nextp, namep, integer]),
            "errno": (integer, [ptr]), "errmsg": (string, [integer]),
        }
        for name, (result, arguments) in signatures.items():
            try:
                function = getattr(self.lib, "ctf_" + name)
            except AttributeError as error:
                raise Unavailable(f"GNU libctf lacks ctf_{name}") from error
            function.restype, function.argtypes = result, arguments
            setattr(self, name, function)
        self.bad_id = C.c_ulong(-1).value

    def checked(self, result, dictionary):
        if result < 0:
            raise AssertionError(self.errmsg(self.errno(dictionary)).decode())
        return result

    def iteration_end(self, dictionary=None, error=None):
        number = error if error is not None else self.errno(dictionary)
        message = self.errmsg(number)
        assert message == b"End of iteration.", f"GNU oracle iteration failed: {message!r}"

    def facts(self, path):
        """JSON summary; class numbers are local to this standalone graph.

        Use compare() for equality between files: it assigns shared class IDs
        from their disjoint union, including any selected-input source proof.
        """
        return joint_facts([self.graph(path)])[0]

    def graph(self, path):
        model = elf_ctf_model(path)
        error = C.c_int()
        archive = self.open(os.fsencode(path), None, C.byref(error))
        if not archive:
            raise AssertionError(f"GNU cannot open {path}: {self.errmsg(error.value)!r}")
        dictionaries, scopes, scope_parents = [], [], []
        # Canonicalizing inherited references avoids replicating the complete
        # shared parent graph once for every archive child. All GNU dictionary
        # handles remain live until the iterative decode queue is exhausted.
        nodes, roots, bindings, indexes, pending = [], [], [], {}, deque()

        def node(dictionary, identifier):
            if identifier == 0:
                return None
            if identifier == self.bad_id:
                raise AssertionError("invalid CTF reference")
            parent = self.parent_dict(dictionary)
            while parent and self.type_isparent(dictionary, identifier):
                dictionary = parent
                parent = self.parent_dict(dictionary)
            key = (dictionary, identifier)
            if key not in indexes:
                indexes[key] = len(nodes)
                nodes.append(None)
                pending.append((dictionary, identifier, indexes[key]))
            return indexes[key]

        def decode(dictionary, identifier):
            kind = self.checked(self.type_kind(dictionary, identifier), dictionary)
            rawname = self.type_name_raw(dictionary, identifier) or b""
            shape = [kind, rawname.decode("utf8", "surrogateescape")]
            refs = []
            if kind in (1, 2):
                encoding = Encoding()
                self.checked(self.type_encoding(dictionary, identifier, C.byref(encoding)), dictionary)
                shape += [self.type_size(dictionary, identifier), encoding.format, encoding.offset, encoding.bits]
                # GNU resolves a CTF slice's kind to its scalar base. Preserve
                # the slice/reference distinction and base type in the graph.
                base = self.type_reference(dictionary, identifier)
                if base != self.bad_id:
                    shape.append("slice")
                    refs.append(node(dictionary, base))
            elif kind in (3, 10, 11, 12, 13):
                if kind == 3:
                    shape.append(self.checked(self.type_size(dictionary, identifier), dictionary))
                refs.append(node(dictionary, self.type_reference(dictionary, identifier)))
            elif kind == 4:
                array = Array()
                self.checked(self.array_info(dictionary, identifier, C.byref(array)), dictionary)
                shape.append(array.count)
                refs += [node(dictionary, array.element), node(dictionary, array.index)]
            elif kind == 5:
                info = Function()
                self.checked(self.func_type_info(dictionary, identifier, C.byref(info)), dictionary)
                args = (C.c_ulong * info.argc)()
                self.checked(self.func_type_args(dictionary, identifier, info.argc, args), dictionary)
                shape.append(info.flags)
                refs = [node(dictionary, info.returns)] + [node(dictionary, arg) for arg in args]
            elif kind in (6, 7):
                shape.append(self.type_size(dictionary, identifier))
                members, iterator = [], C.c_void_p()
                while True:
                    name, member = C.c_char_p(), C.c_ulong()
                    offset = self.member_next(dictionary, identifier, C.byref(iterator), C.byref(name), C.byref(member), 0)
                    if offset < 0:
                        self.iteration_end(dictionary)
                        break
                    members.append([(name.value or b"").decode("utf8", "surrogateescape"), offset])
                    refs.append(node(dictionary, member.value))
                shape.append(members)
            elif kind == 8:
                values, iterator = [], C.c_void_p()
                while True:
                    value = C.c_int()
                    name = self.enum_next(dictionary, identifier, C.byref(iterator), C.byref(value))
                    if name is None:
                        self.iteration_end(dictionary)
                        break
                    values.append([name.decode("utf8", "surrogateescape"), value.value])
                shape += [self.type_size(dictionary, identifier), sorted(values)]
                base = self.type_reference(dictionary, identifier)
                if base != self.bad_id:
                    encoding = Encoding()
                    self.checked(self.type_encoding(dictionary, identifier, C.byref(encoding)), dictionary)
                    shape += [encoding.format, encoding.offset, encoding.bits, "slice"]
                    refs.append(node(dictionary, base))
            elif kind == 9:
                shape.append(self.type_kind_forwarded(dictionary, identifier))
            elif kind != 0:
                raise AssertionError(f"unhandled GNU CTF kind {kind}")
            return (json.dumps(shape, sort_keys=True, separators=(",", ":")), refs)

        try:
            iterator = C.c_void_p()
            while True:
                name = C.c_char_p()
                dictionary = self.archive_next(archive, C.byref(iterator), C.byref(name), 0, C.byref(error))
                if not dictionary:
                    self.iteration_end(error=error.value)
                    break
                dictionaries.append(dictionary)
                if model is not None:
                    # Parent-first ordering also covers GNU handles imported
                    # before the archive iterator yields their physical entry.
                    lineage, ancestor = [], dictionary
                    while ancestor:
                        lineage.append(ancestor)
                        ancestor = self.parent_dict(ancestor)
                    for ancestor in reversed(lineage):
                        self.checked(self.setmodel(ancestor, model), ancestor)
                parent_name = self.parent_name(dictionary)
                scope = {
                    "name": (name.value or b"").decode("utf8", "surrogateescape"),
                    "cuname": (self.cuname(dictionary) or b"").decode("utf8", "surrogateescape"),
                    "parent_name": None if parent_name is None else parent_name.decode("utf8", "surrogateescape"),
                    "parent": None,
                    "roots": [],
                    "bindings": [],
                }
                scopes.append(scope)
                scope_parents.append(self.parent_dict(dictionary))
                types = C.c_void_p()
                while True:
                    root = C.c_int()
                    identifier = self.type_next(dictionary, C.byref(types), C.byref(root), 1)
                    if identifier == self.bad_id:
                        self.iteration_end(dictionary)
                        break
                    key = node(dictionary, identifier)
                    roots.append((bool(root.value), key))
                    scope["roots"].append((bool(root.value), key))
                for category in ("variables", "objects", "functions"):
                    binding_iterator = C.c_void_p()
                    while True:
                        binding_name = C.c_char_p()
                        arguments = [dictionary, C.byref(binding_iterator), C.byref(binding_name)]
                        if category == "variables":
                            identifier = self.variable_next(*arguments)
                        else:
                            identifier = self.symbol_next(*arguments, int(category == "functions"))
                        if identifier == self.bad_id:
                            self.iteration_end(dictionary)
                            break
                        binding = (category, (binding_name.value or b"").decode("utf8", "surrogateescape"), node(dictionary, identifier))
                        bindings.append(binding)
                        scope["bindings"].append(binding)
            while pending:
                dictionary, identifier, index = pending.popleft()
                nodes[index] = decode(dictionary, identifier)
            by_dictionary = {dictionary: index for index, dictionary in enumerate(dictionaries)}
            for scope, parent_dictionary in zip(scopes, scope_parents):
                if parent_dictionary in by_dictionary:
                    scope["parent"] = by_dictionary[parent_dictionary]
                elif scope["parent_name"] is not None:
                    candidates = [index for index, candidate in enumerate(scopes) if candidate["name"] == scope["parent_name"] and candidate["parent_name"] is None]
                    if len(candidates) == 1:
                        scope["parent"] = candidates[0]
            return {"nodes": nodes, "roots": roots, "bindings": bindings, "scopes": scopes}
        finally:
            for dictionary in dictionaries:
                self.dict_close(dictionary)
            self.close(archive)


def exact_partition(nodes):
    """Textbook labeled-transition partition refinement, independently in sets.

    Shapes are full JSON strings compared for equality. Slot numbers label
    edges; void slots are part of the initial shape. Each splitter divides
    predecessor blocks, with a smaller-side worklist for O(E log V) edge visits.
    Python sets express intersections and differences directly; this oracle
    neither imports nor reproduces the native Rust partition implementation.
    """
    seeds = {}
    blocks, classes = [], []
    incoming = [[] for _ in nodes]
    for source, (shape, refs) in enumerate(nodes):
        key = (shape, tuple(target is None for target in refs))
        block = seeds.get(key)
        if block is None:
            block = len(blocks)
            seeds[key] = block
            blocks.append(set())
        blocks[block].add(source)
        classes.append(block)
        for slot, target in enumerate(refs):
            if target is not None:
                assert 0 <= target < len(nodes), "oracle graph reference out of range"
                incoming[target].append((slot, source))
    queue, scheduled = deque(range(len(blocks))), set(range(len(blocks)))
    while queue:
        splitter = queue.popleft()
        scheduled.remove(splitter)
        by_slot = defaultdict(set)
        for target in blocks[splitter]:
            for slot, source in incoming[target]:
                by_slot[slot].add(source)
        for sources in by_slot.values():
            affected = defaultdict(set)
            for source in sources:
                affected[classes[source]].add(source)
            for block, intersection in affected.items():
                if len(intersection) == len(blocks[block]):
                    continue
                fresh = len(blocks)
                blocks[block].difference_update(intersection)
                blocks.append(intersection)
                for source in intersection:
                    classes[source] = fresh
                choice = fresh if block in scheduled or len(intersection) <= len(blocks[block]) else block
                if choice not in scheduled:
                    scheduled.add(choice)
                    queue.append(choice)
    # First occurrence numbering is deterministic for this joint graph. Shared
    # class IDs allow exact summaries to be compared across different files.
    canonical = {}
    return [canonical.setdefault(block, len(canonical)) for block in classes]


def joint_facts(graphs):
    """Assign exact shared equivalence IDs to independently decoded graphs."""
    nodes, bases = [], []
    for graph in graphs:
        base = len(nodes)
        bases.append(base)
        nodes.extend((shape, [None if ref is None else base + ref for ref in refs]) for shape, refs in graph["nodes"])
    classes = exact_partition(nodes)
    facts = []
    for graph, base in zip(graphs, bases):
        identity = lambda node: "void" if node is None else f"class:{classes[base + node]}"
        facts.append({
            "types": sorted({identity(node) for node in range(len(graph["nodes"]))}),
            "roots": sorted({identity(node) for root, node in graph["roots"] if root}),
            "type_multiplicity": sorted(Counter(identity(node) for _, node in graph["roots"]).items()),
            "bindings": sorted({(category, name, identity(node)) for category, name, node in graph["bindings"]}),
            "descriptions": sorted({shape for shape, _ in graph["nodes"]}),
        })
    return facts


def normalize_redundant_variables(facts):
    # Variable sections overlap symbol tables. A variable is redundant only
    # when BOTH its name and complete graph signature match a symbol binding.
    symbols = {(name, signature) for category, name, signature in facts["bindings"] if category != "variables"}
    return {**facts, "bindings": [binding for binding in facts["bindings"] if binding[0] != "variables" or (binding[1], binding[2]) not in symbols]}


def compare(oracle, reference, candidate, output, source_proof=None):
    paths = [reference, candidate] + ([] if source_proof is None else [source_proof])
    facts = joint_facts([oracle.graph(path) for path in paths])
    expected, actual = facts[:2]
    output.with_suffix(".gnu.raw.json").write_text(json.dumps(expected, indent=2) + "\n")
    output.with_suffix(".native.raw.json").write_text(json.dumps(actual, indent=2) + "\n")
    expected, actual = normalize_redundant_variables(expected), normalize_redundant_variables(actual)
    if source_proof is not None:
        proof = normalize_redundant_variables(facts[2])
        output.with_suffix(".source-proof.json").write_text(json.dumps(proof, indent=2) + "\n")
        expected_bindings = set(expected["bindings"])
        retained = set(actual["bindings"]) - expected_bindings
        unproven = retained - set(proof["bindings"])
        output.with_suffix(".retained.json").write_text(json.dumps(sorted(retained), indent=2) + "\n")
        assert not unproven, f"unproven native bindings for {output.name}: {sorted(unproven)}"
        # This removes only individually proven retained bindings. Missing GNU
        # bindings remain absent and fail the exact comparison below.
        actual["bindings"] = [binding for binding in actual["bindings"] if binding not in retained]
    # GNU sometimes retains several exactly equivalent orphan function types.
    # Stronger native deduplication is valid; introducing extra equivalent copies
    # is not. Types/root/binding sets still compare exactly below. Raw summaries
    # retain the original counts, while this comparison normalizes only proven
    # reductions within the same exact joint-graph equivalence class.
    expected_counts, actual_counts = dict(expected["type_multiplicity"]), dict(actual["type_multiplicity"])
    extra_copies = {key: (count, expected_counts.get(key, 0)) for key, count in actual_counts.items() if count > expected_counts.get(key, 0)}
    assert not extra_copies, f"native retained extra duplicate types for {output.name}: {extra_copies}"
    reductions = {key: (count, expected_counts[key]) for key, count in actual_counts.items() if 1 <= count < expected_counts[key]}
    output.with_suffix(".deduplicated.json").write_text(json.dumps(reductions, indent=2) + "\n")
    actual["type_multiplicity"] = [(key, expected_counts[key]) for key, count in actual["type_multiplicity"] if count >= 1]
    output.with_suffix(".gnu.json").write_text(json.dumps(expected, indent=2) + "\n")
    output.with_suffix(".native.json").write_text(json.dumps(actual, indent=2) + "\n")
    if actual != expected:
        differences = {}
        for key in expected:
            missing = sorted(set(map(str, expected[key])) - set(map(str, actual[key])))
            extra = sorted(set(map(str, actual[key])) - set(map(str, expected[key])))
            if missing or extra:
                differences[key] = {"missing": missing[:12], "extra": extra[:12]}
        raise AssertionError(f"CTF semantic difference for {output.name}:\n{json.dumps(differences, indent=2)}")


def compress_payload(raw):
    data = bytearray(Path(raw).read_bytes())
    endian = "<" if data[:2] == b"\xf2\xdf" else ">"
    version = data[2]
    if version != 4:
        raise Unavailable(f"GCC CTF version {version} unsupported in compression fixture")
    payload = zlib.decompress(data[52:]) if data[3] & 1 else data[52:]
    assert struct.unpack_from(endian + "I", data, 48)[0] > 0
    data[3] |= 1
    Path(raw).write_bytes(data[:52] + zlib.compress(payload))


def receipt(handler):
    """Keep missing tools distinct from semantic differences."""
    try:
        result = handler(sys.argv[1], json.load(sys.stdin))
    except Unavailable as error:
        print(json.dumps({"unavailable": str(error)}))
    except (AssertionError, OSError) as error:
        print(json.dumps({"error": str(error)}))
    else:
        print(json.dumps({"value": result}))


def request(operation, data):
    if operation == "library":
        Oracle()
        return gnu_libctf()
    if operation == "compress":
        compress_payload(data)
        return None
    oracle = Oracle()
    if operation == "facts":
        return oracle.facts(Path(data))
    if operation == "compare":
        ref, native, report, proof = data
        compare(oracle, Path(ref), Path(native), Path(report), Path(proof) if proof is not None else None)
        return None
    raise ValueError(f"unknown oracle operation: {operation}")


if __name__ == "__main__":
    receipt(request)
