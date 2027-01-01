"""Use the history proof in the complete projected codec without new code guards."""
import re

from ruzstd_history_source import CASE, functions
from section_source import once


def contract(raw, name, guard, promises):
    """Require the same termination, panic and byte results whenever the domain holds.

    The rest of the decoder need not establish these preconditions for every call.
    Safety outside that domain relies on the checked slice operations. No fast path
    or error branch changes, including the growing reserve path.
    """
    function = functions(raw, name, "" if name == "copy_bytes_overshooting" else "    ")
    indent = " " * (len(function) - len(function.lstrip()))
    signature, body = function.split(" {\n", 1)
    lead = indent + "    "
    guard = "(" + " ".join(guard.split()) + ")"
    claims = (lead + "total_if { " + guard + " }\n" + lead + "panics_only_if { " + guard + " → ⊥ }\n"
              + re.sub(r"(ensures(?: \w+)? \{)", lambda m: m[1] + " " + guard + " →", promises))
    claims = claims.replace("{ " + guard + " →\n", "{\n" + lead + "    " + guard + " →\n")
    return once(raw, function, signature + "\n" + claims + "\n" + indent + "{\n" + body)


def contracts(ring, decode):
    specs = (CASE / "Contracts.rt.in").read_text().strip("\n").split("\n\n")
    enabled = '#[cfg(feature = "hash")]'
    if decode.count(enabled) != 7:
        raise ValueError("review selected checksum configuration")
    decode = decode.replace(enabled, "")
    repeat = None
    for item in specs:
        key, claims = item.split("\n", 1)
        name = key.removeprefix("// ")
        if name == "repeat":
            repeat = claims[claims.index("        ensures fixed {"):]
        if name == "repeat_from_dict":
            claims = once(claims, "        // Same guarantees as repeat.", repeat)
        need, promises = claims.split("}\n", 1)
        guard = need.strip().removeprefix("requires {")
        if name.startswith("repeat"):
            promises = promises.replace("types.DecodeBufferError.", "types.decoding-errors-DecodeBufferError.")
            promises = once(promises, "× self.new.dict_content", "× self.new.hash ≡ self.old.hash\n            × self.new.dict_content")
            decode = contract(decode, name, guard, promises)
        else:
            ring = contract(ring, name, guard, promises)
    if ring.count("total_if {") != 9 or decode.count("total_if {") != 3:
        raise ValueError("missing history contracts")
    return ['#![dialect(Rust)]\n' + text for text in (ring, decode)]


def proofs(library):
    for folder in ["specs", "proofs"]:
        (library / folder).mkdir(exist_ok=True)
    specs = (CASE / "specs/Lib.antt").read_text()
    (library / "specs/Lib.antt").write_text(specs)
    inv = (CASE / "proofs/Invariants.antt").read_text().split("abbrev pub exercise")[0]
    proof = (CASE / "proofs/Lib.antt").read_text()
    inv = once(inv, "use Copied, Repeated, Valid", "use Copied, Repeated, Repeatable, Permitted")
    inv = once(inv, "from std.Path use", "from native.List use length\nfrom std.Path use")
    inv = once(inv, "        let done = now.src_ptr", """        let a = now.args in
        Permitted (length a.data.old) a.src.0 a.src.1 a.dst.0 a.dst.1 a.copy_at_least →
        let done = now.src_ptr""")
    inv = once(inv, "        let buf =", """        Repeatable b.buf b.cap b.head b.tail now.args.offset now.args.match_length now.args.start_idx →
        let buf =""")
    proof = proof.replace("clause-wrote k =", "clause-wrote k ok =")
    proof = proof.replace("clause-same k =", "clause-same k valid =")
    proof = proof.replace("clause-copy k =", "clause-copy k valid =")
    proof = re.sub(r"(\w+\.copy_bytes_overshooting[-\w]*\.ensures\.wrote)", r"(\1 grind)", proof)
    proof = once(proof, "clause-added k =", "clause-added k valid =")
    proof = once(proof, "ensures.copy in", "ensures.copy grind in")
    proof = once(proof, "ensures.bytes ok", "ensures.bytes (grind lengths) ok")
    proof = proof.replace("clause-bytes k ok =", "clause-bytes k valid ok =")
    proof = once(proof, "loop-copied_counter_left-preserved k =", "loop-copied_counter_left-preserved k valid =")
    for name, body in [("Invariants", inv), ("Lib", proof)]:
        body = body.replace("Rattle.history.", "Rattle.ruzstd.")
        body = body.replace("impl-RingBuffer-", "decoding-ringbuffer-impl-RingBuffer-")
        body = body.replace("impl-DecodeBuffer-", "decoding-decode_buffer-impl-DecodeBuffer-")
        body = re.sub(r"(?<!\.)copy_bytes_overshooting(?=[ -])", "decoding-ringbuffer-copy_bytes_overshooting", body)
        body = body.replace("needs.copy_bytes_overshooting-", "needs.decoding-ringbuffer-copy_bytes_overshooting-")
        (library / f"proofs/{name}.antt").write_text(body.rstrip() + "\n")
