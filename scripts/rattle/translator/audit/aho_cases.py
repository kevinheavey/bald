"""Deterministic search inputs and a scalar oracle independent of the two engines."""
from itertools import product, zip_longest
from pathlib import Path


def cases():
    # Distinct shortest lengths select all three mask counts in Teddy.
    sets = [
        [b"he", b"she", b"hers", b"her", b"s", b"his", b"he", b"\0", b"\xffx"],
        [b"ab", b"abx", b"ba", b"AB", b"aba", b"abab", b"ba", b"X\0", b"\xffx"],
        [b"abc", b"ABCD", b"bcde", b"abcdef", b"abc", b"BCD", b"aaA", b"\0\0\xff",
         b"long-literal-1", b"long-literal-2", b"x\xffx", b"111111", b"~\0~"],
        # More than 256 patterns and states. Exercise multi-byte IDs and the
        # sparse transitions of the noncontiguous automaton.
        [bytes([i, 0, 255 - i]) for i in range(256)] + [b"\x80\0\x7f", b"abcde"],
    ]
    for patterns in sets:
        assert all(patterns)
        selected = b"|".join(patterns[::max(len(patterns) // 11, 1)] + patterns[-2:])
        texts = [
            b"", b"X", b"shEheRS", b"ushershishers", b"her", b"he", b"ababaABABabx",
            b"abcdeabcdef", b"xabcdeabcdef!", b"AAaaaA", b"x\0X\0\xffx\0\0\xff",
            b"\x80\0\x7f", b"\xff\0\0", b"long-literal-12", selected, selected[::-1],
            b"?" * 257, bytes(range(256)), b"abcde", b".abcde.",
        ]
        for offset in [0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127]:
            texts.append(b"?" * offset + selected + b"!" * (128 - offset))
            texts.append(b"?" * offset + patterns[-1])
        yield patterns, texts


def source():
    def literal(values):
        return "&[" + ",".join('b"' + "".join(f"\\x{x:02x}" for x in v) + '"' for v in values) + "]"
    body = ["fn main() {"]
    for patterns, texts in cases():
        args = f"({literal(patterns)}, {literal(texts)})"
        body.append(f"automata{args};")
        if len(patterns) <= 64:
            body.append(f"packed_search{args};")
    body.append("}")
    return Path(__file__).with_name("aho_client.rs.in").read_bytes() + b"\n" + "\n".join(body).encode()


def hits(patterns, hay, folded):
    if folded:
        hay = hay.lower()
        patterns = [p.lower() for p in patterns]
    return [(index, lo, lo + len(p)) for lo in range(len(hay))
            for index, p in enumerate(patterns) if hay.startswith(p, lo)]


def order(hit, policy):
    index, lo, hi = hit
    if policy == 0:
        # Earliest end, then the current state before its suffix links.
        return hi, lo, index
    if policy == 1:
        return lo, index
    return lo, -hi, index


def select(all_hits, policy):
    end = 0
    for hit in sorted(all_hits, key=lambda h: order(h, policy)):
        if hit[1] >= end:
            yield hit
            end = hit[2]


def replace(text, chosen):
    out = bytearray()
    cursor = 0
    for i, lo, hi in chosen:
        out.extend(text[cursor:lo])
        out.append(i & 255)
        cursor = hi
    out.extend(text[cursor:])
    return out


def matches(tag, chosen):
    return (tag + "".join(f" {i} {lo} {hi}" for i, lo, hi in chosen)).encode()


def expected():
    for patterns, texts in cases():
        by_input = {(t, f): hits(patterns, t, f) for t in texts for f in (False, True)}
        for _, policy, folded, _ in product(range(3), range(3), (False, True), range(2)):
            for text in texts:
                all_hits = by_input[text, folded]
                chosen = list(select(all_hits, policy))
                yield matches("iter", chosen)
                if policy == 0:
                    yield matches("overlap", sorted(all_hits, key=lambda h: order(h, 0)))
                skip = int(len(text) >= 2)
                for anchored in (False, True):
                    inner = [h for h in all_hits if h[1] >= skip and h[2] <= len(text) - skip
                             and (not anchored or h[1] == skip)]
                    yield matches("find", list(select(inner, policy))[:1])
                yield b"replace" + b"".join(b" %d" % x for x in replace(text, chosen))
        if len(patterns) <= 64:
            for policy, _ in product((1, 2), range(4)):
                for text in texts:
                    yield matches("packed", select(by_input[text, False], policy))


def validate(output, lines):
    for i, (got, want) in enumerate(zip_longest(output.split(b"\n"), [*lines, b""]), 1):
        if got != want:
            raise ValueError(f"search output line {i}: {str(got)[:180]} expected {str(want)[:180]}")
