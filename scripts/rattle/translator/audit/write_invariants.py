# /// script
# dependencies = ["z3-solver==4.15.4.0"]
# ///
"""Check inductive steps for partitioning and rank scatter on a 64-bit target.

These are mathematical lemmas. They assume the input slice is valid, split
operations and arithmetic succeed, workers obey the partition, all writes
join, and the OR bitmap reflects exactly the input. They do not model Rust
references, destructors, allocation, Rayon or memory ordering. See the
accompanying differential client for implementation checks.
"""
from hashlib import sha256
from pathlib import Path

from z3 import (And, BitVec, BitVecVal, Extract, If, Ints, LShR, Not, Or, Solver,
                Sum, sat, simplify, unsat)

MAX = (1 << 64) - 1


def check(label, domain, claim, *, counterexample=False):
    solver = Solver()
    solver.set(timeout=30000)
    solver.add(*domain)
    if solver.check() != sat:
        raise ValueError(f"{label} has inconsistent premises or timed out")
    solver.add(Not(claim))
    result = solver.check()
    if result != (sat if counterexample else unsat):
        raise ValueError((label, result, solver.model() if result == sat else solver.reason_unknown()))
    print(label, "counterexample found" if counterexample else "proved")


def partitions():
    # [base,base+done) has been assigned once. Splitting the remaining
    # suffix transfers exactly [base+done,base+done+n) to the next job.
    base, cap, total, done, n, i = Ints("base cap total done n i")
    domain = [base >= 0, cap <= MAX, total >= 0, total <= cap - base, done >= 0,
              done <= total, n >= 0, n <= total - done]
    first = base + done
    end = first + n
    check("bounded split and publication", domain,
          And(base <= first, first <= end, end <= base + total, base + total <= cap))
    assigned = And(base <= i, i < first)
    piece = And(first <= i, i < end)
    check("no gaps or aliases", domain, And(Not(And(assigned, piece)),
          Or(assigned, piece) == And(base <= i, i < end)))
    check("overlapping split", domain, Not(And(assigned, i >= first - 1, i < end)), counterexample=True)
    check("missing capacity check", [base >= 0, cap >= base, cap <= MAX, total > 0, total <= MAX],
          base + total <= cap, counterexample=True)
    # Even when Rust's release sum wrapped (ZSTs), successfully consuming
    # all parts via checked splits forces the *mathematical* sum to fit.
    count, wraps = Ints("count wraps")
    check("completed splits exclude wrapped length", [total >= 0, total <= MAX, count >= 0,
          count <= total, wraps >= 0, count == total + wraps * (MAX + 1)],
          And(wraps == 0, count == total))


def pages():
    # The allocation is in the ordinary x86-64 user address range. The
    # extra run of headroom permits rounding the end up without wrapping.
    base, size, run, k, p = Ints("base size run k p")
    page = 4096
    width = 256 << 10
    end = base + size
    first = (base + page - 1) / page * page
    domain = [0 < base, size >= 2 * page, end <= MAX - width]

    def step(job, index, address):
        at = job * width
        return And(first / width <= job, job < (end + width - 1) / width, index >= 0,
                   address == If(at >= first, at, first) + index * page,
                   address < (job + 1) * width, address < end)

    inside = And(base <= p, p < end, p % page == 0)
    check("volatile addresses in bounds", [*domain, step(run, k, p)],
          And(inside, p + page <= MAX, (run + 1) * width <= MAX))
    owner = p / width
    start = If(owner * width >= first, owner * width, first)
    check("every page start covered", [*domain, inside], step(owner, (p - start) / page, p))
    other, j = Ints("other j")
    check("different jobs cannot touch the same byte", [*domain, step(run, k, p), step(other, j, p)],
          And(run == other, k == j))
    check("floor instead of ceiling", [*domain, step(run, k, p)],
          run < end / width, counterexample=True)


def bits(value):
    return [If(Extract(i, i, value) == 1, 1, 0) for i in range(64)]


def ranks():
    # Decompose each 64-bit word exactly as ordinal_rank does. Check the
    # exclusive mask for every possible position, for all 2^64 words.
    word = BitVec("word", 64)
    one = BitVecVal(1, 64)
    marks = bits(word)
    population = Sum(marks)
    masks, insertions = [], []
    for bit in range(64):
        below = word & ((one << bit) - one)
        masks.append(Sum(bits(below)) == Sum(marks[:bit]))
        after = word | (one << bit)
        insertions.append(Sum(bits(after)) == population + 1 - marks[bit])
    check("exclusive mask counts exactly preceding marks", [], simplify(And(*masks)))
    check("fetch_or adds precisely the missing mark", [], simplify(And(*insertions)))
    # For a prefix of marked positions, rank is the number of prior
    # ones. Its image starts empty. A zero changes nothing. A one adds
    # exactly the next index. The recurrence also applies across words.
    prefix, marked, size, index = Ints("prefix marked size index")
    step = [0 <= prefix, prefix <= size, size < MAX, Or(marked == 0, marked == 1)]
    prior = And(0 <= index, index < prefix)
    new = And(marked == 1, index == prefix)
    check("rank bijection induction", step, And(prefix + marked <= size + 1,
          Not(And(prior, new)), Or(prior, new) == And(index >= 0, index < prefix + marked)))
    check("inclusive rank leaves a hole", step,
          Or(prior, And(marked == 1, index == prefix + marked)) ==
          And(index >= 0, index < prefix + marked), counterexample=True)

    # The starts loop uses local counts. After any prefix of the block
    # its running value is the global rank plus that prefix population.
    rank, local, count, items, duplicates = Ints("rank local count items duplicates")
    check("word and block offsets", [rank >= 0, local >= 0, local + population <= count,
          rank + count <= MAX], And(rank + local + population <= rank + count,
          rank + local + population == rank + (local + population)))
    # A fetch_or adds either one bit or zero if the bit already existed.
    # duplicates counts repeat insertions after the first, in any order.
    accounting = [count >= 0, duplicates >= 0, items == count + duplicates, items <= MAX]
    check("duplicate accounting step", [*accounting, items < MAX, Or(marked == 0, marked == 1)],
          And(count + 1 - marked + (duplicates + marked) == items + 1,
              count + 1 - marked <= MAX, duplicates + marked <= MAX))
    check("population validation", [*accounting, count == items], duplicates == 0)
    check("missing duplicate rejection", accounting, duplicates == 0, counterexample=True)
    # Out-of-bitmap keys fail the indexed access. For keys in the last
    # partial word, a zero shifted suffix excludes every padding key.
    check("padding validation", [], And(*[
        (LShR(word, shift) == 0) == (Extract(63, shift, word) == 0) for shift in range(1, 64)]))
    check("missing padding rejection", [], LShR(word, 1) == 0, counterexample=True)


if __name__ == "__main__":
    # Fail closed on source changes. These are manually transcribed
    # lemmas, independent of the generated code and of compiler proofs.
    source = Path(__file__).resolve().parents[4] / "crates/bald-parallel-write/src/lib.rs"
    if sha256(source.read_bytes()).hexdigest() != "26e6fe7eae04a9adf7496a74f5b197774ad232c3117e81efe2e2e84514321d7c":
        raise ValueError("review the write, rank and prefault invariants against the updated source")
    partitions()
    pages()
    ranks()
    import write_clients
    write_clients.verify(check, MAX)
