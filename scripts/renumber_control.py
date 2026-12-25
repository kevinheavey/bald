"""Carry block and local numbers in Lean proofs over to new control programs.

The control backend numbers blocks and locals in source order, so an unrelated
edit moves the numbers that the proofs cite. Align finds where each block and
local went. Proofs rewrites the numbers and reports the ones it cannot place.
renumber-aeneas-proofs.py is the command.
"""
import bisect
import collections
import difflib
import re

ROW = re.compile(r',\n(?=  (?:some|none))')
STRING = re.compile(r'("(?:[^"\\]|\\.)*")')
LOCAL = re.compile(r"(?<![\w'])_(\d+)(?!\w)")
FIELD = re.compile(r"(?<![\w'])_(\d+)\.(\d+)(?!\w)")
LIFETIME = re.compile(r"(?<=')\d+(?!\w)")
NUMBER = re.compile(r'(?<![\w.#])\d+(?!\w)')
ALIAS = re.compile(r'(?:data_|bool_)?fn_(\w+)$')


class Function:
    """One generated function: control rows, and typed writes if it has them."""

    def __init__(self):
        self.rows, self.data = [], []

    def text(self, block):
        return ''.join(t[block] + '\n' for t in (self.rows, self.data) if block < len(t))

    def contains(self, block, text):
        return text.replace('\\"', '"') in self.text(block).replace('\\"', '"')


def load(path):
    """The functions of a generated module, by alias."""
    found, chunks = {}, []
    rows = lambda body: [r.strip() for r in ROW.split(body[body.index('#[') + 2:body.rindex(']')].strip('\n')) if r.strip()]
    for m in re.finditer(r'^(?:private )?def (\w+) : [^\n]*:=(.*?)(?=\n(?:private )?def |\n\n|\Z)', path.read_text(), re.M | re.S):
        name, body = m[1], m[2]
        if re.match(r'(blocks|writes)\d+_\d+$', name):
            chunks += rows(body)
        elif name.startswith(('fn_', 'data_fn_')):
            f = found.setdefault(name.removeprefix('data_').removeprefix('fn_'), Function())
            if not chunks and '#[' in body:
                chunks = rows(body)
            if name.startswith('data_'):
                f.data = chunks
            else:
                f.rows = chunks
            chunks = []
    return found


def shape(row):
    """A row without locals, targets, lifetimes and closure numbers."""
    row = re.sub(r"'_?\d+(?:_\d+)*", "'L", row)
    row = LOCAL.sub('_R', FIELD.sub('_R.F', row))
    row = re.sub(r'#\d+', '#C', re.sub(r'\bbb\d+', 'bb', row))
    return ''.join(x if k % 2 else NUMBER.sub('N', x) for k, x in enumerate(STRING.split(row)))


def targets(row):
    """The blocks that a row leads to, in order."""
    k = row.rfind('], .jump ')
    if k >= 0:
        return [int(NUMBER.search(row, k)[0])]
    k = row.rfind('], .switch ')
    if k < 0:
        return []
    return [int(n) for i, x in enumerate(STRING.split(row[k:])) if i % 2 == 0 for n in NUMBER.findall(x)]


def locals_of(text):
    return [int(x) for x in LOCAL.findall(text)]


def matches(a, b):
    return difflib.SequenceMatcher(None, a, b, autojunk=False).get_matching_blocks()


class Same:
    """A function whose program did not change."""
    changed, retargeted = False, ()

    def __init__(self, function=None):
        self.old = self.new = function or Function()

    def block(self, n):
        return n

    def text(self, t):
        return t, ()

    def altered(self, n):
        return False


class Align:
    """Where the blocks and locals of one function went."""
    changed = True

    def __init__(self, old, new):
        self.old, self.new = old, new
        a, b = [shape(r) for r in old.rows], [shape(r) for r in new.rows]
        self.blocks = pc = {}
        for i, j, n in matches(a, b):
            for k in range(n):
                if 'some ⟨[]' not in a[i + k] and a[i + k] != 'none':
                    pc[i + k] = j + k
        self._follow_edges(a, b)
        used = set(pc.values())
        # Other rows without content sit beside a neighbour that is placed.
        for order, d in ((range(len(a)), 1), (range(len(a) - 1, -1, -1), -1)):
            for i in order:
                j = pc.get(i - d)
                if i not in pc and a[i] != 'none' and j is not None and 0 <= j + d < len(b) and j + d not in used and a[i] == b[j + d]:
                    pc[i] = j + d
                    used.add(j + d)
        self.edited = self._pair_edited(a, b)
        votes, fields, lifetimes = (collections.defaultdict(collections.Counter) for _ in range(3))
        for i, j in self.edited.items():
            x, y = self._steps(old.rows[i]), self._steps(new.rows[j])
            for u, v, n in matches([shape(z) for z in x], [shape(z) for z in y]):
                for k in range(n):
                    for p, q in zip(locals_of(x[u + k]), locals_of(y[v + k])):
                        votes[p][q] += 1
        for i, j in pc.items():
            x, y = old.rows[i], new.rows[j]
            for p, q in zip(locals_of(x), locals_of(y)):
                votes[p][q] += 1
            for p, q in zip(LIFETIME.findall(x), LIFETIME.findall(y)):
                lifetimes[p][q] += 1
            for (p, f), (_, g) in zip(FIELD.findall(x), FIELD.findall(y)):
                fields[int(p), int(f)][int(g)] += 1
        self.locals = {x: c.most_common(1)[0][0] for x, c in votes.items()}
        # Positions in tuples and closures, by the local that holds them.
        self.fields = {x: c.most_common(1)[0][0] for x, c in fields.items()}
        self.lifetimes = {x: c.most_common(1)[0][0] for x, c in lifetimes.items()}
        self.retargeted = [(i, j, u, pc[u], v) for i, j in sorted(pc.items())
                           for u, v in zip(targets(old.rows[i]), targets(new.rows[j])) if u in pc and pc[u] != v]

    def _follow_edges(self, a, b):
        """Rows without content are where the edges into them lead."""
        pc = self.blocks
        while True:
            votes = collections.defaultdict(collections.Counter)
            for i, j in pc.items():
                x, y = targets(self.old.rows[i]), targets(self.new.rows[j])
                if len(x) == len(y):
                    for u, v in zip(x, y):
                        if u not in pc and u < len(a) and v < len(b) and a[u] == b[v]:
                            votes[u][v] += 1
            used, before = set(pc.values()), len(pc)
            for u, c in sorted(votes.items()):
                (v, n), *rest = c.most_common(2)
                if v not in used and not (rest and rest[0][1] == n):
                    pc[u] = v
                    used.add(v)
            if len(pc) == before:
                return

    def _pair_edited(self, a, b):
        """Rows whose contents changed, paired by likeness between placed neighbours."""
        words = lambda row: re.findall(r'"(?:[^"\\]|\\.)*"|\.\w+', row)
        pc, out, used, i = self.blocks, {}, set(self.blocks.values()), 0
        while i < len(a):
            if i in pc or a[i] == 'none':
                i += 1
                continue
            k = i
            while k < len(a) and k not in pc and a[k] != 'none':
                k += 1
            gap = [j for j in range(pc.get(i - 1, -1) + 1, pc.get(k, len(b))) if j not in used and b[j] != 'none']
            for q in range(i, k):
                best = max(((difflib.SequenceMatcher(None, words(a[q]), words(b[j]), autojunk=False).ratio(), -abs(n - (q - i)), n)
                            for n, j in enumerate(gap)), default=(0, 0, 0))
                if best[0] >= .5:
                    out[q] = gap[best[2]]
                    used.add(out[q])
                    del gap[:best[2] + 1]
            i = k
        return out

    @staticmethod
    def _steps(row):
        return re.split(r', (?=\.(?:assign|call|drop|tag|check|mention) )|(?<=\]), (?=\.)', row)

    def block(self, n):
        return self.blocks.get(n, self.edited.get(n))

    def altered(self, n):
        return n in self.edited

    def text(self, t):
        """The text with its locals renumbered, and the locals that are gone."""
        gone = []

        def local(m):
            n = int(m[1])
            if n not in self.locals and n:
                gone.append(n)
            return f'_{self.locals.get(n, n)}'

        def field(m):
            return f'_{m[1]}.{self.fields.get((int(m[1]), int(m[2])), m[2])}'
        t = LIFETIME.sub(lambda m: self.lifetimes.get(m[0], m[0]), t)
        return LOCAL.sub(local, FIELD.sub(field, t)), tuple(gone)


def compare(old, new):
    """Alias -> Same or Align, and the aliases that are gone."""
    out = {}
    for k in old.keys() & new.keys():
        same = old[k].rows == new[k].rows and old[k].data == new[k].data
        out[k] = Same(new[k]) if same else Align(old[k], new[k])
    return out, sorted(old.keys() - new.keys())


# Lean source. This is only enough syntax to find brackets, names and numbers.
LEX = re.compile(r'''(?P<comment>/-(?:[^-]|-(?!/))*-/|--[^\n]*)|(?P<string>s?!?"(?:[^"\\]|\\.)*")|(?P<name>[A-Za-z_«][\w'!?»]*(?:\.[A-Za-z_][\w'!?]*)*)|(?P<number>\d+(?![\w]))|(?P<symbol>:=|=>|==|&&|\|\||\+\+|<-|←|[^\s])''')
DECLARATION = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|omit[^\n]*\n)\s*)*(?:def|theorem|lemma|abbrev|structure|inductive|instance|example|#guard|#eval|#print|namespace|section|end|open|set_option|variable|import|/-)', re.M)
NAME = re.compile(r"(?:def|theorem|lemma|abbrev)\s+([\w.'!?]+)")
PROGRAM = re.compile(r'(Table|Code|Program|Machine)\b')
KEYWORDS = {'do', 'then', 'else', 'if', 'fun', 'let', 'return', 'with', 'from', 'by', 'unless', 'throw', 'guard', 'in', 'for'}
# Parameters of the checking helpers that take a block number.
BLOCK_PARAMETERS = {'pc', 'lo', 'hi', 'yes', 'no', 'entry', 'atBlock', 'sensitive', 'stop', 'ok', 'error', 'empty', 'more', 'pcs', 'block', 'bb'}
OPEN, CLOSE = '([{⟨', ')]}⟩'


class Token:
    __slots__ = 'kind', 'text', 'start', 'end', 'index', 'up', 'unit'

    def __init__(self, m, index):
        self.kind, self.text, self.start, self.end, self.index = m.lastgroup, m[0], m.start(), m.end(), index


class Unit:
    """A top-level declaration."""

    def __init__(self, file, start, end):
        self.file, self.start, self.end, self.memo, self.lets, self.homes = file, start, end, None, None, None
        self.text = file.text[start:end]
        m = NAME.search(self.text.split(':=')[0])
        self.path = m[1].split('.') if m else []
        self.name = self.path[-1] if m else None
        self.parameters = []
        if m:
            head, depth = self.text[m.end():], 0
            stop = len(head)
            for i, c in enumerate(head):
                depth += (c in OPEN) - (c in CLOSE)
                if depth == 0 and c == ':':
                    stop = i
                    break
            for p in re.finditer(r'\(([^():]+) : ((?:[^()]|\([^()]*\))*)\)', head[:stop]):
                self.parameters += [(n, p[2].split(':=')[0].strip()) for n in p[1].split()]


class File:
    def __init__(self, name, text):
        self.name, self.text = name, text
        self.imports = re.findall(r'^import (\S+)', text, re.M)
        self.tokens, stack = [], []
        for m in LEX.finditer(text):
            t = Token(m, len(self.tokens))
            if t.kind == 'symbol' and t.text in CLOSE and stack:
                stack.pop()
            t.up = stack[-1] if stack else None
            if t.kind == 'symbol' and t.text in OPEN:
                stack.append(t.index)
            self.tokens.append(t)
        self.at = [t.start for t in self.tokens]
        cuts = [m.start() for m in DECLARATION.finditer(text)] + [len(text)]
        self.units = [Unit(self, a, b) for a, b in zip(cuts, cuts[1:])]
        for t in self.tokens:
            k = bisect.bisect_right(cuts, t.start) - 1
            t.unit = self.units[k] if 0 <= k < len(self.units) else None
        # The namespaces and opened names at each declaration.
        stack = [('', [])]
        for u in self.units:
            h = re.match(r'(namespace|section|end|open)\b[ \t]*([^\n]*)', u.text)
            if h and h[1] in ('namespace', 'section'):
                stack.append((h[2].strip() if h[1] == 'namespace' else '', []))
            elif h and h[1] == 'end' and len(stack) > 1:
                stack.pop()
            elif h and h[1] == 'open':
                stack[-1][1].extend(re.sub(r'\(.*?\)', '', re.sub(r'^scoped ', '', u.text[4:].strip())).split())
            u.namespace = [x for n, _ in stack for x in n.split('.') if x]
            u.full = u.namespace + u.path
            u.opens = [o.split('.') for _, names in stack for o in names]
        self.starts = [0] + [m.end() for m in re.finditer('\n', text)]
        self.indent = [len(x) - len(x.lstrip()) if x.strip() else None for x in text.split('\n')]

    def line(self, at):
        return bisect.bisect_right(self.starts, at) - 1

    def between(self, start, end):
        return self.tokens[bisect.bisect_left(self.at, start):bisect.bisect_left(self.at, end)]


class Item:
    """Something in a proof that the numbers alone do not settle."""

    def __init__(self, file, line, unit, text, functions, block=None, urgent=True):
        self.file, self.line, self.unit, self.text = file, line, unit, text
        self.functions, self.block, self.urgent = functions, block, urgent


class Proofs:
    """The proof files that read some generated modules.

    `texts` maps a Lean module to its source, and `programs` a generated module
    to the result of compare. A function is written (module, alias) here.
    """

    def __init__(self, texts, programs):
        self.programs = programs
        self.files = {n: File(n, t) for n, t in texts.items()}
        self.reach = {}
        for n in self.files:
            self._closure(n)
        self.declared, self.uses = collections.defaultdict(list), collections.defaultdict(list)
        for f in self.files.values():
            for u in f.units:
                if u.name:
                    self.declared[u.name].append(u)
        for f in self.files.values():
            for t in f.tokens:
                if t.kind == 'name':
                    for part in {t.text.split('.')[-1], t.text.split('.')[0]}:
                        if part in self.declared:
                            self.uses[part].append((f, t))
        self.busy, self.passed_memo, self.named_memo = set(), {}, {}

    def _closure(self, n):
        if n not in self.reach:
            self.reach[n] = set()
            if n in self.files:
                direct = self.files[n].imports
                self.reach[n] = set(direct).union(*(self._closure(i) for i in direct))
        return self.reach[n]

    def program(self, key):
        return self.programs[key[0]][key[1]] if key[0] else Same()

    # Which declaration a name means.

    def visible(self, f, name, unit=None):
        parts = name.split('.')
        found = self.declared.get(parts[-1], [])
        if found and unit is not None:
            if unit.homes is None:
                homes = [unit.namespace[:k] for k in range(len(unit.namespace), -1, -1)]
                homes += [h + o for o in unit.opens for h in list(homes)]
                unit.homes = set(map(tuple, homes))
            n = len(parts)
            found = [v for v in found if v.full[-n:] == parts and tuple(v.full[:-n]) in unit.homes]
        return [v for v in found if v.file is f or v.file.name in self.reach[f.name]]

    def method(self, f, t):
        """Declarations of a call, perhaps through a receiver."""
        out = self.visible(f, t.text, t.unit)
        if not out and '.' in t.text:
            out = [v for v in self.visible(f, t.text.split('.')[-1]) if len(v.path) > 1]
        return out

    def arguments(self, f, t):
        """The atoms and groups applied to a name, as token ranges."""
        out, i, tokens, home = [], t.index + 1, f.tokens, f.line(t.start)
        while i < len(tokens):
            x = tokens[i]
            line = f.line(x.start)
            if line != home and f.indent[line] <= f.indent[home]:
                break
            if x.kind == 'comment':
                i += 1
            elif x.kind == 'symbol' and x.text in OPEN:
                j = i + 1
                while j < len(tokens) and not (tokens[j].text in CLOSE and tokens[j].kind == 'symbol' and tokens[j].up == x.up):
                    j += 1
                out.append((i, min(j, len(tokens) - 1)))
                i = j + 1
            elif x.text == '.' and i + 1 < len(tokens) and tokens[i + 1].kind == 'name':
                out.append((i, i + 1))
                i += 2
            elif x.kind in ('name', 'number', 'string') and x.text not in KEYWORDS:
                out.append((i, i))
                i += 1
            else:
                break
        return out

    # Which generated functions a piece of text is about.

    def named(self, f, t):
        """The functions that a name stands for."""
        key = f.name, t.index
        if key not in self.named_memo:
            before = len(self.busy)
            found = self._named(f, t)
            if before:
                # Part of a cycle may be missing from this answer.
                return found
            self.named_memo[key] = found
        return self.named_memo[key]

    def _named(self, f, t):
        parts = t.text.split('.')
        for i, x in enumerate(parts):
            m = ALIAS.match(x)
            if m:
                found = [k for k in self.programs if k in self.reach[f.name] and m[1] in self.programs[k]]
                if i:
                    found = [k for k in found if parts[i - 1] == k] or found
                return {(k, m[1]) for k in found} or {('', m[1])}
        if t.unit:
            # A parameter stands for whatever its callers pass.
            names = [n for n, _ in t.unit.parameters]
            if parts[0] in names and PROGRAM.search(t.unit.parameters[names.index(parts[0])][1]):
                return self.passed(t.unit, names.index(parts[0]))
            found = self.bound(f, t, parts[0])
            if found:
                return found
        out = set()
        for k in range(len(parts), 0, -1):
            for u in self.visible(f, '.'.join(parts[:k]), t.unit):
                if u is not t.unit and not u.parameters and u.name != 'main' and re.search(
                        r':\s*(?:[\w.]*\.)?(Program|Table|Code|\w*(?:Fns|Programs|Functions|Closures|Tables))\b', u.text.split(':=')[0]):
                    for x in u.file.between(u.start, u.end):
                        if x.kind == 'name' and re.search(r'(?:^|\.|_)fn_\w+', x.text):
                            out |= self.named(u.file, x)
        return out

    def bound(self, f, t, name):
        """The functions read by the last `let` of a local name."""
        u = t.unit
        if u.lets is None:
            u.lets = [(set(re.findall(r'[\w\'!?]+', m[1])), u.start + m.start(2), u.start + m.end(2))
                      for m in re.finditer(r'\blet\s([^\n]*?)(?::=|←)([^\n]*)', u.text)]
        found = [(a, b) for names, a, b in u.lets if name in names and a < t.start - 1]
        if not found:
            return set()
        out = set()
        for x in f.between(*found[-1]):
            if x.kind == 'name' and re.search(r'(?:^|\.|_)fn_\w+', x.text):
                out |= self.named(f, x)
        return out

    def within(self, f, start, end):
        return set().union(*(self.named(f, t) for t in f.between(start, end) if t.kind == 'name'))

    def calls(self, u):
        for f, t in self.uses[u.name]:
            if t.unit is not u and (f is u.file or u.file.name in self.reach[f.name]):
                parts = t.text.split('.')
                if any(u in self.visible(f, '.'.join(parts[:k]), t.unit) for k in range(1, len(parts) + 1)):
                    yield f, t

    def passed(self, u, at):
        """The functions that callers pass as one parameter."""
        key = u, at
        if key in self.passed_memo:
            return self.passed_memo[key]
        if key in self.busy:
            return set()
        self.busy.add(key)
        out = set()
        for f, t in self.calls(u):
            given = self.arguments(f, t)
            if at < len(given):
                for x in f.tokens[given[at][0]:given[at][1] + 1]:
                    if x.kind == 'name':
                        out |= self.named(f, x)
        self.busy.discard(key)
        self.passed_memo[key] = out
        return out

    def callers(self, u):
        """The functions that callers of a declaration are about."""
        if u.memo is not None:
            return u.memo
        if u in self.busy or not u.name:
            return set()
        self.busy.add(u)
        out = set()
        for f, t in self.calls(u):
            given = set()
            for i, j in self.arguments(f, t):
                for x in f.tokens[i:j + 1]:
                    if x.kind == 'name':
                        given |= self.named(f, x)
            out |= given or self.around(f, t)
        self.busy.discard(u)
        u.memo = out
        return out

    def around(self, f, t):
        """The functions named in the smallest indented block around a token."""
        line, top, seen = f.line(t.start), f.line(t.unit.start) if t.unit else 0, None
        while line >= top:
            d = f.indent[line]
            if d is not None and (seen is None or d < seen):
                stop = line + 1
                while stop < len(f.indent) and (f.indent[stop] is None or f.indent[stop] > d):
                    stop += 1
                found = self.within(f, f.starts[line], f.starts[stop] if stop < len(f.starts) else len(f.text))
                if found:
                    return found
                seen = d
            line -= 1
        return self.callers(t.unit) if t.unit else set()

    def beside(self, f, t):
        """The function given before a token in the same application."""
        i = t.index - 1
        while i >= 0:
            x = f.tokens[i]
            if x.kind == 'symbol':
                if x.text in CLOSE:
                    i = x_open(f, i) - 1
                    continue
                if x.text in OPEN or x.text in ('&&', ':=', ';', '←', '||', ','):
                    return set()
            elif x.kind == 'name':
                if x.text in KEYWORDS:
                    return set()
                found = self.named(f, x)
                if found:
                    return found
            i -= 1
        return set()

    # Which numbers are blocks.

    def block_numbers(self, f):
        """Indices of the number tokens that name a block."""
        tokens, out, fields = f.tokens, set(), set()

        def every(i, j):
            out.update(x.index for x in tokens[i:j + 1] if x.kind == 'number')
        for t in tokens:
            i = t.index
            at = lambda d: tokens[i + d].text if 0 <= i + d < len(tokens) else ''
            kind = lambda d: tokens[i + d].kind if 0 <= i + d < len(tokens) else ''
            if t.kind == 'number':
                if at(1) == ',' and (at(-1) == '(' and (kind(2) in ('string', 'name') or at(2) in ('[', '(')) or at(-1) == '⟨' and kind(2) == 'string'):
                    out.add(i)
                elif at(-1) in ('==', '=', '!=') and at(-2) == 'pc':
                    out.add(i)
                elif at(-1) == ',' and kind(-2) == 'string' and at(-3) == '(' and at(1) == ')':
                    out.add(i)
                elif at(-1) == '[' and at(1) == ']' and kind(-2) == 'name' and tokens[i - 2].end == tokens[i - 1].start:
                    out.add(i)
                elif at(-1) == '|':
                    line = f.line(t.start)
                    above = re.findall(r'\bmatch (\w+)', f.text[f.starts[max(line - 60, 0)]:t.start])
                    if above and above[-1] == 'pc':
                        out.add(i)
            elif t.kind == 'name':
                last = t.text.split('.')[-1]
                if last in ('entry', 'stop') and at(1) == ':=':
                    for a, b in self.arguments(f, tokens[i + 1])[:1]:
                        every(a, b)
                    continue
                if last == 'switch':
                    for a, b in self.arguments(f, t):
                        for x in tokens[a:b + 1]:
                            before = tokens[x.index - 1].text
                            if x.kind == 'number' and (before == 'some' or before == ',' and tokens[x.index - 2].kind in ('string', 'name')):
                                out.add(x.index)
                    continue
                if last in ('edge?', 'row?', 'jump'):
                    forms = [[('pc', 'Nat')]]
                elif last == 'branch' and at(-1) == '.':
                    forms = [[('condition', 'Arg'), ('yes', 'Nat'), ('no', 'Nat')]]
                elif last == 'at?':
                    forms = [[('t', 'Table'), ('pc', 'Nat'), ('place', 'String')]]
                else:
                    forms = [u.parameters for u in self.method(f, t) if u.parameters]
                    # A local helper has no types: `let put := fun pc dst =>`.
                    if not forms and t.unit and (local := re.search(
                            rf"\blet {re.escape(t.text)} := fun ((?:[\w'!?]+ )+)=>", t.unit.text)):
                        for (a, b), n in zip(self.arguments(f, t), local[1].split()):
                            if n in BLOCK_PARAMETERS and a == b:
                                every(a, b)
                given = self.arguments(f, t) if forms else []
                for form in forms:
                    # A dotted call supplies the receiver.
                    receiver = '.' in t.text and PROGRAM.search(form[0][1])
                    for skip in (1, 0) if receiver else (0,):
                        fits = {'number': 'Nat', 'string': 'String'}
                        if all(fits.get(tokens[a].kind, '') in kinds for (a, _), (_, kinds) in zip(given, form[skip:])):
                            for (a, b), (n, kinds) in zip(given, form[skip:]):
                                if n in BLOCK_PARAMETERS and 'Nat' in kinds or kinds == 'List Nat' and any(k == 'Program' for _, k in form):
                                    every(a, b)
                            break
                    # The parameter `slots` lists fields of a structure by position.
                    named = [n for n, _ in form]
                    if 'slots' in named and len(given) == len(form):
                        a, b = given[named.index('slots')]
                        fields.update(x.index for x in tokens[a:b + 1] if x.kind == 'number' and tokens[x.index - 1].text == '(')
        return out - fields

    # Rewriting.

    def affected(self):
        """The files that can cite a changed program: its readers, and the
        value names and helpers that they import."""
        changed = {k for k, v in self.programs.items() if any(p.changed for p in v.values())}
        readers = [n for n in self.files if changed & self.reach[n]]
        names = set(readers).union(*(self.reach[n] for n in readers))
        return [f for n, f in self.files.items() if n in names]

    def run(self):
        """The new text of each file, and the items that need a decision."""
        out, items = {}, []
        for f in self.affected():
            edits, found = Rewrite(self, f).run()
            pieces, at = [], 0
            for a, b, v in edits:
                pieces += [f.text[at:a], v]
                at = b
            out[f.name] = ''.join(pieces) + f.text[at:]
            items += found
        return out, items


def x_open(f, i):
    """The index of the bracket that a closing bracket matches."""
    up = f.tokens[i].up
    j = i - 1
    while j >= 0 and not (f.tokens[j].kind == 'symbol' and f.tokens[j].text in OPEN and f.tokens[j].up == up):
        j -= 1
    return j


class Rewrite:
    """Renumber one file."""

    def __init__(self, proofs, f):
        self.p, self.f = proofs, f
        self.blocks = proofs.block_numbers(f)
        self.memo, self.items, self.orphans = {}, [], []

    def add(self, t, text, functions, block=None, urgent=True):
        self.items.append(Item(self.f.name, self.f.line(t.start) + 1, t.unit, text, sorted(functions), block, urgent))

    def site(self, t):
        """The block number that a token is written beside, as in (12, "_3", ...)."""
        tokens = self.f.tokens
        if t.kind == 'number':
            return t
        u = t.up
        while u is not None:
            if tokens[u].text in '(⟨' and tokens[u + 1].index in self.blocks and tokens[u + 2].text == ',':
                return tokens[u + 1]
            u = tokens[u].up
        return tokens[t.index - 1] if t.index - 1 in self.blocks else None

    def claim(self, t):
        """The string that a block is said to contain, if t is its number."""
        tokens = self.f.tokens
        x = tokens[t.index + (2 if tokens[t.index + 1].text == ',' else 1)] if t.index + 2 < len(tokens) else t
        return plain(x.text) if x.kind == 'string' else None

    def fits(self, key, t):
        old, n = self.p.program(key).old, self.site(t)
        if n is None:
            return False
        text = plain(t.text) if t.kind == 'string' else self.claim(t)
        return text is not None and old.contains(int(n.text), text)

    def functions(self, t):
        p, f = self.p, self.f
        found, u = p.beside(f, t), t.up
        while not found and u is not None:
            found, u = p.beside(f, f.tokens[u]), f.tokens[u].up
        if not found:
            key = f.line(t.start), t.up
            if key not in self.memo:
                self.memo[key] = p.around(f, t)
            found = self.memo[key]
        if len(found) < 2 or len({self.moved(k, t) for k in found}) == 1:
            return found
        good = {k for k in found if self.fits(k, t)}
        if len(good) == 1:
            return good
        # The entries of one list are about one function.
        u = t.up
        while u is not None:
            near = []
            for x in f.tokens[u + 1:u + 400]:
                if x.up == f.tokens[u].up:
                    break
                if x.index in self.blocks and self.claim(x):
                    near.append(x)
            if near:
                good = {k for k in found if all(self.fits(k, x) for x in near)}
                if len(good) == 1:
                    return good
            u = f.tokens[u].up
        return found

    def moved(self, key, t):
        q = self.p.program(key)
        return q.block(int(t.text)) if t.kind == 'number' else q.text(t.text)

    def breaks(self, t):
        """Is this the site of a deliberate break?"""
        f, i = self.f, t.index
        if i and f.tokens[i - 1].text.split('.')[-1] in ('edit', 'redirect'):
            return True
        u = t.up
        while u is not None:
            if any(x.text == 'rejectChanges' for x in f.tokens[max(u - 40, 0):u] if x.up == f.tokens[u].up and x.unit is t.unit and f.line(x.start) >= f.line(f.tokens[u].start) - 3):
                return True
            u = f.tokens[u].up
        return False

    def intact(self, q, t, n, new):
        """Is what the break replaces still there?"""
        claim = self.claim(t)
        if claim is None:
            before, after = targets(q.old.rows[n]), targets(q.new.rows[new])
            return bool(before) and [q.block(b) for b in before] == after
        old, now = write(q.old, n, claim), write(q.new, new, q.text(claim)[0])
        return old is not None and now is not None and q.text(old)[0] == now

    def follows(self):
        """How many cited blocks have the cited text only in the old, or only in the new, program."""
        old = new = 0
        for i in sorted(self.blocks):
            t = self.f.tokens[i]
            claim = self.claim(t) if t.unit else None
            if claim:
                found = [q for q in map(self.p.program, self.p.beside(self.f, t) or self.p.around(self.f, t)) if q.changed]
                a, b = any(q.old.contains(int(t.text), claim) for q in found), any(q.new.contains(int(t.text), claim) for q in found)
                old, new = old + (a and not b), new + (b and not a)
        return old, new

    def run(self):
        edits, spoken = [], collections.defaultdict(list)
        for t in self.f.tokens:
            if t.unit is None:
                continue
            if t.kind == 'number':
                new = self.number(t, spoken) if t.index in self.blocks else self.unknown(t)
            elif t.kind in ('string', 'comment') and (LOCAL.search(t.text) or LIFETIME.search(t.text)):
                new = self.string(t)
            else:
                continue
            if new is not None and new != t.text:
                edits.append((t.start, t.end, new))
        self.branches(spoken)
        if self.orphans:
            lines = sorted({self.f.line(t.start) + 1 for t in self.orphans})
            some = ', '.join(map(str, lines[:20])) + (', ...' if len(lines) > 20 else '')
            self.add(self.orphans[0], f'left alone, as nothing says which function the names on these lines are about: {some}', (), urgent=False)
        return edits, self.items

    def number(self, t, spoken):
        found, n = self.functions(t), int(t.text)
        if not found:
            return None
        places = {self.p.program(k).block(n) for k in found}
        if len(places) > 1:
            self.add(t, f'block {n} belongs to one of these functions, and they moved it to different places', found, n)
            return None
        new, key = places.pop(), sorted(found)[0]
        if new is None:
            self.add(t, f'block {n} has no counterpart', found, n)
            return None
        for k in found:
            spoken[k, t.unit].append(t)
        q = self.p.program(key)
        if len(found) == 1 and q.altered(n):
            claim = self.claim(t)
            if self.breaks(t) and not self.intact(q, t, n, new):
                self.add(t, f'a deliberate break is at block {n}, now {new}, whose contents changed', found, n)
            elif claim and q.old.contains(n, claim) and not q.new.contains(new, q.text(claim)[0]):
                self.add(t, f'block {n}, now {new}, no longer contains "{claim}"', found, n)
            else:
                self.add(t, f'the contents of block {n}, now {new}, changed', found, n, False)
        return str(new)

    def string(self, t):
        found = self.functions(t) if t.kind == 'string' else self.p.around(self.f, t)
        if not found and t.kind == 'comment':
            units = self.f.units
            k = units.index(t.unit) + 1
            if k < len(units):
                found = self.p.within(self.f, units[k].start, units[k].end) or self.p.callers(units[k])
        if not found:
            if t.kind == 'string' and any(k in self.p.reach[self.f.name] and any(p.changed for p in v.values()) for k, v in self.p.programs.items()):
                self.orphans.append(t)
            return None
        texts = {self.p.program(k).text(t.text) for k in found}
        if len(texts) > 1:
            self.add(t, f'{t.text[:80]} belongs to one of these functions, and they renumbered it differently', found,
                     self.beside_number(t), t.kind == 'string')
            return None
        new, gone = texts.pop()
        if gone:
            self.add(t, 'no counterpart for ' + ', '.join(f'_{x}' for x in gone), found, self.beside_number(t), t.kind == 'string')
        return new

    def beside_number(self, t):
        n = self.site(t) if t.kind == 'string' else None
        return int(n.text) if n else None

    def unknown(self, t):
        """Mention a number of unknown meaning if it could be a block that moved."""
        tokens, i = self.f.tokens, t.index
        if not t.unit.name or i < 2 or i + 1 >= len(tokens):
            return
        before = tokens[i - 1]
        if before.text not in (',', '[', '(') and tokens[i + 1].text not in (',', ']', ')') or before.text in ('.', ':=') or before.text == ',' and tokens[i - 2].kind == 'string':
            return
        if before.kind == 'name' and tokens[i - 2].text == '.':
            return
        n = int(t.text)
        found = {k for k in self.p.around(self.f, t) if self.p.program(k).changed and n < len(self.p.program(k).old.rows)
                 and self.p.program(k).old.rows[n] != 'none' and self.p.program(k).block(n) != n}
        if found:
            to = ' or '.join(sorted({str(self.p.program(k).block(n)) for k in found}))
            self.add(t, f'{n} was left alone, but if it is a block it is now {to}', found, n, False)

    def branches(self, spoken):
        for (key, _), tokens in spoken.items():
            q = self.p.program(key)
            for i, j, old, moved, now in q.retargeted:
                sources = [t for t in tokens if int(t.text) == i]
                ends = [t for t in tokens if int(t.text) == old]
                if sources and ends:
                    line = self.f.line
                    near = [t for t in sources if any(line(t.start) == line(e.start) for e in ends)]
                    self.add((near or sources)[0], f'block {i}, now {j}, led to {old}, now {moved}. It leads to {now} instead', {key}, i, bool(near))


def write(function, block, place):
    """The only value that a block writes to a place."""
    row = function.data[block] if block < len(function.data) else ''
    found = [w for w in re.split(r', (?=⟨")', row.strip().removeprefix('some [').removesuffix(']')) if w.startswith(f'⟨"{place}", ')]
    return found[0] if len(found) == 1 else None


def plain(text):
    return text.lstrip('s!').strip('"')
