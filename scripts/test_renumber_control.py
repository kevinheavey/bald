#!/usr/bin/env python3
"""Tests for the renumbering of Lean proofs that cite generated blocks and locals."""
import unittest

import renumber_control as rc


def function(rows):
    """A function from (step, exit, writes) rows, with _N locals in the text."""
    f = rc.Function()
    f.rows = [f'some ⟨[{s}], {e}⟩' if s is not None else 'none' for s, e, _ in rows]
    f.data = [f'some [{w}]' for _, _, w in rows]
    return f


OLD = [('.assign "_3" "copy _1.size"', '.jump 1', '⟨"_3", .use (.copy "_1.size" .u64)⟩'),
       ('.call "_4" "crate::open(move _3)"', '.jump 2', '⟨"_4", .call "crate::open" [(.move "_3" .u64)]⟩'),
       ('.assign "_5" "copy _4.0"', '.switch (.value "move _5") [("true", 3)] (some 4)', '⟨"_5", .use (.copy "_4.0" .bool)⟩'),
       ('.call "_0" "crate::write(move _4)"', '.ret', '⟨"_0", .call "crate::write" [(.move "_4" .other)]⟩'),
       ('.call "_0" "crate::fail(copy _3)"', '.ret', '⟨"_0", .call "crate::fail" [(.copy "_3" .u64)]⟩')]
# A new first block and local move everything by one.
MOVED = [('.call "_2" "crate::trace()"', '.jump 1', '⟨"_2", .call "crate::trace" []⟩'),
         ('.assign "_4" "copy _1.size"', '.jump 2', '⟨"_4", .use (.copy "_1.size" .u64)⟩'),
         ('.call "_5" "crate::open(move _4)"', '.jump 3', '⟨"_5", .call "crate::open" [(.move "_4" .u64)]⟩'),
         ('.assign "_6" "copy _5.0"', '.switch (.value "move _6") [("true", 4)] (some 5)', '⟨"_6", .use (.copy "_5.0" .bool)⟩'),
         ('.call "_0" "crate::write(move _5)"', '.ret', '⟨"_0", .call "crate::write" [(.move "_5" .other)]⟩'),
         ('.call "_0" "crate::fail(copy _4)"', '.ret', '⟨"_0", .call "crate::fail" [(.copy "_4" .u64)]⟩')]

HELPERS = '''import Gen
def writes (t : Table) (entries : List Definition) : Bool := true
def rejectChanges (t : Table) (accept : Table → Bool) (edits : List Definition) : IO Unit := pure ()
def step (c : Program) (pc : Nat) (stop : Nat) (count : Nat) : Bool := true
'''


def renumber(proof, new=MOVED, others=None, old=OLD):
    programs = {'Gen': {'main': rc.compare({'main': function(old)}, {'main': function(new)})[0]['main']} | (others or {})}
    out, items = rc.Proofs({'Helpers': HELPERS, 'Proof': 'import Helpers\n' + proof}, programs).run()
    return out['Proof'].removeprefix('import Helpers\n'), items


def urgent(items):
    return [i.text for i in items if i.urgent]


class Numbers(unittest.TestCase):
    def test_blocks_and_locals_move(self):
        text, items = renumber('def a := writes data_fn_main [(1,"_4",.call "crate::open" [.move "_3" .u64])]\n')
        self.assertEqual(text, 'def a := writes data_fn_main [(2,"_5",.call "crate::open" [.move "_4" .u64])]\n')
        self.assertEqual(urgent(items), [])

    def test_counts_stay(self):
        text, items = renumber('def a := step fn_main 1 3 1\n')
        self.assertEqual(text, 'def a := step fn_main 2 4 1\n')
        self.assertEqual(urgent(items), [])

    def test_field_positions_stay(self):
        text, items = renumber('def fields (pc : Nat) (t : Table) (slots : List (Nat × String × Arg)) : Bool := true\n'
                               'def a := fields 1 data_fn_main [(1,"size",.move "_3" .u64)]\n')
        self.assertTrue(text.endswith('def a := fields 2 data_fn_main [(1,"size",.move "_4" .u64)]\n'), text)
        self.assertEqual(urgent(items), [])

    def test_local_helper(self):
        """The first number is a block by the name of its parameter, and the second one a count."""
        text, items = renumber('def a :=\n  let put := fun pc name count =>\n    writes data_fn_main [(pc,name,count)]\n  put 1 "_4" 1\n')
        self.assertTrue(text.endswith('  put 2 "_5" 1\n'), text)
        self.assertEqual(urgent(items), [])

    def test_unknown_numbers_are_mentioned(self):
        text, items = renumber('def a := [(1,2,3)].all fun x => at? data_fn_main x.1 "_4"\n')
        self.assertIn('[(1,2,3)]', text)
        self.assertIn('1 was left alone, but if it is a block it is now 2', [i.text for i in items])

    def test_value_names_that_the_reader_imports(self):
        programs = {'Gen': rc.compare({'main': function(OLD)}, {'main': function(MOVED)})[0]}
        names = 'def value : String → Nat\n  | "_4" => 1\n  | _ => 0\n'
        proof = 'import Gen\nimport Names\ndef a := run fn_main value\n'
        out, _ = rc.Proofs({'Names': names, 'Proof': proof}, programs).run()
        self.assertIn('| "_5" => 1', out['Names'])

    def test_edges(self):
        text, _ = renumber('def a := fn_main.edge? 2 == some (.branch (.move "_5" .bool) 3 4)\n')
        self.assertEqual(text, 'def a := fn_main.edge? 3 == some (.branch (.move "_6" .bool) 4 5)\n')

    def test_function_from_caller(self):
        text, _ = renumber('def held (t : Table) := writes t [(3,"_0",.call "crate::write" [.move "_4" .other])]\n'
                           'def a := held data_fn_main\n')
        self.assertIn('(4,"_0",.call "crate::write" [.move "_5" .other])', text)

    def test_each_parameter_has_its_own_function(self):
        other = {'other': rc.Same(function(OLD))}
        text, items = renumber('def pair (x y : Table) := writes x [(1,"_4",.other "a")] && writes y [(1,"_4",.other "a")]\n'
                               'def a := pair data_fn_main data_fn_other\n', others=other)
        self.assertIn('writes x [(2,"_5",.other "a")] && writes y [(1,"_4",.other "a")]', text)
        self.assertEqual(urgent(items), [])

    def test_unchanged_function(self):
        proof = 'def a := writes data_fn_main [(1,"_4",.other "x")]\n'
        programs = {'Gen': rc.compare({'main': function(OLD)}, {'main': function(OLD)})[0]}
        self.assertEqual(rc.Proofs({'Helpers': HELPERS, 'Proof': 'import Helpers\n' + proof}, programs).run(), ({}, []))


class Decisions(unittest.TestCase):
    def test_removed_block(self):
        new = [OLD[0], ('.assign "_4" "const 1u8"', '.jump 2', '⟨"_4", .use (.int .u8 1)⟩'), *OLD[2:]]
        proof = 'def a := writes data_fn_main [(1,"_4",.call "crate::open" [.move "_3" .u64])]\n'
        new[1] = ('.drop "_9"', '.jump 2', '')
        text, items = renumber(proof, new)
        self.assertTrue(urgent(items))
        self.assertIn('(1,', text)

    def test_ambiguous_function(self):
        other = {'other': rc.Same(function(OLD))}
        text, items = renumber('def a := step (if true then fn_main else fn_other) 1 1 0\n'
                               'def b := (fn_main, fn_other, (1,"_4"))\n', others=other)
        self.assertIn('(1,"_4")', text)
        self.assertTrue(any('belongs to one of these functions' in x for x in urgent(items)))

    def test_branch_that_leads_elsewhere(self):
        new = [*MOVED[:3], (MOVED[3][0], '.switch (.value "move _6") [("true", 5)] (some 4)', MOVED[3][2]), *MOVED[4:]]
        _, items = renumber('def a := fn_main.edge? 2 == some (.branch (.move "_5" .bool) 3 4)\n', new)
        self.assertTrue(any('instead' in x for x in urgent(items)))

    def test_deliberate_break_on_changed_write(self):
        new = [MOVED[0], MOVED[1], ('.assign "_7" "copy _1.0", .call "_5" "crate::open(move _4, move _7)"', '.jump 3',
                                    '⟨"_7", .use (.copy "_1.0" .bool)⟩, ⟨"_5", .call "crate::open" [(.move "_4" .u64), (.move "_7" .bool)]⟩'), *MOVED[3:]]
        proof = 'def a := rejectChanges data_fn_main held [(1,"_4",.other "x")]\n'
        _, items = renumber(proof, new)
        self.assertTrue(any('deliberate break' in x for x in urgent(items)), [i.text for i in items])

    def test_deliberate_break_on_kept_write(self):
        new = [MOVED[0], MOVED[1], ('.assign "_7" "copy _1.0", ' + MOVED[2][0], '.jump 3', '⟨"_7", .use (.copy "_1.0" .bool)⟩, ' + MOVED[2][2]), *MOVED[3:]]
        text, items = renumber('def a := rejectChanges data_fn_main held [(1,"_4",.other "x")]\n', new)
        self.assertIn('(2,"_5",', text)
        self.assertEqual(urgent(items), [])


class Repeat(unittest.TestCase):
    def test_tells_versions_apart(self):
        proof = 'def a := writes data_fn_main [(1,"crate::open",.other "x")]\n'
        programs = {'Gen': rc.compare({'main': function(OLD)}, {'main': function(MOVED)})[0]}
        for text, want in (proof, (1, 0)), (renumber(proof)[0], (0, 1)):
            p = rc.Proofs({'Helpers': HELPERS, 'Proof': 'import Helpers\n' + text}, programs)
            self.assertEqual(rc.Rewrite(p, p.files['Proof']).follows(), want)


if __name__ == '__main__':
    unittest.main()
