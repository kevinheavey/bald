"""Controls for the build IDs in system_link_output.own_note."""

import struct
import unittest

from system_link_output import check_ids


def note(fill):
    return struct.pack("<III4s", 4, 20, 3, b"GNU") + bytes([fill])*20


def row(name, offset, size):
    return f"  [ {offset//36+1}] {name} NOTE {0x400200+offset:016x} {offset:06x} {size:06x} 00   A  0   0  4"


class BuildIds(unittest.TestCase):
    def test_joined(self):
        inputs = [(".note.bald.build-id..", 90), (".note.bald.build-id", 91)]
        a, b, own = note(90), note(91), note(1)

        def check(data):
            return check_ids(data, row(".notes", 0, len(data)), inputs, True, "longer")

        self.assertEqual(check(a+own+b), 1)
        for bad in (a+b, a+own, a+b+own+own, a+b+b, a+a+own, a+b+note(0), a+b+own[:-1], a+note(92)+own):
            with self.subTest(data=bad), self.assertRaises(AssertionError):
                check(bad)

    def test_blank(self):
        inputs = [(".note.bald.build-id", 0)]
        blank, own = note(0), note(1)
        joined = row(".notes", 0, 72)
        self.assertEqual(check_ids(blank+own, joined, inputs, True, "blank"), 1)
        self.assertEqual(check_ids(own+blank, joined, inputs, True, "blank"), 0)
        for bad in (own+own, blank+blank, note(90)+own):
            with self.assertRaises(AssertionError):
                check_ids(bad, joined, inputs, True, "blank")

    def test_rows(self):
        inputs = [(".note.other", 90)]
        data = note(90)+note(1)
        joined = row(".notes", 0, 72)
        separate = row(".note.other", 0, 36)+"\n"+row(".note.gnu.build-id", 36, 36)
        check_ids(data, separate, inputs, False, "other")
        extra = "  [ 3] .note.stapsdt NOTE 0000000000000000 000048 000024 00      0   0  4"
        check_ids(data+note(1), separate+"\n"+extra, inputs, False, "other")
        for bad in (joined.replace("NOTE", "PROGBITS"), joined.replace(" A ", " WA "), joined.replace(" A ", "   "), joined+" junk",
                    joined.replace("000048", "00004g"), row(".notes", 0, 73), row(".notes.extra", 0, 72),
                    joined+"\n"+joined, separate, row(".notes", 0, 36)+"\n"+row(".other", 36, 36)):
            with self.subTest(row=bad), self.assertRaises(AssertionError):
                check_ids(data, bad, inputs, True, "other")
        for bad in (joined, separate.replace("NOTE", "PROGBITS"), separate.replace("gnu", "bad")):
            with self.assertRaises(AssertionError):
                check_ids(data, bad, inputs, False, "other")


if __name__ == "__main__":
    unittest.main()
