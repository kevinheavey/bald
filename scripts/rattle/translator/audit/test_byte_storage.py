"""A zero-size address difference still invalidates a storage comparison."""
import unittest

import byte_storage


class Storage(unittest.TestCase):
    def test_no_address_or_capacity_normalization(self):
        row = b"array 0 true true 0 0 0 0 0\n"
        original = row * 21
        self.assertEqual(byte_storage.differences(original, original), [])
        other = original.replace(b"true true", b"false false", 1).replace(b"0 0 0 0 0\n", b"8 0 8 8 0\n", 1)
        change, = byte_storage.differences(original, other)
        self.assertEqual(change, dict(case="array", length=0, rust_and_rattle=dict(
            same_address=["true", "false"], independent_address_equal=["true", "false"],
            to_vec=["0", "8"], cow_into_owned=["0", "8"], cow_to_mut=["0", "8"])))
        for bad in [original[:-1], original + row, original.replace(b"array", b"vector"), original.replace(b" ", b"  ")]:
            self.assertRaises(ValueError, byte_storage.differences, original, bad)
