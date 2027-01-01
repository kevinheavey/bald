"""Guards for the scheduler-specific compression checks."""
import unittest

import shard_activity
import shard_pool_source as source
import shard_release as release


class Pool(unittest.TestCase):
    def test_overlap(self):
        start = [("start", 2), ("start", 3)]
        first, done = ("enter", 2), ("exit", 2)
        second, stop = ("enter", 3), ("exit", 3)
        trace = start + [first, second, stop, done, second, stop]
        result = shard_activity.overlap(trace, 2, 3)
        self.assertEqual(result, dict(peak=2, jobs=3, workers=2, executed={2: 1, 3: 2}))
        self.assertEqual(shard_activity.overlap(start, 2, 0)["peak"], 0)
        for bad in (trace[:-1], trace[1:], trace + [done], start + [first, done, second, stop, first, done],
                    start + [first, first, second, done, done, stop], trace + [("start", 2)],
                    trace + [("enter", 7), ("exit", 7)], trace + [first, done]):
            with self.assertRaises(ValueError):
                shard_activity.overlap(bad, 2, 3)

    def test_client(self):
        cargo, direct, guest = source.sources()
        self.assertIn("bald_input_elf32::transcode(", cargo)
        self.assertIn("bald_input_decompress::decompress_section(", cargo)
        self.assertNotIn("__bald_load_integer", direct)
        self.assertEqual(guest.count(".__bald_load_integer()"), sum(source.FIELDS.values()))
        self.assertEqual(guest.count("::__bald_store_integer("), 20 + 4 + 10 + 13)
        for src in [direct, guest]:
            for marker in ["Par::install(&pool", "rayon::ThreadPoolBuilder::new()", "bald_par::ParIteratorExt",
                           ".zip(par.into_iter(pieces))", ".zip(par.into_iter(frames))", "anyhow::ensure!(",
                           "bald_reloc_wire::widen32::<BE>", "error.chain().find_map(marker_kind)",
                           "zlib_rs::adler32::adler32_combine", "let mut dec = DecompressorOxide::default();",
                           "zstd_safe::decompress(&mut *bytes, frame)", "zstd_safe::decompress(&mut out, stream)"]:
                self.assertEqual(src.count(marker), 1, marker)
            for forbidden in ["SliceWriter", "decompress_slice", "LinkStorage::", "extern \"C\"", "mod bald_par {", "mod rayon {",
                              "mod bald_reloc_wire {", "execute_shards(", "with_pool(", "ImageError::"]:
                self.assertNotIn(forbidden, src)

    def test_record_projection(self):
        original, files, body, elf32, encoder, driver = release.extracts()
        raw = source.direct_driver(original) + source.direct_decoder(files, body, elf32, encoder, driver)
        for changed in [raw.replace("sh_offset: self.offset,", ""),
                        raw + "\nlet _ = h.sh_size;", raw.replace("shdr.sh_type", "shdr.sh_flags")]:
            with self.assertRaises(ValueError):
                source.records(changed, files["elf-abi"])


if __name__ == "__main__":
    unittest.main()
