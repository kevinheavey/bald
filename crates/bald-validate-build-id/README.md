# Checking Bald ELF build IDs

In a captured link, the last supported `--build-id` request determines
whether the output needs a four-aligned `.note.gnu.build-id` and its own
read-only `PT_NOTE`. The checker reads the finished image, setting only
the descriptor to zero for the computation. It never consults the cache.
The separate GNU property note, if emitted, is eight-aligned.

| Request | Expected descriptor |
| --- | --- |
| Absent or `--build-id=none` | No build ID |
| Bare `--build-id`, `sha1`, `tree` | 20-byte Bald content ID |
| `md5`, `fast` | First 16 or 8 bytes of the Bald content digest |
| `sha256` | SHA-256 |
| `0x` followed by one to eight whole 32-bit words | Literal bytes in order |

The names in the middle rows specify lengths in Bald. The corresponding
digests use Bald's own algorithm. The checker uses a serial specification
with an AES substitution table derived from finite field arithmetic.
Tests include the first FIPS 197 AES-128 round and independently generated
AES-NI vectors around block, lane and chunk boundaries. UUIDs, ambiguous
hex forms and unrelated notes remain outside this profile.

## A reproducible limitation of fast IDs

On x86-64 Linux, run these checks with a Bald ELF binary.

```sh
cargo test --locked -p bald-validate-build-id
BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/debug/bald-elf" \
    cargo test --locked -p bald-validate --test build_id -- --nocapture
```

The [executable fixture](../bald-validate/tests/build_id.rs) links a program
twice. It changes a live exit status from 11 to 29. With the tested GNU-mode
layout, the files differed at just one byte, offset `0xfff80`. Both printed
build IDs were `d870eb49e5865c9f`. Each image passed against its own input.
Pairing the first image with the second input failed the independent
unrelocated-byte check.

The content digest combines three 64-bit accumulators. The first output word
mixes `h0 ^ salt`, where `salt = h0 ^ rotate(h1, 21) ^ rotate(h2, 43) ^ len`.
The two occurrences of `h0` cancel. At this position in the final 128-byte
stripe of the first MiB, the changed byte affects only `h0`. The eight-byte
style therefore misses this change systematically. The longer styles
distinguished the two programs in this experiment. The regression requires
the stale image to fail even if a future linker changes its digest.
