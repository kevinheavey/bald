# Draft notice review

Use Python 3.11+ offline. Keep the private JSON and captures outside the
fresh output directory. Run from the checkout root.

```sh
python3 scripts/gentoo-corpus/debug/review_notices.py \
  --recipes reviewed/recipes.json --base-recipes reviewed/base-recipes.json \
  --captures recaptured --sources extracted --evidence notice-evidence.json \
  --public-part part-01 --out notice-stage > private-draft.json
```

Use the packer's recipe arrays (empty base is allowed). In the evidence
supply the packer's packages map for the exact selected raw capture SHA-256s.
Only approved and input_owners are read within each package. Include every
input and response path verbatim. Other records such as probes are ignored.
Provide an owners entry for each exact target and installed CPV. For example,

```json
{
  "packages": {
    "app-text/tree-2.2.1": {
      "approved": {
        "<capture SHA-256>": {"input_owners": {"tree.o": "app-text/tree-2.2.1"}}
      }
    }
  },
  "owners": {
    "app-text/tree-2.2.1": {
      "license": "GPL-2",
      "restrict": "",
      "upstream": [
        {"path": "unix-tree-2.2.1/LICENSE", "sha256": "<file SHA-256>"}
      ],
      "texts": {
        "GPL-2": {"path": "licenses/GPL-2", "sha256": "<file SHA-256>"}
      },
      "exceptions": []
    }
  }
}
```

Use lowercase hex hashes of the original bytes. Under --sources supply
reviewed files from verified, unpacked sources and the Gentoo license tree.
Include all applicable copyright headers, AUTHORS, NOTICE and exceptions.
Each file must be at most 16 MiB. Only basenames and file contents appear in
the combined package notice. Check both for private information. Match
license exactly to the stripped effective or installed LICENSE. Supply
restrict from installed evidence when absent in flags, including an empty
string for a verified empty value. Optional exceptions are private review
notes. Include their actual terms in upstream or texts.

Optional --public-part points to a local copy of
[part-01](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/ccdc15369331c3f30017552b19ee2e2250848f6e/gentoo-debug/recovery-20261229-b/w001/part-01).
Only SHA256SUMS, base-recipes.json and referenced notices are needed.
The manifest digest is pinned. Explicit local texts take precedence.
Generic texts use exact token names with a trailing numeric version's
plus removed. All alternatives are retained for review. Upstream reuse
requires an identical installed recipe for glibc, ncurses or zlib.
Supply separate attribution for GCC, gcc-config and Portage.

Exit 1 stages a draft with issues. Inspect issues for unmapped paths and
uncovered for affected files grouped by owner (target, record digest,
group, path). Exit 2 signals invalid inputs or I/O failure. Discard partial
output after I/O failure. Exit 0 means the mechanical checks passed.
Always review warnings, alternatives, USE conditions, exceptions, archive
provenance, source obligations and every ownership assignment independently.
The tool does not validate source archive membership, interpret license
grants or determine redistribution rights. Every redistributable value
is false. Only after review should the coordinator combine owners and files
with the other approval fields and stage the attachments beside other metadata.

Run test_review_notices.py directly. For optional integration tests set
NOTICES_PART to the local part, NOTICES_PACK=1 and PYTHONPATH to the debug
directory of a read-only Gentoo29Pack snapshot at
013dc4b764abc535655b65f12fcc5867e778d9f8 with its dependencies available.
