# Private ownership review

Run from the repository root on completed snapshots. Keep both JSON files
private. Use Python 3.11+ with PyArrow 17+ or run the inline uv environment.

```sh
uv run --script scripts/gentoo-corpus/debug/review_owners.py \
  --captures recaptured --cpv app-text/tree-2.2.1 \
  --release-objects release/objects.parquet --out draft.json
```

Repeat --cpv for each target in one shard. The example reads
recaptured/app-text__tree-2.2.1/effective.json, records/installed.json and
records/links-bfd/*.json beneath that package directory. Use the root
objects.parquet from kheavey/gentoo-linker-corpus at
ccdc15369331c3f30017552b19ee2e2250848f6e (SHA-256
0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42).
Verify this input yourself. The tool accepts other local indexes for testing.
The debug part's index and the corresponding sources index serve different purposes.

The draft leaves approved empty. Check exclusions, then edit a copy of the draft.
Keep snapshot and candidate keys unchanged. Each key hashes the exact original
capture bytes. The case ID follows build-dataset.py and can repeat across captures.

1. Inspect each selected original record including stderr, environment, paths,
   response files and symlinks for sensitive data. Set role to shipped,
   build-internal or test only after checking actual use. A build ID match
   suggests shipment. Leave role null to omit a case. Select at least one per target.
2. Verify every input_owners entry against installed files and build history.
   Paths are exact capture spellings. Build-root and generated configuration
   matches are suggestions. Check copied dependencies and compiler temporaries.
   Resolve nulls and correct mistakes using the target or an installed base CPV.
   Set owners_reviewed to true per selected case.
3. For every used owner and target check LICENSE, RESTRICT, redistribution
   rights, corresponding sources, exceptions and all required upstream notices.
   Add an owners entry in the same format if a correction introduces a new CPV.
   Check its installed metadata in each relevant records/installed.json.
   For missing RESTRICT, verify independently and supply missing_restrict
   on that owner mapping target CPV to the verified expression (possibly empty).
   fetch, mirror and bindist block selection. Fill notices with reviewed paths
   such as notices/MIT.txt. Only after review set restrictions_reviewed,
   notices_reviewed and redistributable to true.
4. Repeat the command with the same inputs, adding --review edited.json and
   changing --out to fragment.json. This rechecks evidence and narrows
   release_matches to the selected inputs including response files. The coordinator
   combines packages, owners and release_matches with independently reviewed
   stage, toolchain and files in approval.json. Keep the draft out of public metadata.

Review decisions are trusted human attestations. This tool does not inspect
object bytes, verify notice contents, check archives, replay links or publish.
The packer still needs reviewed recipes, hashed attachments, source evidence,
host scans and measured replays. Run the offline tests with
`python scripts/gentoo-corpus/debug/test_review_owners.py` with PyArrow installed.
