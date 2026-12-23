# Check a PDB

`bald-validate-pdb` checks that a PDB belongs to a PE file and names the right input for each part of
it. [The Lean checker](../../clanker-docs/pe-link-meaning.md) first compares the PE file with its inputs and
writes where each of their sections is:

```sh
"$LEAN_PATH/PeLinkMeaningReplay" --places places out.exe lld-link /debug /out:out.exe main.obj kernel32.lib
cargo run -p bald-validate-pdb -- out.exe out.pdb places
```

Run both in the directory of the link. The PDB has to have

- the path, GUID and age that the image names;
- the section headers and section map of the image;
- a module for each object and each library member that is linked;
- a contribution for each section in use, with its object, address, size and checksum. Any
  other contribution of an object must match one of its sections that is not in use.

Bald's incremental links keep library members that are no longer needed, and `--retained` allows
modules that are not inputs. The linker's own parts, such as thunks and merged strings, are only checked
for overlap.

Symbols, types and line numbers are not read. Neither are fast-link and stripped PDBs, or ones with
pages of another size than 4096 bytes.

[`pe_link_pdb.py`](../../verification/pe_link_pdb.py) links small programs for each machine with LLD and Bald, and
damages their PDBs. [`verify-pe-app.py`](../../scripts/verify-pe-app.py) follows a larger program through edits.
