# From file paths to a namespace's dependency scope

[Search.certify](../verification/DynSearchVerify.lean) takes the path of
a root object and a captured namespace. Each inventory record supplies
the file bytes, load bias, device and inode, and one or more path spellings.
A namespace cannot assign two records to one physical identity, or one
path to two records. Distinct namespaces can use the same SONAME for
different files.

## How dependencies are selected

[The search algorithm](../verification/DynSearch.lean) reads SONAME,
NEEDED, RPATH and RUNPATH from each selected object. If SONAME is absent,
the first load path becomes its identifier. An invalid SONAME fails even
when the path is known. Each parent processes its dependencies in file
order. The next parent is the oldest queued file whose dependencies have
yet to be read.

For each request, expand ORIGIN, LIB and PLATFORM tokens at the requester.
Check already loaded names and learned aliases first. A spelling containing
a slash goes directly to that path. Otherwise the search order is

1. The object's RPATH and the RPATH chain of its first loaders, unless
   the object has RUNPATH.
2. Environment search directories.
3. The object's RUNPATH, for direct requests only.
4. A cache candidate for this name, then the default directories.

For each directory, enabled hardware-capability subdirectories precede the
base directory. The first path present in the inventory supplies the file.
A second path with the same device and inode learns another alias and
reuses the original mapping. A new mapping inherits its first loader's
RPATH chain. Disagreeing path choices that produce multiple physical
objects with the same canonical identity fail group validation.

## Proofs and replay

* `locate_sound` proves membership of the chosen path and absence of every
  earlier candidate. `locate_missing` characterizes an exhausted search in
  both directions.
* `loaded_sound` proves distinct physical keys, membership of all selected
  files and paths in the namespace, decoded directory evidence and exact
  path-tag computations. `rawTag_sound` ties a present path string to bytes
  and a terminator in the dynamic string table.
* `History` and `Batch` record the queue and alias state before and after
  each parent and each dependency. `rewrite_sound` gives the first-hit or
  reuse evidence for a request at a particular index. `verify_sound` ties
  each original dependency to the canonical identity used for version
  requirements, breadth-first binding and relocation. The verified group
  must agree with the physical queue order.
* `isolated` proves that a change outside one namespace's inventory and
  configuration cannot affect its selected file keys or failure result.

[The native fixture](../verification/dyn_search.py) loads Bald-built
objects with glibc dlmopen. Eight cases cover simultaneous namespaces
with competing providers, symlinks and hard links to one file, absent
SONAME, a versioned replacement reached through an alias whose
Verneed name differs from the new SONAME, a direct ORIGIN path, environment precedence over RUNPATH and
below RPATH, and rejection of an indirect dependency hidden from
non-inherited RUNPATH. Successful probes execute real GOT loads and PLT
calls. [Replay](../verification/DynSearchReplay.lean) compares the entire
observed link-map path order and all relocated words with the model.
Run `python3 verification/dyn_search.py --linker target/debug/bald-elf`
with Lean 4.12.0 and the compiled modules on LEAN_PATH.

## Assumptions

The input is a stable snapshot of a fresh namespace. It supplies exact
path spellings, including any aliases, valid load biases, expanded
environment directories, capability suffixes, cache choices and default
directories. The model assumes the root is opened by path. It does not
derive filesystem aliases from kernel operations, parse ld.so.cache or
model concurrent changes, permission errors, secure execution, preloads,
audit modules or later additions to a live namespace. Unsupported dollar
tokens and unsupported ELF inputs are rejected. The old group-only
entry point still expects a supplied object list.
