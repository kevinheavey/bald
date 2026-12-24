# First and last initializers in ELF relinks

An edit that gives an object its first constructor or destructor, takes its
last one away or changes how many `.init_array`/`.fini_array` sections it has
is patched by laying the array out again (`crates/bald-elf-replace-arrays`).
Such edits used to link in full.

**The array never moves.** An `--incremental` link leaves 128 bytes and as
much as the array itself after each of the two arrays, inside the relro
segment. A patch grows or shrinks the array there and writes the new size to
the section header and to `DT_*_ARRAYSZ`. When the room is gone the link runs
in full and leaves new room. Moving the array instead would need room after
`.got` in relro and a second map for `DT_*_ARRAY`, for nothing.

**The input cache keeps describing the full link.** The re-placing state has,
for each array, its parts in order: where the full link put each, its size and
its object's place in the link. Everything that reads an array offset from the
cache goes through it (`State::arrays`, `Array::now`): `from_cache`, the
records of objects placed earlier (`follow`), the check of the order inputs
load in (which looks at the full link's extent as well as the current one),
and the in-place patch after a re-placing one (`unmoved`), which writes
nothing into an array that was laid out again.

**A new entry goes by its object's place,** which is the least symbol table
slot of the object's local symbols in the full link. That is still the place a
full link would use now if the command line names the object outright. For one
that loads when asked (an archive member, `--start-lib`), no object may ask
otherwise than in the full link for anything such an input defines
(`initializers::place`).

**Objects may share an entry** in a COMDAT group of local names only
(`asan.module_ctor`), of which the image does not tell whose copy it has. The
signatures in the cache do (`bald-elf-replace-winners/src/nameless.rs`): an
edited object's copy is dropped where an unchanged object before it has the
group. If the copy to keep is an unchanged object's that the image leaves out,
or a patch has laid out one that may share the group, the link runs in full.

These still link in full:

* static images, old startup code and programs that name `__init_array_start`
  or a like name: the end of the array is in their instructions;
* stripped images, which have no symbol table to look for such a name in;
* an image without the array, or with no room left after it;
* new entries with a priority, and entries whose priority changes;
* an entry that would come before all others while some have a priority: the
  cache has the length of a section's name only, and ld.lld takes
  `.init_array.first` as one without a priority;
* `.ctors`, `.preinit_array`, `--sort-section`, `--shuffle-sections` and
  linker scripts, which leave no room;
* first entries of rustc's units and rlib members, whose order changes from
  build to build;
* an entry that moves and has a symbol, by which its object may read it;
* objects without local symbols (`--discard-all`), whose place is unknown.

`crates/bald/tests/elf/replace_initializers.rs` compares what the patched and
a cold link's program run, in order, over histories of such edits.
