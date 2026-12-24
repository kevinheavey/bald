# Builds that delete their output before each link

libtool and Automake run `rm -f` on an output before they link it, so there was nothing to patch and every relink
ran in full. For ELF outputs on Linux, Bald now keeps a copy of such an output, with default settings, and patches
that. The code is `bald-output-deleted` (when) and `bald_output_retain::apart` (how); the tests are in
`crates/bald/tests/incremental_elf/deleted_outputs.rs`.

Cargo's outputs already had such a copy. That code restores it with a rename, checked by size and times. This is safe
only beside the output: in a directory marked with `CACHEDIR.TAG`, which may hold files nobody asked for, and
which is on the same file system. Elsewhere the cache is in the user's cache directory. A rename from there may not
work, and would give the output the mode, group, ACL and label of a cache file. So this is a second way, not a
wider condition on the first.

## When a copy is kept

A link looks for its output anyway. Only if it is missing does it do more, so a build that leaves its output pays nothing.
A copy is kept if all of this holds:

- An earlier link of the same output left a cache, or the mark a first link leaves.
- One of the build's own objects is older than that link. After `make clean` all are new, and the next link may be the
  last. The programs that `configure` links are built from new objects too.
- The link has a cache, is not `-r` and has no `--chroot`, and rustc does not drive it.

So the first link of an Autotools project is as before, the second links in full and prepares, and the third can patch.
A note beside the cache (`.output-deleted`) remembers it. A build that moves its output elsewhere looks the same and
gets a copy too, unless it renames `<name>.tmp` to `<name>`, which has its own way.

A copy that serves nothing is given up. After three links in a row that had a copy and still ran in full, it is deleted
and the next 4 links are as if there had been none; after one more such link the next 8, and so on to 64. One
served link starts this again. Without the rule tmux, whose edits are never patched (see below), did about a third more work
at every link for nothing, in 29 MB of cache.

## How it is kept and restored

- The copy is a clone where the file system has them, else a real copy. It is never a hard link: `strip`, `chmod`,
  `chrpath`, `patchelf` and `install` may write through the output's name. It is made after the build goes on, from a file
  opened before, so the build may move or delete the output meanwhile.
- It is written to a temporary file with mode 0600 and then renamed, in the cache's directory. Nothing is put in the
  build directory.
- To restore it, a link makes a file without a name (`O_TMPFILE`) in the output's directory, as any new output would be made:
  umask, group and ACL are those of a full link. It copies the bytes in, checks them, sets the recorded time, and only
  then gives the file its name, never over an existing file. Where the file system has no such files, it uses a
  working file, `.<name>.bald-<pid>`.
- The copy stays in the cache, so a link with nothing to do copies nothing back into it.

## Why a wrong file cannot come back

The cache records a digest of the output it describes, taken before the build could touch that output. The bytes of the
*new file* must have this digest before it gets a name. So it does not matter what happened to the copy, or to the output
while it was copied. Times, sizes and names prove nothing here and are not trusted. If anything is missing or
differs, the link is a full one.

| Case | What happens |
| --- | --- |
| Damaged, short, replaced or foreign copy; a symbolic link or a pipe in its place | Full link |
| `strip`, `chmod` or `patchelf` on the output, before or while it is copied | The output as linked is restored, or a full link |
| Two links of one output at once | Each checks its own file; the second to give it the name links in full |
| Interrupt or failed link | The restored file is removed, as the output was gone before |
| SIGKILL | At worst the complete old output with its old time, which make sees as out of date |
| Full disk, for the copy or the restored file | No copy, or a full link |
| Build directory copied or moved | Another path has another cache: a first link |
| Extended attributes set on the output afterwards | Not restored, as a full link would not have them |

One `umask` is part of a link's identity: with another, the link runs in full.

A script that kills, races, damages and breaks links at random, and compares each result with a clean link in
what the program does, its symbols and its mode, found no wrong output in about 5,800 steps. Without the digest check the
tests fail.

## Disk space and privacy

Copies count towards the 10 GiB that all caches share, and the oldest entries go first. A copy is as large as the output.
Once an output has been gone for an hour and its cache unused as long, a later link deletes the copy; after a day it
deletes the whole entry, as before. Nothing is deleted while no Bald link runs, so after `make clean` and no further link
of any project a copy stays, readable only by its user.

## What it is worth

Replays of the last 40 commits of each project, unmodified, with default linker settings
(`scripts/replay-git-history.py --ldflags ''`, 2026-12-24). All links ran in full before. No link differed from a
clean one.

| Project | Links | Full after, `CFLAGS=-g` | Full after, stock flags | Caches, `-g` | Caches, stock |
| --- | ---: | ---: | ---: | ---: | ---: |
| jq | 90 | 18 | 88 | 2.6 MB | 0.3 MB |
| Oniguruma | 256 | 48 | 86 | 18 MB | 3.9 MB |
| tmux | 26 | (forces `-O2`) | 26 | | 20 MB |

**Stock flags were the larger limit then.** Autotools' default is `CFLAGS="-g -O2"`, and GCC's `-O2` turned the room for
patches off, so only links with nothing changed, and edits that keep every size, were served. Since 2026-12-24 it no longer
does ([GCC with `-O2 -g`](default-incremental-builds.md#gcc-with--o2--g)); the columns for stock flags were not replayed again. Oniguruma has many of the first kind, as each commit relinks all its test
programs. tmux adds `-O2` itself.

One edit loop each, GCC and the link together, on ext4, which has no clones (medians; instructions of the linker alone,
one thread):

| Link | libjq.so, `-g`: before | After | tmux, `--incremental`: before | After |
| --- | ---: | ---: | ---: | ---: |
| First | 26.1 M, 15 ms | 26.0 M, 15 ms | 797 M, 45 ms | 797 M, 47 ms |
| Second, which prepares | 26.1 M, 15 ms | 42.4 M, 16 ms | 378 M, 38 ms | 378 M, 36 ms |
| Nothing changed | 26.1 M, 15 ms | 7.1 M, 12 ms | 378 M, 38 ms | 11 M, 16 ms |
| Edit of the same size | 26.1 M, 15 ms | 15 M, 17 ms | 639 M, 41 ms | 10 M, 17 ms |
| Growing edit | 26.1 M, 15 ms | 20 M, 18 ms | 642 M, 44 ms | 35 M, 24 ms |
| Output | 0.9 MB | 6.2 MB | 14.1 MB | 18.4 MB |
| Cache, with the copy | 0 | 6.6 MB | 22.7 MB | 41.2 MB |

So a library as small as libjq gains nothing from patched edits: they are 1 to 2 ms slower, though they take less work, and
links with nothing changed are 3 ms faster. The gain begins with programs of a few megabytes and grows: with 240 C++
objects of 3.3 MB each, full links took about 190 ms, and patches 73 to 130 ms, though 235 MB were copied and checked
each time. So there is no upper limit on the size. A lower limit would be reasonable; there is none, because links with
nothing changed are common in these builds.

With the output left in place, the same loops take the same instructions as before to within 0.2%, the same cache, and no copy.

## Not served

- **Mach-O.** Its relinks could use the same proof, but giving the file its name relies on Linux calls, and libtool projects
  that link Mach-O do so on macOS, where this could not be tried.
- **MinGW and other PE.** Their default for caches was being changed at the same time. On Windows a deleted output also
  needs other calls.
- **libtool's program wrappers.** Run from the build directory, they may link once more under a name with a process ID in
  it (`.libs/<pid>-lt-NAME`). Links at install time, with other rpaths, have another command line. Both are full links.
- **Bazel**, which has no cache directory, and **Go**, whose output has a new path each time.
