# numactl shared input

From this directory use Bash, curl, Python 3.11+, pyarrow and zstandard.
Use fresh private directories outside Git. The download is about 270 MB.

```sh
bash fetch.sh /tmp/numa-release
python3 extract.py /tmp/numa-release /tmp/numa-stage
NUMA_FIXTURE=/tmp/numa-release python3 test_numa.py
```

fetch.sh pins both public repositories. The pilot at
gentoo-debug/recovery-20261230/w001/part-01 has no numactl object.
Its provenance pins the root release indexes and the sources indexes.
The runtime index and pack ranges have independent byte pins. The extractor
checks the installed dependency GPKG (build 7) and its saved environment
without executing it. The target's own binpkg is a different build.
26 runtime dependencies reference this GPKG. The library inside matches
the shared linker object in pack 00002 byte for byte.

mapping.json records the exact release cases and pack offsets. Across 12
consumers, 197 inputs use /usr/lib64/libnuma.so and 80 use
/usr/lib64/libnuma.so.1. Both link to libnuma.so.1.0.0 in the same directory.
Do not infer owners by basename or assign release case IDs as raw capture
hashes. Recheck path, digest and installed metadata for each new capture.

The installed USE matches the source configuration without test. The
installed ebuild matches the pinned Gentoo tree copy. Its patch under
gentoo/sys-process/numactl/files changes numademo CFLAGS. Makefile.am
lists libnuma.c, syscall.c, distance.c, affinity.c, sysfs.c and rtnetlink.c
for libnuma. The latter two have no separate copyright header. Retain
the README, both original licenses and the selected source and numa.h
comments. Review the GPL v2 SGI bitmask block within the LGPL v2.1 library,
including any corresponding source and relinking obligations. No additional
linking exception was identified. The demo and its STREAM terms are outside
this mapping.

For review_notices.py merge the single evidence.json owners entry and the
base-recipes.json row with independently reviewed records only when applicable.
Use the stage as --sources or preserve its Numa/ directory there. Generic
texts are supplied locally. Omit --public-part (that option pins a different
pilot). The test uses a deliberately uncovered dummy target. There are no
capture approvals, rebuild verification, signature checks or license clearance.
