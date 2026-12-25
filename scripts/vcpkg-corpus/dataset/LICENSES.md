# Licences

Each file is covered by the licence of the port that it was compiled from, and of the ports whose headers it includes.
`licenses.jsonl.gz` has for each port its version, its licence as vcpkg states it, its copyright and licence text, and the
address and SHA-512 of its sources. The ports were built unchanged but for vcpkg's own patches, which are in
[its repository](https://github.com/microsoft/vcpkg) at the commit that `units.jsonl.gz` names.

For a port that vcpkg gives no licence for, `reviewed` has what was read to find it.
`static` in `units.jsonl.gz` names the other ports whose static libraries a unit's links take in.

## Left out

`left-out.csv.gz` has a row for each link, or for each unit, that is not here. A unit with 0 links was built, but its
links were not recorded because of its licence:

- Ports under the GPL, LGPL or MPL without another choice, and ports that name no licence and whose terms nobody has read for this:

  | Port | Licence |
  | --- | --- |
@refused@

- Links that take in a static library of such a port.
- Links whose inputs were not recorded whole.
- CMake's tests of the compiler.

Import libraries of such a port can be among the inputs of others. They hold only the names of its functions
and none of its code. Microsoft's files are left out too, also from inside of static libraries.

## Licences of the ports

| Port | Version | Licence |
| --- | --- | --- |
@licences@
