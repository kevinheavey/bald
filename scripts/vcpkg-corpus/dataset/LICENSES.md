# Licences

Each file is covered by the licence of the port that it was compiled from, and of the ports whose headers it includes.
`licenses.jsonl.gz` has for each port its version, its licence as vcpkg states it, its copyright and licence text, and the
address and SHA-512 of its sources. The ports were built unchanged but for vcpkg's own patches, which are in
[its repository](https://github.com/microsoft/vcpkg) at the commit that `units.jsonl.gz` names.

## Left out

`left-out.csv.gz` has a row for each link, or for each unit, that was recorded and is not here:

- Ports under the GPL, LGPL or MPL without another choice, and ports that name no licence:

  | Port | Licence |
  | --- | --- |
@refused@

- Links whose inputs were not recorded whole. These are mostly links with `/GL` objects.
- CMake's tests of the compiler.

Import libraries of such a port can be among the inputs of others. They hold only the names of its functions
and none of its code. Microsoft's files are left out too, also from inside of static libraries.

## Licences of the ports

| Port | Version | Licence |
| --- | --- | --- |
@licences@
