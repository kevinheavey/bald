# Licences

Each file is covered by the licence of the formula that it was compiled from, and of the formulae whose headers it includes.
`licenses.jsonl.gz` has for each formula its version, its licence as Homebrew states it, the licence files at the top of its
source archive, and the address and SHA-256 of that archive. The formulae were built with Homebrew's own patches, if any,
which are in the recipe that `recipe` names in [homebrew-core](https://github.com/Homebrew/homebrew-core) at the commit
`homebrew_core`. `uses` in `units.jsonl.gz` names the other formulae whose libraries a unit's links take in.

## Left out

`left-out.csv.gz` has a row for each link, or for each unit, that is not here:

- Links that take in a library of a formula under the GPL, LGPL, MPL or another licence of that kind without another choice, or
  whose source has no licence file at its top. Formulae of that kind were not built at all.
- Links with an input that is a program (but for one that a plugin names as its host with `-bundle_loader`), that was gone after the link, or that came from neither the formula nor Homebrew.
- Links that did not give the same facts when they were repeated from the recorded files.
- Apple's files. `apple.csv.gz` lists them.

## Licences of the formulae

| Formula | Version | Licence |
| --- | --- | --- |
@licences@
