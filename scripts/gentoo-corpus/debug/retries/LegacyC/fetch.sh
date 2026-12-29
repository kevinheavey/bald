#!/usr/bin/env bash
# Stage public inputs only. Run from the checkout with an unused scratch path.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
worker=c177c31531f186333ab6e3cf74210fbf1e4e1ebb
if ! git cat-file -e "$worker^{commit}" 2>/dev/null; then
    git fetch --no-tags origin codex/ready/corpus/Gentoo29Source
fi
git show "$worker:scripts/gentoo-corpus/debug/sources.py" > "$out/sources.py"
cd "$out"
mapfile -t targets < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1])), sep="\n")' "$here/packages.json")
python3 sources.py --cache cache --out stage "${targets[@]}"

url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/ccdc15369331c3f30017552b19ee2e2250848f6e
part=gentoo-debug/recovery-20261229-b/w001/part-01
for f in compile.sh capture.sh configure.sh filter.py; do
    curl -qfsSL --retry 3 "$url/$part/build/$f" -o "$f"
done
curl -qfsSL --retry 3 "$url/packages.parquet" -o rel-packages.parquet
curl -qfsSL --retry 3 https://codeload.github.com/gentoo/gentoo/tar.gz/57dec8dc002a965c647f8d7acd4ffb459e7a31fc -o tree.tgz
curl -qfsSL --retry 3 "$url/data/pack-00004.tar" -o runtime.tar
echo '10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b  runtime.tar' | sha256sum -c -
tar -xOf runtime.tar 856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843.zst | zstd -dc --long=27 >base.tar
