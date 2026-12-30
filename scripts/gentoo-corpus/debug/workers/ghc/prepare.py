"""Stage sources and verified dependency artifacts from the pinned public trees."""
from pathlib import Path
import hashlib, json, subprocess, tarfile
import pyarrow.parquet as pq

def check(p, expected):
    with p.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise SystemExit(f"Digest mismatch for {p}")

def fetch(p,url,digest):
    p.parent.mkdir(exist_ok=True,parents=True)
    if not p.is_file():
        subprocess.run(["curl","-qfsSL","--retry","3",url,"-o",str(p)],check=True)
    check(p,digest)

pins=json.loads(Path("provenance.json").read_text())
repo="https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/"+pins["release"]+"/"
base=Path("base.tar")
if not base.exists():
    fetch(Path("runtime-pack.tar"),repo+pins["runtime_base_pack"],pins["runtime_base_pack_sha256"])
    with tarfile.open("runtime-pack.tar") as tf,base.open("xb") as out:
        with tf.extractfile(pins["base_tar_sha256"]+".zst") as stream:
            import shutil
            with open("base.tar.zst","xb") as z:
                shutil.copyfileobj(stream,z)
        subprocess.run(["zstd","-dc","--long=27","base.tar.zst"],stdout=out,check=True)
check(base,pins["base_tar_sha256"])
fetch(Path("tree.tgz"),"https://codeload.github.com/gentoo/gentoo/tar.gz/"+pins["tree"],pins["tree_archive_sha256"])
prefix=("dev-haskell/","dev-lang/ghc/","app-admin/haskell-updater/","app-text/dos2unix/","profiles/","eclass/","licenses/")
with tarfile.open("tree.tgz","r|gz") as tree:
    for m in tree:
        name=m.name.partition("/")[2]
        if name.startswith(prefix) or name=="metadata/layout.conf":
            m.name=name
            tree.extract(m,"tree",filter="data")
for name,digest in pins["bald_scripts"].items():
    fetch(Path("build",name),"https://raw.githubusercontent.com/kevinheavey/bald/"+pins["bald"]+"/scripts/gentoo-corpus/"+name,digest)
for row in pq.read_table("sources.parquet").to_pylist():
    if row["cpv"] in pins["stage_distfiles"]:
        fetch(Path("build/distfiles",row["file"]),row["url"],row["sha256"])
for row in pins["runtime_packages"]:
    p=Path("build/binpkgs",row["path"])
    p.parent.mkdir(parents=True,exist_ok=True)
    if not p.exists():
        first=row["offset"]
        last=first+row["stored_size"]-1
        subprocess.run(["curl","-qfsSL","--retry","3","-r",f"{first}-{last}",repo+row["pack"],"-o","object.zst"],check=True)
        if Path("object.zst").stat().st_size != row["stored_size"]:
            raise SystemExit("Range response size mismatch")
        with p.open("xb") as out:
            subprocess.run(["zstd","-dc","object.zst"],stdout=out,check=True)
    check(p,row["sha256"])
