"""Stage the tested Hostx64 C2 toolset privately when a Windows runner has a newer patch."""

import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from urllib.parse import unquote
from urllib.request import urlopen
from zipfile import ZipFile

# Visual Studio 2022 17.14 channel manifest. Keep the compiler front end,
# backend, LINK, LIB and their resources from the same servicing release.
PACKAGES = [
    ("Tools.HostX64.TargetX64.base", "68398668-2749-47a9-a7be-0f777acfa4bf",
     "fb0eb9097fcac86ae264917fa543aecb6ab88c6656f29d912de56bfde802c541"),
    ("Tools.HostX64.TargetX64.Res.base.enu", "68398668-2749-47a9-a7be-0f777acfa4bf",
     "aa79883c5534acad5f506f66a6e4f40c0a1f89b6867c3733d82583c34d7f0b30"),
    ("Premium.Tools.HostX64.TargetX64.base", "4d5e22ab-db0c-44ef-b284-9b0fa49ac89d",
     "4988bf20f7d6bb0bd6b78cc7d7131e97c9f8fe5779a8a2ed20b7d5ebc8ff9cb8"),
]
PREFIX = "Contents/VC/Tools/MSVC/14.44.35207/bin/Hostx64/x64/"


def stage(destination):
    destination = destination.resolve()
    destination.mkdir(parents=True, exist_ok=False)
    for package, release, digest in PACKAGES:
        name = f"Microsoft.VC.14.44.17.14.{package}.vsix"
        url = f"https://download.visualstudio.microsoft.com/download/pr/{release}/{digest}/{name}"
        print(f"Fetching {name}", flush=True)
        with urlopen(url, timeout=90) as response:
            data = response.read()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch for {name}")
        with ZipFile(BytesIO(data)) as archive:
            for member in archive.infolist():
                path = unquote(member.filename)
                if member.is_dir() or not path.startswith(PREFIX):
                    continue
                output = (destination / path[len(PREFIX):]).resolve()
                if not output.is_relative_to(destination):
                    raise ValueError(f"Invalid tool path {path}")
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes(archive.read(member))
    for tool in ("cl.exe", "c1.dll", "c1xx.dll", "c2.dll", "link.exe", "lib.exe", "1033/linkui.dll"):
        if not (destination / tool).is_file():
            raise FileNotFoundError(tool)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    stage(parser.parse_args().destination)
