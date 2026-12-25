"""List the libraries of Visual Studio and the Windows SDK here: each file's digest, and those of what is in it.

Their contents are not free to publish. With this list the vcpkg dataset finds copies of them among what it keeps,
and a replay can say whether it has the same ones."""
import gzip
import hashlib
import json
import os
from pathlib import Path


def members(data):
    """The digest of each member of an archive but its indexes."""
    found, at = [], 8
    while at+60 <= len(data):
        name, size = data[at:at+16].rstrip(), int(data[at+48:at+58])
        if name not in (b"/", b"//", b"/<ECSYMBOLS>/", b"/<XFGHASHMAP>/"):
            found.append(hashlib.sha256(data[at+60:at+60+size]).hexdigest())
        at += 60+size+size % 2
    return found


tools = Path(os.environ["VCToolsInstallDir"])
sdk = Path(os.environ["WindowsSdkDir"])
version = os.environ["WindowsSDKVersion"].rstrip("\\")
listed = {}
for top, wanted in ((tools, "lib/**/*"), (tools, "atlmfc/lib/**/*"), (sdk, f"Lib/{version}/*/*/**/*")):
    for path in top.glob(wanted):
        if path.is_file():
            data = path.read_bytes()
            listed[str(path)] = {"size": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                                 **({"members": members(data)} if data.startswith(b"!<arch>\n") else {})}
result = {"image": [os.environ.get(k, "") for k in ("ImageOS", "ImageVersion")], "toolset": os.environ["VCToolsVersion"],
          "sdk": version, "files": listed}
Path("system.json.gz").write_bytes(gzip.compress(json.dumps(result).encode(), 9, mtime=0))
print(f"{len(listed)} files, {sum(len(f.get('members', ())) for f in listed.values())} members, "
      f"toolset {result['toolset']}, SDK {version}")
for part in ("x64", "x86", "arm64"):
    print(part, sum(f"\\{part}\\" in name for name in listed))
