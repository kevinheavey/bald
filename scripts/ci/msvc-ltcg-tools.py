"""Stage matched MSVC Hostx64 tools privately for the Windows LTCG probes."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from urllib.parse import unquote
from urllib.request import urlopen
from zipfile import ZipFile

# Toolset directory, package version and VSIX hashes from the VS 2022 and
# VS 2026 release manifests. CL, C2, LINK, LIB and the English resources
# must come from the same toolset. Directory versions and file versions differ.
PACKAGES = (
    "Tools.HostX64.TargetX64.base",
    "Tools.HostX64.TargetX64.Res.base.enu",
    "Premium.Tools.HostX64.TargetX64.base",
)
TOOLSETS = {
    "arm64-14.40": ("14.40.33807", "14.40.17.10", (
        ("6981b64e-b0fe-475e-960d-8b3b527821e0", "f42908e9bf5855bda6d62d46c491d91907ee652ea775a618adb2ed050fdad63a"),
        ("6981b64e-b0fe-475e-960d-8b3b527821e0", "ecfec3b8e7a3f95237f92550433fecd8b5ab9c750f74d84e96c8c76acb330929"),
        ("57f62c37-dbf7-4a0b-9a88-cb141dc7755b", "c560c1fb4d9c4fb531bd630535dc0f63ac9fb4cb809409a5198562efbe771591"),
    )),
    "arm64-x64-14.41": ("14.41.34120", "14.41.17.11", (
        ("841e1e20-4cb3-4518-9934-6ad4930cdcf5", "7f1fa429968ba04f36aa2cbb836b03b003eaeb8ddc8854660ff098c27bd46c1b"),
        ("841e1e20-4cb3-4518-9934-6ad4930cdcf5", "58e6be1680be4165fea9dcf62eacd2e2b0ba711f9e61ed8271b81d4a0c872865"),
        ("0e2d933f-8bec-4ec6-a095-ffcadd73663a", "7721cba7ba81466431a43f27bcae119a3e82ad52e850481a8faf3b4d4cba85c9"),
    )),
    "arm64-14.41": ("14.41.34120", "14.41.17.11", (
        ("841e1e20-4cb3-4518-9934-6ad4930cdcf5", "8cb8b18e4ed3d542fdda5a6099519f70c9e1b0369d16ce0df98dab42474c3459"),
        ("841e1e20-4cb3-4518-9934-6ad4930cdcf5", "b73aa44c3d9ded80173abe9a335f982a133b692c8b3d506fcdae42c63c19df60"),
        ("0e2d933f-8bec-4ec6-a095-ffcadd73663a", "a8824e6869624223ac6545017825e098df73ce4a92187238fe5eb66ef9065dd8"),
    )),
    "arm64-x64-14.42": ("14.42.34433", "14.42.17.12", (
        ("6981b64e-b0fe-475e-960d-8b3b527821e0", "53b92e6031c68071fd6eb605970562fe32e54778010a2a5f16cf9b21aea90ba0"),
        ("6981b64e-b0fe-475e-960d-8b3b527821e0", "f7a1523902d9b8e310a28df54e8dbeadcbf48db274b3af93e7ec58c4357f6257"),
        ("37694473-cd9c-4a6e-8d7b-b64a465600db", "a557b514818026815160753467f41c03f19ac3d5e1fe6e260665ced238246fdb"),
    )),
    "arm64-x64-14.43": ("14.43.34808", "14.43.17.13", (
        ("6bc1a084-a9f2-40bc-b544-ba6edf825c1a", "81e8a58ee4af48ef65148863574b7d22a36f0bfb282bc8cf15ef605c23cf1cb3"),
        ("6bc1a084-a9f2-40bc-b544-ba6edf825c1a", "5ddd77a8862b41bdea980f9b07c6a4d037d9e43f05dcfea514805b91d5ccfada"),
        ("a83e9581-0ba5-47ea-8868-dcbf39b074c5", "b7f97a7de9d2a36166723d1964ccf6fea08b2020526ab2f91f771e5261134d1b"),
    )),
    "arm64-14.42": ("14.42.34433", "14.42.17.12", (
        ("6981b64e-b0fe-475e-960d-8b3b527821e0", "6b9fba7ada547c1295ca6fb7365d5a0c8719eeff80247719c45802453de13a26"),
        ("6981b64e-b0fe-475e-960d-8b3b527821e0", "f601a163a24c1bdeba32079f765d65e2673bb37a4429ac5e7f34fd022b1c3e77"),
        ("37694473-cd9c-4a6e-8d7b-b64a465600db", "c7bdaa24b7a45494fd6a9507e8aabd5b489deed1edd7125203e466db13f03a5e"),
    )),
    "arm64-14.43": ("14.43.34808", "14.43.17.13", (
        ("6bc1a084-a9f2-40bc-b544-ba6edf825c1a", "bfa0908c0bd79e0228eec7e297ad9054655cd6b04c9b2349bc041849b32d6532"),
        ("6bc1a084-a9f2-40bc-b544-ba6edf825c1a", "d70116fc485865a009c5c70bb547c898c89b124b0ae5f69013563aeb2265b7b0"),
        ("a83e9581-0ba5-47ea-8868-dcbf39b074c5", "af8006cd82672ddecf09dda834b2bf3ff76f45576b2dedc41bf5425084e6933b"),
    )),
    "14.35": ("14.35.32215", "14.35.17.5", (
        ("90116cfe-2a21-46fe-bf66-459e56aefe3a", "e7eaebb1457b214c99686c7679767c65031ba86853b01eab99bf3e7a9765b3aa"),
        ("90116cfe-2a21-46fe-bf66-459e56aefe3a", "b96f3d1432da33a840a25ab43a91fe1990ce6a6c0208380512c8c34b66ac3310"),
        ("90116cfe-2a21-46fe-bf66-459e56aefe3a", "abdfb5b60847e67f5381c6185afb9513ac85a6eb1c2e4dc8db7e17cbc8b0b6e6"),
    )),
    "14.44": ("14.44.35207", "14.44.17.14", (
        ("68398668-2749-47a9-a7be-0f777acfa4bf", "fb0eb9097fcac86ae264917fa543aecb6ab88c6656f29d912de56bfde802c541"),
        ("68398668-2749-47a9-a7be-0f777acfa4bf", "aa79883c5534acad5f506f66a6e4f40c0a1f89b6867c3733d82583c34d7f0b30"),
        ("4d5e22ab-db0c-44ef-b284-9b0fa49ac89d", "4988bf20f7d6bb0bd6b78cc7d7131e97c9f8fe5779a8a2ed20b7d5ebc8ff9cb8"),
    )),
    "14.50": ("14.50.35717", "14.50.18.0", (
        ("89b793c0-0793-4f10-9119-2f5101345b63", "67432e2b6d93d4f629d445f4c4b0e2baf195e1faab500897c85d6de7bc3dae1c"),
        ("89b793c0-0793-4f10-9119-2f5101345b63", "c0c3d4c72da96a693cfd736854e1427623d77aa37548248bb5fd1997ed4d79ed"),
        ("eef0996f-4334-4b1a-a344-4d13e27ac052", "5f4c10159dc23fab9bb90ef87054e8691b317470d2095aa0168361c4755c8440"),
    )),
    "14.51": ("14.51.36231", "14.51", (
        ("aad09a18-fd5d-45d3-91e5-9fc87e932d9f", "f29d62a40d2785b7cc8cc55135af1162455e29508ae596dd7b128dacb0d0e3db"),
        ("aad09a18-fd5d-45d3-91e5-9fc87e932d9f", "e6b9fefcd418fb94229d197cb21e83b9c4597b951cd6362979ec254bb66b52b1"),
        ("a62262cf-b9f6-4770-9454-7372ad8fcec0", "db62346a0b1ca1479f94baf77c82531ebe03dabcb679cb068a38891c062ef313"),
    )),
    "14.52": ("14.52.37025", "14.52", (
        ("46b417e6-7d6b-4378-ac91-3797f9bff50f", "0386d1aee8fe2a6800220cae6a2d3b68a2e658557b5ac53dd7bf86eee8044605"),
        ("46b417e6-7d6b-4378-ac91-3797f9bff50f", "653d33eb66df4e71e3bcaedfa00ac0de0e1934b0c2a17ed87e3ad99568c49b59"),
        ("aad09a18-fd5d-45d3-91e5-9fc87e932d9f", "9f0c6d49eed2d1bd1202022f515ac6ecb2e3e8a886605691be836a5817dcb54a"),
    )),
}


def _fetch_package(version, package, release, digest):
    name = f"Microsoft.VC.{version}.{package}.vsix"
    url = f"https://download.visualstudio.microsoft.com/download/pr/{release}/{digest}/{name}"
    print(f"Fetching {name}", flush=True)
    with urlopen(url, timeout=90) as response:
        data = response.read()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {name}")
    return data


def stage(destination, toolset="14.44"):
    directory, version, packages = TOOLSETS[toolset]
    host = "Hostarm64" if toolset.startswith("arm64-x64-") else "Hostx64"
    target = "arm64" if toolset.startswith("arm64-14.") else "x64"
    packages_by_name = [name.replace("TargetX64", "TargetARM64") for name in PACKAGES] if target == "arm64" else PACKAGES
    if host == "Hostarm64":
        packages_by_name = [p.replace("HostX64", "HostARM64").replace("TargetX64.Res", "Targetx64.Res")
                            for p in PACKAGES]
    prefix = f"Contents/VC/Tools/MSVC/{directory}/bin/{host}/{target}/"
    destination = destination.resolve()
    destination.mkdir(parents=True, exist_ok=False)
    specs = [(package, release, digest) for package, (release, digest) in zip(packages_by_name, packages, strict=True)]
    with ThreadPoolExecutor(max_workers=len(specs)) as pool:
        payloads = list(pool.map(lambda s: _fetch_package(version, *s), specs))
    for data in payloads:
        with ZipFile(BytesIO(data)) as archive:
            for member in archive.infolist():
                path = unquote(member.filename)
                if member.is_dir() or not path.lower().startswith(prefix.lower()):
                    continue
                output = (destination / path[len(prefix):]).resolve()
                if not output.is_relative_to(destination):
                    raise ValueError(f"Invalid tool path {path}")
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes(archive.read(member))
    for tool in ("cl.exe", "c1.dll", "c1xx.dll", "c2.dll", "mspdbcore.dll", "link.exe", "lib.exe", "1033/linkui.dll"):
        if not (destination / tool).is_file():
            raise FileNotFoundError(tool)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--toolset", choices=TOOLSETS, default="14.44")
    args = parser.parse_args()
    stage(args.destination, args.toolset)
