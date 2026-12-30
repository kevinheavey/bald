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
    "arm64-14.29": ("14.29.30133", "14.29.16.11", (
        ("19fc1a72-65f6-4a52-b880-318fc7bb317b", "baf885a62a31b70bb10977c4f5ec717ba488c8f7df42f790c23967447e2098f2"),
        ("19fc1a72-65f6-4a52-b880-318fc7bb317b", "e4e098caf5bdbf0a3c24b45ef17c365ef6cbd39eb885c8372c76687d09632e3a"),
        ("8497e528-d106-4143-95eb-3deb1b2f4851", "37a3a4b7151b7026c7e89eee5b568650d201935d9334e0164b0f8c4e032828e0"),
    )),
    "arm64-14.30": ("14.30.30705", "14.30.17.0", (
        ("1fbaaf4e-3940-45b0-9177-54af8e4a482b", "7927b9060e20e2fe1210d4d3b01a0d3f7e0249115f61da9dec2771aeefcf2e77"),
        ("1fbaaf4e-3940-45b0-9177-54af8e4a482b", "3d7e9f976edb6b1e9096837a7bf8ece51d2b884756c06d80fd6ece8f5837871b"),
        ("a6510c00-12c7-49ac-b44b-99c8011797b3", "4d11e121298d642fb2f145a6ab6c6c8bb9cc6a1ce8cb6b4726bbb34f99671055"),
    )),
    "arm64-14.31": ("14.31.31103", "14.31.17.1", (
        ("bd658428-9034-4227-8971-2c4d73f670b6", "882ecc34b1a093726fe8e6f6a0c8644c95f3841f8b43a735e33213abc65ff9ef"),
        ("bd658428-9034-4227-8971-2c4d73f670b6", "b2decf43f418f6622fdeca8d98213d7737b8af57c98e7b1a0c0023f9592d6391"),
        ("ae3d2018-93ed-4713-a18a-989fb7fba155", "30b5b01d3907302accf50f464eff4574d6926820456a9c85eb315b8c039bb806"),
    )),
    "arm64-14.32": ("14.32.31326", "14.32.17.2", (
        ("0cfb09bb-60ee-494a-887d-9697d4e466e4", "34e5ccf5a61d74699275148a0998ac886e207b17afb41e1314be8de2785a2741"),
        ("0cfb09bb-60ee-494a-887d-9697d4e466e4", "63290e3efa1396f9ca1d95b5611760782e373e9b81c6974fbc72d80b2651de97"),
        ("7c1e52e0-0921-4611-a6db-8243c58bc751", "14e9aab81eda03dae1868fdfdfe5e3c4ea31ffba22bd5c6f5334363e50ba3309"),
    )),
    "arm64-14.33": ("14.33.31629", "14.33.17.3", (
        ("46cf77c2-7256-4461-9633-adc977326715", "7613ff3ef537b655bbf4856440fb3540db050cae81448b0d374ec7c38c4ec907"),
        ("46cf77c2-7256-4461-9633-adc977326715", "2ad3dd28605ef2ed85ae830f960af253c67ff5eb691984b6d4a5c7cda1c3b4a0"),
        ("e6ede711-af5c-48ee-b244-feececdaa95b", "2d398c4b4c72dbaab7ff4d8a92ba4f343ad9cf04d96d89ee4d3430a46f5e978b"),
    )),
    "arm64-14.34": ("14.34.31933", "14.34.17.4", (
        ("7cb5aa78-965f-4d55-805f-316c7a25e443", "7514306113c2b77395bcf8f9fb3995b0aae6655b88eb58c3b31ff07277111206"),
        ("7cb5aa78-965f-4d55-805f-316c7a25e443", "aed273cb0db68f32fe4b0255798a06c65cb570c70d79bdd037d80ee37ae33e46"),
        ("1b6b241d-d8e4-4672-9bee-52ef8df1bf68", "fce55c0b84be28db6e5ceec6157f71d7825605ed292e771e039a816ea799cfbb"),
    )),
    "arm64-14.35": ("14.35.32215", "14.35.17.5", (
        ("90116cfe-2a21-46fe-bf66-459e56aefe3a", "159f01711a1b368d3a08136af5eaf23c615a0dc5fe4ca8e678d3e33822b82bb7"),
        ("90116cfe-2a21-46fe-bf66-459e56aefe3a", "d95fce2749fb73a0d8ad29aaf9e9f5d88da96060d46122265d56f0a11a467518"),
        ("ef18d041-6b38-4a45-a542-31422dc8cd6e", "4a281c90709417d61028f9ff8e29ecf0302be0ce511bb20c506f75cc23142757"),
    )),
    "arm64-14.36": ("14.36.32532", "14.36.17.6", (
        ("4412a7b5-bb37-4b87-9e51-4aa2d8e96aed", "c4fff0107284996a780c6f7e3ba621822abd80cee64491921cdf8b25010a488e"),
        ("4412a7b5-bb37-4b87-9e51-4aa2d8e96aed", "1d0fc5a8092b0901ccbcd6e6a459b8accd538f545d8e57d80bfb806a8465716c"),
        ("23f9f2bb-5f55-49ec-ab02-15b37631a807", "30265add8309eacf2a3052be69c57a0b50a475ddc802430039122380f16db4b1"),
    )),
    "arm64-14.37": ("14.37.32822", "14.37.17.7", (
        ("47b236ad-5505-4752-9d2b-5cf9795528bc", "5f08b5fe55de84130871c0b99d8c0dd36040d122236f0c70824d56cf72e8a4ae"),
        ("47b236ad-5505-4752-9d2b-5cf9795528bc", "ee931cdddc889b89899f0d8fe67d124cb202023aeb744437162018ea40a0f9e4"),
        ("d20d6abb-e5de-4a09-ad32-653cf6018975", "7c0d165795f0c7a84e76291fd86c95a5e77290cddfe95fe85a5e52cf7346c12f"),
    )),
    "arm64-14.38": ("14.38.33130", "14.38.17.8", (
        ("7320a60d-18e1-4e9b-9f8d-30ff7ee6cd6d", "550503c56f6d062b8a0683fb2bb04ad9cdf92b20963516469771fbf5f6f2f91b"),
        ("7320a60d-18e1-4e9b-9f8d-30ff7ee6cd6d", "0df477fc9f6466144beb0d09bf03fb9791f96fb5e62c4db267a092cf5732cb07"),
        ("4276ad73-5c96-443c-be24-4ecb1784abb4", "48fcd8cfb0f57dda11bb378cb452ac9b6c27ef898dc2a39ff55e33b0676442aa"),
    )),
    "arm64-14.39": ("14.39.33519", "14.39.17.9", (
        ("76697fd9-5c84-4e10-9209-374cb27a9f53", "d33ae164baa1fa7a3448a1d960f24e3eaf6de2bc4581bf48ca49bc60900ab320"),
        ("76697fd9-5c84-4e10-9209-374cb27a9f53", "8c6a2adebab9f427b067a6ae6ab0e5d0468b480b269ce21c387bd652443bcedf"),
        ("ec3eaa61-e46b-4bc9-8f37-6de6009fd3f6", "d19a67584e5daea9f95082152603fceb0c8a78cd662071457aa3bc0e72f27b85"),
    )),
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


# The first ARM64EC runtime requires the original Windows 11 UCRT.
ARM_CRT = {
    29: (
        ("8497e528-d106-4143-95eb-3deb1b2f4851", "6626cc8378eec97fd99dc5a6bfec31222fcdfeb15ce25741c1b7a5cb31934331"),
        ("8497e528-d106-4143-95eb-3deb1b2f4851", "d748a0682553cf45a5eb954bf5ac2f79b40082dceeed6fd51ee91c1589461238"),
        ("8497e528-d106-4143-95eb-3deb1b2f4851", "974ded13bffeb48bca9c33a5fce8f7a101256c966b09196d12d8fc3ed5ec23a6"),
    ),
    30: (
        ("345acb51-da78-41d4-8999-2ee01b5a37b5", "3a089306b1816ae3b2c3377466e5d420bfbdae785a75d1560a095d093f4b75f5"),
        ("345acb51-da78-41d4-8999-2ee01b5a37b5", "39482f8c5d8a343d9cb415905ec3a33a46fedb601141ff6c63bb43ab94578c45"),
        ("a6510c00-12c7-49ac-b44b-99c8011797b3", "4df2a441e29e4945774153e6c277d00f4909a3c3e81bb6ae59edf0300b18a9c1"),
    ),
    31: (
        ("b05a6e37-8582-4d77-8ced-cd1e767f66b0", "e32c1fc738f44bf9b833198046a29a847c1dc470758fe3c005bb22622579530d"),
        ("b05a6e37-8582-4d77-8ced-cd1e767f66b0", "ea13de822908a2fe647fe6377e8adc098a2ebe32493c8b1a7dea4191c6f7d052"),
        ("b05a6e37-8582-4d77-8ced-cd1e767f66b0", "c207285a35107949f76b8faa42b32853766686be6ed72c276277ede722c11888"),
    ),
    32: (
        ("0cfb09bb-60ee-494a-887d-9697d4e466e4", "81bbfdbeee539bd1f9c9b0afb3f475cb688d45b6bacd021336e7ac6caabeba57"),
        ("0cfb09bb-60ee-494a-887d-9697d4e466e4", "e160b77fad387331ad97dbf4349bbf4543ef113d3d2fede074f19e7c181b1324"),
        ("a60f89e2-a669-4bbd-8fea-50a4a6f2a565", "660fd6f8858ede6e8e1ddfaec2dea0539f690d40cc836e47fbd9cc8e44fdffb3"),
    ),
    33: (
        ("e6ede711-af5c-48ee-b244-feececdaa95b", "3a0857213b962f0abe85a9a27c444e724f024fd9d3f03c139e3fa0cf4119dd9c"),
        ("e6ede711-af5c-48ee-b244-feececdaa95b", "00921ce4a5a4a9ff9c4a4029dacb4852c8477bb1e26526d09f41e5535d131e77"),
        ("e6ede711-af5c-48ee-b244-feececdaa95b", "16e0a3d662b52c326e4a89cf780b347cf5bbaaa301d0c76f56cf7c239966787d"),
    ),
    34: (
        ("7cb5aa78-965f-4d55-805f-316c7a25e443", "8862f4fa42d0d360ce394880047ec759acc9b4872f9b4da67ac6201239ab6186"),
        ("7cb5aa78-965f-4d55-805f-316c7a25e443", "65e7f671b955200089bb49711ff2160cf4853a61b4aea2dcbd6c11c5b8ce035c"),
        ("00d979c1-44a2-4e99-9827-b536074cf5f1", "196e276c0b5637530cdfae25257e96d8f32613790fd84bd18ce6280cbaddfc1a"),
    ),
    35: (
        ("ef18d041-6b38-4a45-a542-31422dc8cd6e", "08db7a9b48f737a0036bd2df4408eb8cd9a6fdb25801edee09430ee7d05942a1"),
        ("ef18d041-6b38-4a45-a542-31422dc8cd6e", "b838deeb06d7f0d84febe9131b80d2ebc9f78903eb6004159f2a53f003df7d89"),
        ("ef18d041-6b38-4a45-a542-31422dc8cd6e", "f9b3999a9385dc74977ac408ed1e6fb50b5bf2e76d369651d9c46a6877963dc5"),
    ),
    36: (
        ("ab38c14f-dba4-49e0-b2bf-fa717a42bca9", "105997dc6194581095b6fa3bc4550c68afa89d89cd66bc4450667778b2044889"),
        ("ab38c14f-dba4-49e0-b2bf-fa717a42bca9", "de9e8ab7b732ac172b93572eabd10842ea1259f9dfce1a54259c60cc96ed1cb4"),
        ("0437df9b-8ab2-4455-a6f4-02ef32a09391", "7a196799d5056dbbd4744dce53b7bd4f79e98ef5e44feef25fc82602e9227592"),
    ),
    37: (
        ("47b236ad-5505-4752-9d2b-5cf9795528bc", "997a14057a16d5cd691d95dbaa28a8dced8a74de808bcbd4ad14ebc6591042bc"),
        ("47b236ad-5505-4752-9d2b-5cf9795528bc", "99256a0865a223a68d74f411cced630ad47243f9025f62e397a8f9995963751b"),
        ("25d19673-9575-4977-bd9f-7027ee9020ea", "8656c75ada4212991af5a62916c53d279b2a526564f83d7e70761029d4f756ac"),
    ),
    38: (
        ("618971f5-206f-44a8-9683-bc07bcc809d9", "d17d2633e953a991415c1f3e40b263a2e9727572caec14849a5e351aedb8110e"),
        ("618971f5-206f-44a8-9683-bc07bcc809d9", "1884196dca8dc6d626c513a41440ffd3ff412ebd54792e2dea59556b2edb6b74"),
        ("4276ad73-5c96-443c-be24-4ecb1784abb4", "29c8064a8e3b9124e3a2613e7a2dbe4f5a302d44ad8a27fc1d66110fde5e0d34"),
    ),
}


def arm_sdk(folder):
    package = "microsoft.windows.sdk.cpp.arm64"
    version = "10.0.22000.194"
    url = f"https://api.nuget.org/v3-flatcontainer/{package}/{version}/{package}.{version}.nupkg"
    with urlopen(url, timeout=120) as response:
        raw = response.read()
    if sha256(raw).hexdigest() != "3a8b6d867c00645da50e5fa6b2bfac815d68166ae0a26994a77fca84e8ed7d9d":
        raise ValueError("unexpected ARM64 Windows SDK package")
    folder.mkdir()
    with ZipFile(BytesIO(raw)) as archive:
        for name in archive.namelist():
            if name.lower().startswith(("c/um/arm64/", "c/ucrt/arm64/")) and name.lower().endswith(".lib"):
                (folder / Path(name).name).write_bytes(archive.read(name))


def arm_runtime(folder, minor):
    _, version, _ = TOOLSETS[f"arm64-14.{minor}"]
    folder.mkdir()
    names = ("CRT.ARM64.Desktop.base", "CRT.ARM64.Store.base", "PGO.ARM64.base")
    for package, pin in zip(names, ARM_CRT[minor], strict=True):
        raw = _fetch_package(version, package, *pin)
        with ZipFile(BytesIO(raw)) as archive:
            for name in archive.namelist():
                path = Path(name)
                if path.parent.name.lower() == "arm64" and path.suffix.lower() == ".lib":
                    output = folder / path.name
                    if not output.exists():
                        output.write_bytes(archive.read(name))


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
