"""Select the release binary variant and source-built tools for one target."""
import json
from pathlib import Path

LOCK = json.loads(Path(__file__).with_name("inputs.json").read_bytes())
TARGETS = LOCK["targets"]
PROTO = "x11-base/xorg-proto-2025.1"
MIME = "x11-misc/shared-mime-info-2.5.1"
DAEMON = "x11-misc/notification-daemon-3.20.0-r1"


def binaries(cpv):
    return LOCK["common"] | LOCK[TARGETS[cpv]["group"]]


def support(cpv):
    shared = [PROTO, MIME]
    if cpv == DAEMON:
        shared.extend(["dev-python/docutils-0.23", "dev-util/gdbus-codegen-2.88.4"])
    return shared
