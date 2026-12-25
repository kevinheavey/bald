#!/usr/bin/python3
"""Select one version per category/package from the pinned Gentoo tree.

Runs inside the corpus base root (needs the `portage` module). Prefers the
best visible stable amd64 version, then the best testing (~amd64) version.
Everything else is reported with a reason. Writes JSON lines to stdout.
"""

from __future__ import annotations

import json
import os
import sys

import portage
from portage.dep import use_reduce
from portage.exception import InvalidDependString

SKIP_CATEGORIES = {"virtual", "acct-user", "acct-group", "sec-keys"}


def make_db(keywords: str):
    env = dict(os.environ, ACCEPT_KEYWORDS=keywords)
    settings = portage.config(config_root="/", target_root="/", env=env)
    return portage.portdbapi(mysettings=settings)


def main() -> int:
    stable = make_db("amd64")
    testing = make_db("amd64 ~amd64")
    for cp in sorted(stable.cp_all()):
        category = cp.split("/", 1)[0]
        row: dict = {"cp": cp}
        if category in SKIP_CATEGORIES:
            row["status"] = "skipped"
            row["reason"] = f"category {category} installs no native code"
            print(json.dumps(row))
            continue
        best = stable.xmatch("bestmatch-visible", cp)
        keyword = "amd64"
        if not best:
            best = testing.xmatch("bestmatch-visible", cp)
            keyword = "~amd64"
        if not best:
            row["status"] = "unavailable"
            reasons = []
            for cpv in stable.xmatch("match-all", cp):
                try:
                    masks = portage.getmaskingstatus(cpv, settings=testing.settings, portdb=testing)
                except Exception as e:  # noqa: BLE001 - report, never abort
                    masks = [f"error: {e}"]
                reasons.append({"cpv": cpv, "masks": masks})
            row["versions"] = reasons
            print(json.dumps(row))
            continue
        aux = dict(
            zip(
                ["SLOT", "LICENSE", "RESTRICT", "PROPERTIES", "INHERITED", "SRC_URI", "BDEPEND", "EAPI"],
                testing.aux_get(
                    best,
                    ["SLOT", "LICENSE", "RESTRICT", "PROPERTIES", "INHERITED", "SRC_URI", "BDEPEND", "EAPI"],
                ),
            )
        )
        try:
            restrict = set(use_reduce(aux["RESTRICT"], matchall=True, flat=True))
        except InvalidDependString:
            restrict = set(aux["RESTRICT"].split())
        row.update(
            status="selected",
            cpv=best,
            keyword=keyword,
            slot=aux["SLOT"],
            license=aux["LICENSE"],
            restrict=sorted(restrict),
            properties=aux["PROPERTIES"],
            inherited=aux["INHERITED"].split(),
            has_sources=bool(aux["SRC_URI"].strip()),
            eapi=aux["EAPI"],
        )
        if "fetch" in restrict:
            row["status"] = "excluded"
            row["reason"] = "RESTRICT=fetch (sources need manual download)"
        elif "live" in aux["PROPERTIES"].split():
            row["status"] = "excluded"
            row["reason"] = "live ebuild"
        print(json.dumps(row))
    return 0


if __name__ == "__main__":
    sys.exit(main())
