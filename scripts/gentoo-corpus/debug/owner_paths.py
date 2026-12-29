#!/usr/bin/env python3
"""Offline path evidence for Gentoo debug captures. See owner-paths.md."""

import argparse
import hashlib
import json
import posixpath
import re
import tarfile
from collections import defaultdict, deque
from pathlib import Path

BASE_SHA256 = "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843"


def contents(cpv, data):
    digest = hashlib.sha256(data).hexdigest()
    for number, line in enumerate(data.decode().splitlines(), 1):
        kind, _, rest = line.partition(" ")
        if kind == "obj":
            path, md5, _ = rest.rsplit(" ", 2)
            if not re.fullmatch("[0-9a-f]{32}", md5):
                raise ValueError(f"bad MD5 at {cpv}:{number}")
            field = {"md5": md5}
        elif kind == "sym":
            path, target = rest.rsplit(" ", 1)[0].split(" -> ", 1)
            field = {"target": target}
        else:
            continue
        if not path.startswith("/") or ".." in path.split("/"):
            raise ValueError(f"invalid VDB path at {cpv}:{number}")
        yield dict(
            cpv=cpv, kind=kind, path=path, line=number, contents_sha256=digest, **field
        )


class Base:
    """Index VDB names through directory links, retaining every claim."""

    def __init__(self, archive):
        self.archive = archive
        self.members = {}
        self.claims = defaultdict(list)
        self.hashes = {}
        databases = {}
        for member in archive:
            name = "/" + member.name.removeprefix("./")
            if name in self.members:
                raise ValueError(f"duplicate member {name}")
            self.members[name] = member
            match = re.fullmatch(r"/var/db/pkg/([^/]+/[^/]+)/CONTENTS", name)
            if match:
                databases[match[1]] = member
        if not databases:
            raise ValueError("no installed VDB")
        for cpv, member in sorted(databases.items()):
            data = archive.extractfile(member).read()
            for claim in contents(cpv, data):
                parent, leaf = posixpath.split(claim["path"])
                directory, links = self.resolve(parent, indexing=True)
                if links:
                    claim["parent_links"] = links
                self.claims[posixpath.join(directory, leaf)].append(claim)

    def resolve(self, path, indexing=False):
        """Walk in the archive namespace. Apply .. after link expansion."""
        if not path.startswith("/") or "\0" in path:
            raise ValueError("expected absolute guest path")
        pending = deque(path.split("/"))
        here, links = "/", []
        while pending:
            part = pending.popleft()
            if part in ("", "."):
                continue
            if part == "..":
                if here == "/":
                    raise ValueError("path escapes guest root")
                here = posixpath.dirname(here)
                continue
            name = posixpath.join(here, part)
            member = self.members.get(name)
            if member and member.issym():
                if len(links) == 40:
                    raise ValueError("too many symlinks")
                target = member.linkname
                links.append({"link": name, "target": target})
                if target.startswith("/"):
                    here = "/"
                pending.extendleft(reversed(target.split("/")))
            else:
                if pending and not indexing and (not member or not member.isdir()):
                    raise ValueError(f"missing or non-directory component {name}")
                here = name
        return here, links

    def fingerprint(self, name):
        if name not in self.hashes:
            data = self.archive.extractfile(self.members[name]).read()
            self.hashes[name] = {
                "size": len(data),
                "sha256": hashlib.sha256(data).hexdigest(),
                "md5": hashlib.md5(data, usedforsecurity=False).hexdigest(),
            }
        return self.hashes[name]

    def inspect(self, path, cwd="/", item=None):
        row = {"path": path, "owner": None, "issues": []}
        issues = row["issues"]
        absolute = posixpath.join(cwd, path)
        try:
            real, links = self.resolve(absolute)
        except ValueError as error:
            issues.append(str(error))
            return row
        row.update(real=real, symlinks=links, claims=self.claims.get(real, []))
        if item is not None:
            row["capture"] = {
                k: item.get(k) for k in ("sha256", "size", "real", "symlinks")
            }
        member = self.members.get(real)
        owners = set()
        for link in links:
            claims = self.claims.get(link["link"], [])
            if claims:
                row.setdefault("link_claims", {})[link["link"]] = claims
                if len(claims) != 1 or claims[0].get("target") != link["target"]:
                    issues.append("ambiguous or inconsistent VDB link")
                # Directory links route the lookup, they do not own children.
                if member and self.resolve(link["link"])[0] == real:
                    owners.update(c["cpv"] for c in claims)
        if not member or not (member.isfile() or member.islnk()):
            issues.append("no regular base file")
            return row
        base = row["base"] = self.fingerprint(real)
        claims = row["claims"]
        if not claims:
            issues.append("no VDB object")
        elif len(claims) > 1:
            issues.append("VDB path collision")
        else:
            owners.add(claims[0]["cpv"])
            if claims[0].get("md5") != base["md5"]:
                issues.append("VDB object digest mismatch")
        if len(owners) > 1:
            issues.append("conflicting link and object owners")
        if item is not None:
            if (
                "error" in item
                or type(item.get("size")) is not int
                or any(item.get(k) != base[k] for k in ("sha256", "size"))
            ):
                issues.append("missing or mismatched capture bytes")
            if item.get("real") is not None and item["real"] != real:
                issues.append("capture real path mismatch")
            chain = []
            for link in links:
                if link not in chain:
                    chain.append(link)
            if item.get("symlinks", []) != chain:
                issues.append("capture symlink mismatch")
            if not issues:
                row["owner"] = owners.pop()
        elif not issues:
            row["base_owner"] = owners.pop()
        return row


def audit(base, records, installed=None):
    rows = []
    groups = defaultdict(list)
    for filename in records:
        raw = filename.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        record = json.loads(raw)
        for field in ("inputs", "response_files"):
            items = record[field] if field == "inputs" else record.get(field, [])
            for index, item in enumerate(items):
                row = base.inspect(item["path"], record["cwd"], item)
                row.update(record_sha256=digest, field=field, index=index)
                if installed is not None and "real" in row:
                    names = {
                        row["path"],
                        row["real"],
                        posixpath.join(record["cwd"], row["path"]),
                    }
                    names.update(c["path"] for c in row["claims"])
                    found = {k: installed[k] for k in sorted(names) if k in installed}
                    row["installed_claims"] = found
                    if row["owner"] and any(v != row["owner"] for v in found.values()):
                        row["issues"].append("installed owner conflict")
                        row["owner"] = None
                rows.append(row)
                if "capture" in row:
                    groups[row["real"]].append(row)
    for group in groups.values():
        if len({(r["capture"]["sha256"], r["capture"]["size"]) for r in group}) > 1:
            for row in group:
                row["owner"] = None
                row["issues"].append("capture path collision")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-tar", required=True, type=Path)
    parser.add_argument("--installed", type=Path, help="local records/installed.json")
    parser.add_argument("--path", action="append", default=[], help="base-only probe")
    parser.add_argument("records", nargs="*", type=Path)
    args = parser.parse_args()
    if not (args.path or args.records):
        parser.error("supply paths or capture records")
    report = {"base_tar_sha256": BASE_SHA256}
    installed = None
    if args.installed:
        raw = args.installed.read_bytes()
        report["installed_sha256"] = hashlib.sha256(raw).hexdigest()
        installed = json.loads(raw)["input_owners"]
        if not isinstance(installed, dict) or not args.records:
            parser.error("--installed requires an input_owners map and capture records")
    with args.base_tar.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != BASE_SHA256:
            parser.error("wrong base tar SHA-256")
        stream.seek(0)
        with tarfile.open(fileobj=stream, mode="r:") as archive:
            base = Base(archive)
            rows = audit(base, args.records, installed)
            probes = [base.inspect(path) for path in args.path]
    if not args.path and not rows:
        parser.error("no input observations")
    print(
        json.dumps(dict(report, probes=probes, inputs=rows), indent=2, sort_keys=True)
    )
    return int(any(row["issues"] for row in rows + probes))


if __name__ == "__main__":
    raise SystemExit(main())
