#!/usr/bin/env python3
"""Preflight by default. With --publish, commit a reviewed snapshot and verify it."""

import argparse
import json
from pathlib import Path
import sys

import publication_plan as publication
from restore_worker import verify


def publish(args, commit):
    before = publication.plan(args)
    if not args.publish:
        return before
    # Stage only reviewed paths, never the surrounding work directory.
    changes = []
    for path, evidence in before["files"].items():
        local = args.shard / Path(path).relative_to(args.destination)
        verify(local, evidence["sha256"])
        changes.append((path, local))
    oid = commit(changes, args.expected_upstream, args.destination)
    print(f"Committed {oid}. Checking the published snapshot.", file=sys.stderr, flush=True)
    args.published = oid
    after = publication.plan(args)
    if after["files"] != before["files"]:
        raise ValueError("published files differ from preflight")
    return after


def upload(changes, parent, destination):
    from huggingface_hub import CommitOperationAdd, HfApi

    operations = [CommitOperationAdd(path_in_repo=p, path_or_fileobj=local) for p, local in changes]
    return HfApi(endpoint="https://huggingface.co").create_commit(
        repo_id=publication.DATASET, repo_type="dataset", revision="main", parent_commit=parent,
        operations=operations, commit_message=f"Add verified Gentoo debug inputs under {destination}",
    ).oid


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shard", type=Path)
    parser.add_argument("destination")
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--release-sources", required=True, type=Path)
    parser.add_argument("--release-objects", required=True, type=Path)
    parser.add_argument("--index-root", type=Path)
    parser.add_argument("--expected-upstream", required=True)
    parser.add_argument("--publish", action="store_true", help="write to the public dataset")
    parser.set_defaults(published=None)
    print(json.dumps(publish(parser.parse_args(), upload), indent=2, sort_keys=True))
