#!/usr/bin/env python3
"""Shift a tree's owners into a user namespace's ID range, in place.

    shift-owner.py BASE_UID TREE...

Every uid/gid N below 65536 becomes BASE_UID + N; IDs already in the range are
left alone, so a rerun is a no-op. chown clears setuid/setgid bits and file
capabilities, so both are put back afterwards. run-builds.py runs its jobs
with `systemd-nspawn --private-users=BASE_UID:65536` on trees shifted like
this: container root is then an unprivileged host user.
"""

import os
import sys

CAP = "security.capability"


def shift(path: str, base: int) -> int:
    st = os.lstat(path)
    uid = st.st_uid + base if st.st_uid < 65536 else st.st_uid
    gid = st.st_gid + base if st.st_gid < 65536 else st.st_gid
    if (uid, gid) == (st.st_uid, st.st_gid):
        return 0
    link = os.path.islink(path)
    cap = None
    if not link:
        try:
            cap = os.getxattr(path, CAP)
        except OSError:
            pass
    os.lchown(path, uid, gid)
    if not link:
        os.chmod(path, st.st_mode & 0o7777)
        if cap is not None:
            try:
                os.setxattr(path, CAP, cap)
            except OSError as e:
                print(f"{path}: file capability not restored: {e}", file=sys.stderr)
    return 1


def main() -> int:
    base = int(sys.argv[1])
    if base % 65536 or base < 65536:
        sys.exit("BASE_UID must be a positive multiple of 65536")
    changed = 0
    for tree in sys.argv[2:]:
        changed += shift(tree, base)
        for root, dirs, files in os.walk(tree):
            for name in dirs + files:
                changed += shift(os.path.join(root, name), base)
    print(f"{changed} entries shifted")
    return 0


if __name__ == "__main__":
    sys.exit(main())
