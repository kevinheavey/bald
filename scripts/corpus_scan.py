"""A search for secrets and personal data in files that are to be published. Used by the check of brew-corpus."""

from pathlib import Path
import re
import subprocess
import sys
import urllib.request

from corpus_store import fresh

# In one-byte text; `wide` makes the same for UTF-16.
PATTERNS = {
    "address": r"[A-Za-z0-9][A-Za-z0-9._%+\-]{0,63}@(?:[A-Za-z0-9\-]{1,63}\.){1,5}[A-Za-z]{2,10}",
    "token": r"(?:[Hh]i)?gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,}|AKIA[0-9A-Z]{16}|AIza[0-9A-Za-z_\-]{35}|xox[abprs]-[0-9A-Za-z\-]{10,}"
             r"|hf_[A-Za-z0-9]{30,}|sk-[A-Za-z0-9_\-]{20,}|eyJ[A-Za-z0-9_\-]{15,}\.[A-Za-z0-9_\-]{15,}\.|npm_[A-Za-z0-9]{36}|glpat-[0-9A-Za-z_\-]{20}"
             r"|sig=[A-Za-z0-9%]{40,}|[Aa]uthorization: *(?:[Bb]earer|[Bb]asic|[Tt]oken) +[!-~]{8,}",
    "key": r"-----BEGIN [A-Z ]{0,30}PRIVATE KEY-----",
    "environment": r"(?:GITHUB_[A-Z_]+|ACTIONS_[A-Z_]+|RUNNER_[A-Z_]+|AZURE_[A-Z_]+|COMPUTERNAME|USERNAME|USERPROFILE|USERDOMAIN|LOGONSERVER"
                   r"|PROCESSOR_IDENTIFIER|APPDATA|LOCALAPPDATA|HOMEPATH|SESSIONNAME|SystemRoot|PATHEXT|ImageVersion)=[ -~]{1,80}",
    "home": r"(?:[A-Za-z]:[\\/]+(?:[Uu]sers|USERS|Documents and Settings)[\\/]+|/home/|/Users/|/root/)[A-Za-z0-9._ \-]{1,40}[\\/]",
}
# GitHub's Windows machines have the one user and Tart's guests the other, and Boost.Spirit's headers are in boost/spirit/home/classic.
# The library HiGHS has functions such as Highs_getStringOptionValue, and a GitHub token starts with ghs_.
# ZLMediaKit's src/Rtmp/Rtmp.cpp has a server's handshake as numbers, with the address of that server's author, which no search for text finds.
KNOWN = re.compile(rb"[Hh]ighs_[A-Za-z0-9]+|simple-rtmp-server-winlin-\w+@126\.com(?:mediaki)?|[A-Za-z]:[\\/]+[Uu]sers[\\/]+runneradmin[\\/]|/home/classic/|/Users/admin/")
PRIVATE_DOMAINS = ("LOCAL", "LAN", "HOME", "INTERNAL", "CORP", "INTRANET", "PRIVATE")
DOMAINS = "https://data.iana.org/TLD/tlds-alpha-by-domain.txt"
# One of each, so that a pattern that finds nothing is known to work.
PLANTED = {"address": "some.one@mail.example.org", "token": "ghp_"+"a1B2"*9, "key": "-----BEGIN RSA PRIVATE KEY-----", "environment": "GITHUB_ACTOR=someone",
           "home": r"C:\Users\someone\x"}


def wide(pattern):
    """The pattern with a zero after each character that it matches."""
    parts = re.findall(r"\[(?:\\.|[^\]])*\]|\\.|\(\?:|\{[\d,]*\}|.", pattern)
    return "".join(part if part in ("(?:", ")", "|", "?", "+", "*") or part[0] == "{" and part[-1] == "}" else rf"(?:{part}\x00)" for part in parts)


def scan(folder):
    """All that the patterns find in a directory's files: (what, text, file's name)."""
    found = set()
    for what, pattern in PATTERNS.items():
        done = subprocess.run(["rg", "-a", "-o", "--null", "--no-config", "--no-ignore", "--hidden", "--no-heading", "--no-line-number", "--with-filename",
                               "--encoding", "none", "-e", f"(?-u){pattern}", "-e", f"(?-u){wide(pattern)}", str(folder)], stdout=subprocess.PIPE)
        if done.returncode > 1:
            sys.exit(f"the search for {what} failed")
        for line in done.stdout.split(b"\n"):
            if line:
                name, text = line.split(b"\0", 1)
                found.add((what, text.replace(b"\0", b""), Path(name.decode()).name))
    return found


def works(work):
    """Whether each pattern finds what is planted, in both encodings."""
    place = fresh(work/"planted")
    for what, text in PLANTED.items():
        (place/what).write_bytes(b"\1\2\0"+text.encode()+b"\0\3")
        (place/f"{what}-wide").write_bytes(b"\1\2\0"+text.encode("utf-16-le")+b"\0\0\3")
    if missed := {(what, name) for what in PLANTED for name in (what, f"{what}-wide")}-{(what, name) for what, _, name in scan(place)}:
        sys.exit(f"the search does not find {sorted(missed)}")
    fresh(place).rmdir()


def no_address(text, domains):
    """Whether what looks like an address cannot be one: compiled data has such rows of letters by chance.

    Microsoft's compiler names a precompiled header by the path of its object with the alphabet reversed, U for a
    backslash and O for a dot: `...Olyq@name` is `....obj`. Such a path may not be in a user's directory.

    No address has a dot right before the @, or two in a row. In a table of numbers with one digit after the point, many have bytes
    that read `ffff`, and @ is the last byte of those from 2 to 32: `ffffNcL@ffff.mL`. One of six bytes, `x@y.zz`, turns up by chance: hashes of types in debug
    information had two in ten thousand files. Tables that count up in LLVM's debug information have rows such as
    `L,C?L-C@L.CAL/CBL0`: at most three letters, at a domain of one letter. Those are chance too, except at .com, .net and .org.
    So are names of up to four letters at a domain of three parts or more that are all of one letter but the last, `ZQH@2.3.ZS`.
    Machine code has them with names of up to eight letters, of which some are digits or capitals, `8-im8NE@8.in`.
    No part of a domain starts or ends with a hyphen. A name of up to eight letters at a domain that does not exist is chance, unless the
    domain is one of those for private networks, and so is one of up to three at a domain in mixed case, `m0M@Gz.RS`, for which
    `Example.Com` counts if the name has less than three.
    A longer name is always reported, and so is a short one at what can be a domain."""
    user, _, domain = text.decode("latin-1").partition("@")
    if user.endswith(".") or ".." in user or len(text) <= 6 or user.endswith("Olyq") and "UfhvihU" not in user:
        return True
    parts = domain.split(".")
    if user.startswith("ffff") and parts[0] == "ffff":
        return True
    if any(part.startswith("-") or part.endswith("-") for part in parts):
        return True
    last = parts[-1].upper()
    if (len(user) <= 3 or len(user) <= 8 and re.search("[A-Z0-9]", user)) and len(parts) == 2 and len(parts[0]) == 1 and not last.startswith(("COM", "NET", "ORG")):
        return True
    if len(user) <= 4 and len(parts) > 2 and all(len(part) == 1 for part in parts[:-1]):
        return True
    exists = any(last[:end] in domains for end in range(2, len(last)+1))
    if len(user) <= 8 and not exists and not last.startswith(PRIVATE_DOMAINS):
        return True
    return len(user) <= 3 and domain not in (domain.lower(), domain.upper(), *([domain.title()] if len(user) == 3 else []))


def endings(what, text):
    """The text, and for an address also what is left without its first letters: in a program another text can stand right before it."""
    user = text.partition(b"@")[0] if what == "address" else b""
    return [text, *(text[at:] for at in range(1, len(user)-4))]


def domains():
    """All top-level domains."""
    with urllib.request.urlopen(DOMAINS, timeout=60) as answer:
        found = set(answer.read().decode().split("\n")[1:-1])
    if len(found) < 1000 or "COM" not in found:
        sys.exit(f"{DOMAINS} is not the list of domains")
    return found
