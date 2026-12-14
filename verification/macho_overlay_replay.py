"""Check the original Mach-O overlay handoff at b2a5fe632e and its parent."""

from macho_replay import archived, verify

FIX = "b2a5fe632e7d62e5e8a1c539660f6b8b3791e66a"


def extract(revision):
    source = archived(revision, "incr-image", "overlay")

    def method(name):
        start = source.index(f"fn {name}(")
        return source[start:source.index("\n    }", start) + 6]

    start = source.index("fn copy_partial(")
    helpers = source[start:source.index("#[cfg(kani)]", start)]
    return f"""
impl<'i> Overlay<'i> {{
    {method("allow_linkedit_writes")}
    {method("write")}
    {method("write_inner")}
}}
{helpers}
"""


if __name__ == "__main__":
    verify(__file__, FIX, extract, "one_page_write_must_finish_or_refuse", "!self.visited", 5)
