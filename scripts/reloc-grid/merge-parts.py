"""Reassemble one ELF architecture's filtered CI runs."""

import sys
from pathlib import Path

import grid
from reloc_grid_run import merge_parts


def merge(arch, directories):
    expected = [cell["id"] for cell in grid.cells_module(arch).enumerate_cells()]
    merge_parts(arch, directories, expected, Path(grid.RESULTS), options="none")


if __name__ == "__main__":
    merge(sys.argv[1], map(Path, sys.argv[2:]))
