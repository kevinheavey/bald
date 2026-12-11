"""Reassemble one PE/COFF architecture's filtered CI runs."""

import sys
from pathlib import Path

import grid
from reloc_grid_run import merge_parts


if __name__ == "__main__":
    arch = sys.argv[1]
    expected = [cell["id"] for cell in grid.cells.enumerate_cells(arch)]
    merge_parts(arch, map(Path, sys.argv[2:]), expected, Path(grid.RESULTS))
