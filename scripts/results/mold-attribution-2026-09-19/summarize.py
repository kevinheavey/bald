"""Paired ratios and fixed-workload bootstrap intervals for the diagnostic."""
import json
import math
import random
import re
import statistics
from pathlib import Path

root = Path(__file__).resolve().parent
report = json.loads((root / 'replay.json').read_text())
contrasts = {
    'cpp-source-improvement': ('cpp-aug-system', 'cpp-sep-system'),
    'cpp-to-rust-system': ('cpp-sep-system', 'rust-no-pgo-system'),
    'mimalloc-without-pgo': ('rust-no-pgo-system', 'rust-no-pgo-mimalloc'),
    'mimalloc-with-pgo': ('rust-pgo-system', 'rust-pgo-mimalloc'),
    'pgo-with-mimalloc': ('rust-no-pgo-mimalloc', 'rust-pgo-mimalloc'),
    'pgo-with-system': ('rust-no-pgo-system', 'rust-pgo-system'),
    'total-replacement': ('cpp-aug-system', 'rust-pgo-mimalloc'),
    'mold-over-bald': ('rust-pgo-mimalloc', 'bald'),
}
rng = random.Random(13892)
summary = {'definition': 'Numerator/denominator time: >1 means denominator faster. exp(median(log paired ratio)); equal-workload geometric mean. Intervals are paired percentile bootstraps with 10000 resamples, fixed four workloads, not generalization intervals.', 'filesystems': {}}
for fs in report['filesystems']:
    out = {}
    for label, (a, b) in contrasts.items():
        logs_by_project = []
        projects = {}
        for row in report['results']:
            a_values = row['samples_ms'][fs + ':' + a]
            b_values = row['samples_ms'][fs + ':' + b]
            assert len(a_values) == len(b_values) == report['runs']
            logs = [math.log(x / y) for x, y in zip(a_values, b_values)]
            logs_by_project.append(logs)
            boot = sorted(math.exp(statistics.median(rng.choices(logs, k=len(logs)))) for _ in range(10000))
            projects[row['project']] = {'ratio': math.exp(statistics.median(logs)), 'ci95': [boot[250], boot[9749]]}
        ratio = math.exp(statistics.mean(statistics.median(logs) for logs in logs_by_project))
        boot = sorted(math.exp(statistics.mean(statistics.median(rng.choices(logs, k=len(logs))) for logs in logs_by_project)) for _ in range(10000))
        out[label] = {'ratio': ratio, 'less_time_percent': 100 * (1 - 1 / ratio), 'ci95': [boot[250], boot[9749]], 'projects': projects}
    summary['filesystems'][fs] = out
(root / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
for fs, comparisons in summary['filesystems'].items():
    print(fs)
    for label, result in comparisons.items():
        print(label, f"{result['ratio']:.3f}x, {result['less_time_percent']:.1f}% less time, CI {result['ci95']}")

if (root / 'profiles.json').exists():
    profiles = json.loads((root / 'profiles.json').read_text())
    summary = []
    phases = ('all', 'read_input_files', 'before_copy', 'resolve_symbols',
              'create_merged_sections', 'scan_relocations', 'compute_section_sizes',
              'open_file', 'copy', 'copy_chunks')
    for project in ('onefetch', 'rainfrog'):
        for arm in ('cpp-aug-system', 'cpp-sep-system', 'rust-pgo-mimalloc'):
            parsed = []
            for row in profiles:
                if row['project'] == project and row['arm'] == arm:
                    parsed.append({m[4]: float(m[3]) * 1000
                                   for line in row['diagnostic'].splitlines()
                                   if (m := re.fullmatch(r'\s*([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+(\S+)\s*', line))})
            assert len(parsed) == 3
            summary.append(dict(project=project, arm=arm,
                                median_phase_ms={key: statistics.median(p[key] for p in parsed) for key in phases}))
    (root / 'profile-summary.json').write_text(json.dumps(summary, indent=2) + '\n')
