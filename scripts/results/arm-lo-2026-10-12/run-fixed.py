"""Run the existing suite with fixed samples and ordinary 95% intervals."""
import importlib.util
import sys
from pathlib import Path

source = Path(sys.argv.pop(1)).resolve()
sys.path.insert(0, str(source / 'scripts'))
spec = importlib.util.spec_from_file_location('fixed_suite', source / 'scripts/bench-large-cpp.py')
suite = importlib.util.module_from_spec(spec)
spec.loader.exec_module(suite)
suite.ROUNDS = 24
suite.INTERIM_ALPHA = {}
suite.FINAL_ALPHA = 0.05
raise SystemExit(suite.main())
