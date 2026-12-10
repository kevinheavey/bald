use serde_json::Value;

use super::{python, successful};

mod build_capture;
mod incremental_policy;
mod macho_capture;
mod payback;
mod scorecard_family;
mod stats;

fn evaluate(code: &str, input: Value) -> Value {
    let program = format!(
        "import json, sys\nfrom script_support import load_script\ndata = json.loads(sys.argv[1])\n{code}\nprint(json.dumps(result))"
    );
    let output = successful(python().args(["-c", &program, &input.to_string()]));
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!("{error}: invalid JSON from Python: {}", String::from_utf8_lossy(&output.stdout))
    })
}
