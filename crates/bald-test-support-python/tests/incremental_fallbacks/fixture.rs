use super::matrix::{Edit, Scenario};

pub(super) struct State {
    constant: i32,
    steps: usize,
    array: u32,
    data: i32,
    string: &'static str,
    helper: bool,
    call: bool,
    new_data: bool,
}

impl State {
    pub(super) fn new(edit: Option<Edit>) -> Self {
        let mut state = Self {
            constant: 7,
            steps: 0,
            array: 2,
            data: 11,
            string: "alpha",
            helper: false,
            call: false,
            new_data: false,
        };
        match edit {
            Some(Edit::Constant(value)) => state.constant = value,
            Some(Edit::Steps(value)) => state.steps = value,
            Some(Edit::Array(value)) => state.array = value,
            Some(Edit::Data(value)) => state.data = value,
            Some(Edit::String(value)) => state.string = value,
            Some(Edit::Helper(value)) => state.helper = value,
            Some(Edit::Call(value)) => state.call = value,
            Some(Edit::NewData(value)) => state.new_data = value,
            None => {}
        }
        state
    }

    pub(super) fn source(&self, scenario: &Scenario) -> String {
        let Self { constant, steps, array, data, string, helper, call, new_data } = *self;
        if scenario.fold_candidate {
            let addend = constant - 7;
            return format!(
                "__attribute__((noinline)) int candidate(int x){{return x*3+{addend};}} \
                 int stable(int); int run(int x){{return candidate(x)+stable(x);}}"
            );
        }
        if scenario.pure {
            let nops = "nop\\n".repeat(steps);
            let addend = scenario.pointer_addend;
            if addend != 0 {
                return format!(
                    "extern volatile unsigned long callback; int run(int x) {{ unsigned long here; \
                    __asm__ volatile(\"{nops}leaq _run{addend:+}(%%rip), %0\" : \"=r\"(here)); \
                    return callback == here ? x * 3 + {constant} : -1; }}\n"
                );
            }
            let declaration = if scenario.pointer { "extern int (*volatile callback)(int);" } else { "" };
            let result = if scenario.pointer {
                format!("callback == run ? (x * 3 + {constant}) : -1")
            } else {
                format!("x * 3 + {constant}")
            };
            return format!("{declaration}int run(int x) {{ __asm__ volatile(\"{nops}\"); return {result}; }}\n");
        }
        let extra = "x = (x * 3 + 1) & 32767;".repeat(steps);
        let helper_def = if helper { "__attribute__((noinline)) int added(int x) { return x + 9; }" } else { "" };
        let more = if helper { "+ added(x)" } else { "" };
        let call = if call { "+ other(x)" } else { "" };
        let data_def = if new_data { "volatile int fresh = 13;" } else { "" };
        let new_ref = if new_data { "+ fresh" } else { "" };
        let source = format!(
            "volatile int values[{array}] = {{{data}, 2}};\nvolatile const char message[] = \"{string}\";\n\
             int stable(int); int other(int); {helper_def} {data_def}\n\
             __attribute__((noinline)) int run(int x) {{ {extra} \
             return stable(x) + {constant} + values[x & 1] + message[x & 1] {call} {more} {new_ref}; }}\n"
        );
        if scenario.payload_mib == 0 {
            source
        } else {
            format!(
                "volatile const char audit_payload[{} * 1024 * 1024] = {{{constant}}};\n{}",
                scenario.payload_mib,
                source.replace("return stable(x)", "return audit_payload[0] + stable(x)")
            )
        }
    }

    pub(super) fn unit(&self, name: &str) -> String {
        format!("int {name}(void) {{ return {}; }}", self.constant)
    }
}

pub(super) fn stable_unit(scenario: &Scenario) -> String {
    let mut source = String::new();
    if scenario.ballast_mib != 0 {
        source.push_str(&format!(
            "__attribute__((section(\"__DWARF,__debug_audit\"))) volatile const char audit_ballast[{} * 1024 * 1024] = {{1}};",
            scenario.ballast_mib
        ));
    }
    if scenario.pointer_addend != 0 {
        source.push_str(&format!(
            "int run(int); volatile unsigned long callback = (unsigned long)run {:+};",
            scenario.pointer_addend
        ));
    } else if scenario.pointer {
        source.push_str("int run(int); int (*volatile callback)(int) = run;");
    }
    source.push_str("int stable(int x) { return x * 3; } int other(int x) { return x + 19; }");
    source
}
