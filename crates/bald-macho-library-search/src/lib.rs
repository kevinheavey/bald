//! In what order names are searched in dylibs. As with Apple's linkers, public
//! libraries that others only pass on come after the whole command line, and
//! what objects ask for after that.

pub mod exporters;
pub mod order;

/// Where dylibs come in the search for names. The command line is a round, and
/// so is each time that objects ask for libraries. These are searched after all
/// earlier ones, although their load commands are sorted.
#[derive(Clone, Default)]
pub struct Places {
    /// Of each dylib.
    pub inputs: Vec<usize>,
    /// Of what the dylibs of each round only pass on.
    pub ends: Vec<usize>,
}

impl Places {
    /// The first of `inputs` on the command line, and no others.
    pub fn command(inputs: usize) -> Self {
        Self { inputs: (0..inputs).collect(), ends: vec![inputs] }
    }

    /// The place of the next input, if `inputs` of the dylibs are known.
    pub fn next(&self) -> usize {
        self.inputs.len() + self.ends.len()
    }

    pub fn end_round(&mut self) {
        self.ends.push(self.next());
    }

    /// The round of a dylib.
    pub fn round(&self, input: usize) -> usize {
        self.ends.partition_point(|&end| end < self.inputs[input])
    }
}

/// The names that options of objects ask for, and whether each is a library.
/// As Apple's linkers and LLD do, by name, frameworks before libraries: the
/// directory chosen by library search cannot change binding order.
pub fn autolinked_names(
    options: &[Vec<String>],
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> std::collections::BTreeSet<(bool, String)> {
    let mut names = std::collections::BTreeSet::new();
    for option in options {
        let mut words = option.iter();
        while let Some(flag) = words.next() {
            let name = if flag == "-framework" {
                words.next().map(|name| (false, name.clone()))
            } else {
                flag.strip_prefix("-l").map(|name| (true, name.to_owned()))
            };
            let Some(name) = name else {
                // As ld64, warn of any other option (a dropped -weak_framework links strong).
                diagnostics.warn(format_args!("unknown linker option ignored: '{}'", option.join(" ")));
                break;
            };
            names.insert(name);
        }
    }
    names
}
