//! Freestanding tests of direct links and mixed-producer relocatable links.
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, FREESTANDING, checked, finding, run};

pub fn compile_entry(c: &Case, source: &str) -> Result<()> {
    c.write("entry.c", source)?;
    checked(
        c.cmd(c.target.cc()).arg("-O1").args(FREESTANDING).args(["-fno-pic", "-c", "-o", "entry.o", "entry.c"]),
        10,
        false,
    )?;
    Ok(())
}

pub struct Links<'a> {
    pub direct: &'a [String],
    pub partial: &'a [String],
    pub before: &'a [String],
    pub after: &'a [String],
    pub gc: bool,
    pub prefix: &'a str,
}

impl Links<'_> {
    /// Compare the two direct links, the two partial objects, then the
    /// four possible ways of producing and consuming those partial objects.
    /// Only direct and partial reference outputs establish an oracle.
    pub fn check(&self, c: &Case, mut verify: impl FnMut(&str, Option<u64>, bool) -> Result<()>) -> Result<()> {
        let mut link = |output: &str,
                        inputs: &[String],
                        bald: bool,
                        partial: bool,
                        candidate: bool,
                        baseline: bool|
         -> Result<()> {
            let mut cmd = c.cmd(c.linker(bald)?);
            cmd.arg("--build-id=none");
            if partial {
                cmd.arg("-r");
            } else {
                cmd.args(["-e", "_start"]);
                if self.gc {
                    cmd.arg("--gc-sections");
                }
            }
            if bald {
                cmd.arg("--no-fork");
            }
            checked(cmd.args(["-o", output]).args(inputs), 10, candidate)?;
            let mut check = || -> Result<()> {
                let value = if partial {
                    None
                } else {
                    let result = run(&mut c.program(output), 10)?;
                    ensure!(
                        result.status.code() == Some(42) && result.stdout.len() == 8,
                        "{output}: {}, stdout {:?}, stderr {}",
                        result.status,
                        result.stdout,
                        String::from_utf8_lossy(&result.stderr)
                    );
                    Some(u64::from_le_bytes(result.stdout.try_into().unwrap()))
                };
                verify(output, value, baseline)
            };
            if candidate { check().map_err(finding) } else { check() }
        };
        let prefix = self.prefix;
        let sides = ["ref", "bald"];
        for (partial, inputs, kind) in [(false, self.direct, "direct"), (true, self.partial, "partial.o")] {
            for side in sides {
                let bald = side == "bald";
                link(&format!("{side}-{prefix}{kind}"), inputs, bald, partial, bald, !bald)?;
            }
        }
        for consumer in sides {
            for producer in sides {
                let mut inputs = self.before.to_vec();
                inputs.push(format!("{producer}-{prefix}partial.o"));
                inputs.extend_from_slice(self.after);
                let bald = consumer == "bald";
                link(
                    &format!("{prefix}{producer}-{consumer}"),
                    &inputs,
                    bald,
                    false,
                    bald || producer == "bald",
                    false,
                )?;
            }
        }
        Ok(())
    }
}
