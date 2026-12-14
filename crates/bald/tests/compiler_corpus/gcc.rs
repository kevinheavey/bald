use super::{Case, Run, Unqualified, invoke};
use anyhow::{Context, Result, ensure};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

struct Program<'a> {
    run: &'a Run,
    case: &'a Case,
    dir: PathBuf,
    driver: &'static str,
}

impl Program<'_> {
    fn flags(&self, index: usize, name: &str) -> Vec<String> {
        let input = if self.case.suite == "dg" { &self.case.name } else { name };
        let mut flags =
            if input.ends_with(".c") { self.run.defaults.c.clone() } else { self.run.defaults.other.clone() };
        if let Some(extra) = self.case.args.get(index) {
            flags.extend_from_slice(extra);
        }
        if self.run.opts.clang && self.case.suite == "torture" {
            // GCC-only optimization switches from the builtins driver.
            flags.retain(|f| {
                !matches!(
                    f.as_str(),
                    "-fno-tree-dse" | "-fno-tree-loop-distribute-patterns" | "-fno-tracer" | "-fno-ipa-ra"
                )
            });
        }
        flags.extend(self.run.opts.opt.iter().cloned());
        flags
    }

    fn compile(&self) -> Result<Vec<PathBuf>> {
        let mut objects = Vec::new();
        let root = self.run.work.join("gcc/gcc/testsuite");
        for (i, name) in std::iter::once(&self.case.name).chain(&self.case.extra).enumerate() {
            let obj = self.dir.join(format!("{i}.o"));
            let mut cmd = Command::new(self.driver);
            cmd.args(self.flags(i, name)).arg("-c").arg(root.join(name)).arg("-o").arg(&obj);
            invoke(&self.dir, &format!("compile-{i}"), &mut cmd, self.case.timeout.unwrap_or(60))?;
            ensure!(obj.is_file(), "no object for {name}");
            objects.push(obj);
        }
        if self.case.archive {
            let archive = self.dir.join("parts.a");
            let ar = if self.run.opts.clang { "llvm-ar" } else { "gcc-ar" };
            invoke(&self.dir, "archive", Command::new(ar).arg("rcs").arg(&archive).args(&objects[1..]), 300)?;
            objects.truncate(1);
            objects.push(archive);
        }
        Ok(objects)
    }

    fn link(&self, objects: &[PathBuf], bald: bool) -> Result<Vec<u8>> {
        let side = if bald { "bald" } else { "reference" };
        let dir = self.dir.join(side);
        fs::create_dir(&dir)?;
        let gnu = self.case.gnu && !self.run.opts.clang;
        let linker = if bald {
            if gnu { self.run.bald_bfd.clone() } else { self.run.bald_lld.clone() }
        } else if gnu {
            env::var_os("BALD_REFERENCE_GNU_LD")
                .map(PathBuf::from)
                .map(fs::canonicalize)
                .transpose()?
                .unwrap_or_else(|| PathBuf::from("ld.bfd"))
        } else {
            self.run.lld.clone()
        };
        let mut flags = self.flags(0, &self.case.name);
        flags.extend_from_slice(&self.case.link);
        let has = |option: &str| flags.iter().any(|arg| arg == option);
        let mut cmd = Command::new(self.driver);
        let bin = self.run.work.join("bin");
        cmd.env("CORPUS_LD", linker);
        if self.run.opts.clang {
            cmd.arg(format!("--ld-path={}", bin.join("ld").display()));
        } else {
            cmd.arg(format!("-B{}/", bin.display()));
        }
        // With --as-needed, library arguments must follow the objects that use them.
        cmd.args(flags.iter().filter(|arg| !arg.starts_with("-l")));
        if has("-x") {
            cmd.args(["-x", "none"]);
        }
        if !has("-r") && self.run.opts.gc {
            cmd.arg("-Wl,--gc-sections");
        }
        if bald {
            cmd.arg("-Wl,--no-fork,--threads=1");
        } else if !gnu {
            cmd.arg("-Wl,--threads=1");
        }
        cmd.args(objects);
        cmd.args(flags.iter().filter(|arg| arg.starts_with("-l")));
        if !has("-r") && !has("-nostdlib") {
            cmd.arg("-lm");
        }
        invoke(&dir, "link", cmd.args(["-o", "app"]), 120).with_context(|| format!("{side} link"))?;
        ensure!(
            dir.join("link.argv").is_file() && dir.join("app").is_file(),
            "{side} driver bypassed the selected linker or produced no output"
        );
        if self.case.action == "link" {
            return Ok(Vec::new());
        }
        ensure!(self.case.action == "run", "invalid action");
        invoke(&dir, "run", &mut Command::new("./app"), self.run.opts.timeout)
            .with_context(|| format!("{side} execution"))?;
        Ok(fs::read(dir.join("run.log"))?)
    }
}

pub(super) fn prepare(work: &Path) -> Result<()> {
    let bin = work.join("bin");
    fs::create_dir(&bin)?;
    let shim = bin.join("ld");
    fs::write(&shim, "#!/bin/sh\nprintf '%s\\0' \"$@\" > link.argv\nexec \"$CORPUS_LD\" \"$@\"\n")?;
    ensure!(Command::new("chmod").arg("+x").arg(shim).status()?.success(), "cannot install ld wrapper");
    Ok(())
}

pub(super) fn test(run: &Run, case: &Case) -> Result<()> {
    let dir = run.work.join("cases").join(&case.name);
    fs::create_dir_all(&dir)?;
    let cxx = case.name.ends_with(".C") || case.name.ends_with(".cc") || case.name.ends_with(".cpp");
    let driver = match (run.opts.clang, cxx) {
        (true, true) => "clang++",
        (true, false) => "clang",
        (false, true) => "g++",
        (false, false) => "gcc",
    };
    let program = Program { run, case, dir, driver };
    let objects = program.compile().context(Unqualified)?;
    let expected = program.link(&objects, false).context(Unqualified)?;
    let actual = program.link(&objects, true)?;
    if expected != actual {
        let dir = program.dir.join("reference");
        invoke(&dir, "repeat", &mut Command::new("./app"), run.opts.timeout).context(Unqualified)?;
        if expected != fs::read(dir.join("repeat.log"))? {
            return Err(anyhow::anyhow!("unstable reference output")).context(Unqualified);
        }
        anyhow::bail!("output differs from reference, see {}", program.dir.display());
    }
    if !run.opts.keep {
        fs::remove_dir_all(program.dir)?;
    }
    Ok(())
}
