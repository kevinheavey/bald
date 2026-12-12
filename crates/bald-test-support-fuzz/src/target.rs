use crate::{Case, Target, checked, symlink, which};
use anyhow::Result;
use bald_test_support_lld::{Flavor, reference_lld_path};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

pub(crate) const TARGETS: [Target; 5] = [
    Target { name: "x86_64", triple: None, qemu: None, cflags: &[] },
    Target { name: "aarch64", triple: Some("aarch64-linux-gnu"), qemu: Some("qemu-aarch64"), cflags: &[] },
    Target { name: "riscv64", triple: Some("riscv64-linux-gnu"), qemu: Some("qemu-riscv64"), cflags: &[] },
    Target {
        name: "loongarch64",
        triple: Some("loongarch64-linux-gnu"),
        qemu: Some("qemu-loongarch64"),
        cflags: &["-falign-functions=4", "-falign-loops=4", "-falign-jumps=4", "-falign-labels=4"],
    },
    Target { name: "ppc64le", triple: Some("powerpc64le-linux-gnu"), qemu: Some("qemu-ppc64le"), cflags: &[] },
];

impl Target {
    pub fn tool(&self, name: &str) -> String {
        self.triple.map_or_else(|| name.to_owned(), |t| format!("{t}-{name}"))
    }
    pub(crate) fn assembler(&self, native_as: bool) -> (String, &'static str) {
        if native_as && self.name == "x86_64" { ("as".into(), "--64") } else { (self.cc(), "-c") }
    }
    pub fn cc(&self) -> String {
        self.tool("gcc")
    }
    pub fn cxx(&self) -> String {
        self.tool("g++")
    }
    pub fn ar(&self) -> String {
        self.tool("ar")
    }
    pub fn gnu_ld(&self) -> PathBuf {
        if let Some(t) = self.triple {
            return PathBuf::from(format!("/usr/{t}/bin/ld"));
        }
        which("ld.bfd").or_else(|| which("ld")).unwrap_or_else(|| "ld".into())
    }
    pub(crate) fn available(&self, tools: &[&str]) -> bool {
        self.qemu.is_none_or(|q| which(q).is_some())
            && self.gnu_ld().is_file()
            && ["gcc", "ar"].iter().chain(tools).all(|t| which(&self.tool(t)).is_some())
    }
    pub fn asm_return(&self, value: u32) -> String {
        let lo = value & 65535;
        let hi = value >> 16;
        let signed = value as i32;
        match self.name {
            "x86_64" => format!("  mov ${value}, %eax\n  ret\n"),
            "aarch64" => format!("  mov w0, #{lo}\n  movk w0, #{hi}, lsl #16\n  ret\n"),
            "riscv64" => format!("  li a0, {signed}\n  ret\n"),
            "loongarch64" => format!("  li.w $a0, {signed}\n  jr $ra\n"),
            "ppc64le" => format!("  lis 3, {}\n  ori 3, 3, {lo}\n  blr\n", hi as i16),
            _ => unreachable!(),
        }
    }
    pub fn asm_sum_words(&self, name: &str, symbols: &[String], bias: u32) -> String {
        let mut body = String::new();
        if self.name == "ppc64le" {
            body = format!("0:\n  addis 2, 12, .TOC.-0b@ha\n  addi 2, 2, .TOC.-0b@l\n  .localentry {name}, .-{name}\n");
        }
        for (i, s) in symbols.iter().enumerate() {
            body += &match self.name {
                "x86_64" => format!("  {} {s}(%rip), %eax\n", if i == 0 { "mov" } else { "add" }),
                "aarch64" => format!(
                    "  adrp x1, {s}\n  ldr w2, [x1, :lo12:{s}]\n  {}\n",
                    if i == 0 { "mov w0, w2" } else { "add w0, w0, w2" }
                ),
                "riscv64" => format!("  lw t1, {s}\n  {}\n", if i == 0 { "mv a0, t1" } else { "addw a0, a0, t1" }),
                "loongarch64" => format!(
                    "  la.pcrel $t0, {s}\n  ld.w $t1, $t0, 0\n  {}\n",
                    if i == 0 { "move $a0, $t1" } else { "add.w $a0, $a0, $t1" }
                ),
                "ppc64le" => format!(
                    "  addis 9, 2, {s}@toc@ha\n  lwz 10, {s}@toc@l(9)\n  {}\n",
                    if i == 0 { "mr 3, 10" } else { "add 3, 3, 10" }
                ),
                _ => unreachable!(),
            };
        }
        body += &match self.name {
            "x86_64" => format!("  add ${bias}, %eax\n  ret\n"),
            "aarch64" => format!("  mov w2, #{bias}\n  add w0, w0, w2\n  ret\n"),
            "riscv64" => format!("  li t1, {bias}\n  addw a0, a0, t1\n  ret\n"),
            "loongarch64" => format!("  li.w $t1, {bias}\n  add.w $a0, $a0, $t1\n  jr $ra\n"),
            "ppc64le" => format!("  addi 3, 3, {bias}\n  extsw 3, 3\n  blr\n"),
            _ => unreachable!(),
        };
        body
    }
}
impl Case {
    pub fn linker(&self, candidate: bool) -> Result<PathBuf> {
        let dir = self.dir.join(if candidate { "driver-bald" } else { "driver-reference" });
        fs::create_dir_all(&dir)?;
        let link = dir.join(if self.mode == "gnu" { "ld.bfd" } else { "ld.lld" });
        if !link.exists() {
            let path = if candidate {
                self.bald.clone()
            } else if self.mode == "gnu" {
                self.target.gnu_ld()
            } else {
                reference_lld_path(Flavor::LdLld)
            };
            symlink(&path, &link)?;
        }
        Ok(link)
    }
    pub fn driver(&self, candidate: bool) -> Result<Vec<String>> {
        let linker = self.linker(candidate)?;
        Ok(vec![
            format!("-B{}", linker.parent().unwrap().display()),
            format!("-fuse-ld={}", if self.mode == "gnu" { "bfd" } else { "lld" }),
        ])
    }
    pub fn program(&self, name: impl AsRef<Path>) -> Command {
        let path = self.dir.join(name);
        if let Some(qemu) = self.target.qemu {
            let mut cmd = self.cmd(qemu);
            cmd.arg("-L").arg(format!("/usr/{}", self.target.triple.unwrap())).arg(path);
            cmd
        } else {
            self.cmd(path)
        }
    }
    pub fn assemble(&self, stem: &str, source: &str) -> Result<()> {
        self.write(format!("{stem}.s"), source)?;
        let use_as = cfg!(all(target_os = "linux", target_arch = "x86_64")) && which("as").is_some();
        let (tool, flag) = self.target.assembler(use_as);
        let mut cmd = self.cmd(tool);
        cmd.arg(flag);
        checked(cmd.args(["-o", &format!("{stem}.o"), &format!("{stem}.s")]), 10, false)?;
        Ok(())
    }
}
