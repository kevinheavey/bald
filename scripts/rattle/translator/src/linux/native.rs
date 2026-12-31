//! The native helper has no Rust runtime or C dependencies. Verify the
//! complete machine path, even though these functions are outside proofs.
use super::*;
use crate::host_archive::{Bridge, run};
use form::Effect;
use std::process::Command;

fn instructions(form: Form) -> Vec<u8> {
    // System V passes the number last. Linux wants rax, and uses r10
    // for argument four because syscall itself overwrites rcx.
    let numbers: [&[u8]; 7] = [
        &[0x48, 0x89, 0xf8],             // rdi
        &[0x48, 0x89, 0xf0],             // rsi
        &[0x48, 0x89, 0xd0],             // rdx
        &[0x48, 0x89, 0xc8],             // rcx
        &[0x4c, 0x89, 0xc0],             // r8
        &[0x4c, 0x89, 0xc8],             // r9
        &[0x48, 0x8b, 0x44, 0x24, 0x08], // [rsp+8]
    ];
    let mut text = numbers[form.count].to_vec();
    if form.count >= 4 {
        text.extend([0x49, 0x89, 0xca]);
    }
    text.extend([0x0f, 0x05]); // syscall
    if form.effect == Effect::Never {
        // Explicit ud2 in the Rust source, and the compiler's own trap.
        text.extend([0x0f, 0x0b, 0x0f, 0x0b]);
    } else {
        text.push(0xc3); // ret
    }
    text
}

pub(super) fn code(data: &[u8], isolated: bool) -> Result<Value> {
    crate::host_archive::exact_code(
        data,
        isolated,
        Form::all().map(|form| (form.symbol(), instructions(form), json!({"arguments":form.count,"mode":form.mode()}))),
    )
}

pub(super) fn sources() -> (String, String) {
    let mut host = String::new();
    let mut declarations = "unsafe extern \"C\" {\n".to_string();
    let mut arms = "#[macro_export]\nmacro_rules! asm {\n".to_string();
    for form in Form::all() {
        form.emit(&mut host, &mut declarations, &mut arms);
    }
    declarations.push_str("}\n");
    declarations.push_str(&arms);
    declarations.push_str("}\n");
    (host, declarations)
}

pub(super) fn publish(root: &Path) -> Result<(String, Value)> {
    let (host, bindings) = sources();
    let names = Form::all().map(Form::symbol).collect::<Vec<_>>();
    let exports = names.iter().map(String::as_str).collect::<Vec<_>>();
    Bridge {
        name:NAME,host_crate:"linux_host",host:&host,bindings:&bindings,
        boundary:"Direct Linux x86-64 system calls with the original pointer arguments, kernel result and memory options. No automatic axioms. Calls cross a System V boundary.",
    }.publish(root,&exports,|dir,full|{
        let expected=code(full,false)?;
        run(Command::new("llvm-objcopy").current_dir(dir).args([
            "--only-section=.text.bald_linux_*","--only-section=.note.GNU-stack","unit.o","native.o"
        ]))?;
        let object=fs::read(dir.join("native.o"))?;
        ensure!(code(&object,true)?==expected,"changed Linux entry points");
        Ok(expected)
    })
}
