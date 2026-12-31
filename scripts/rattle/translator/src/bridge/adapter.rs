//! Generate the two ends of a borrowed-slice C boundary from one safe Rust
//! API. Keep the API implementation in the host compilation unit verbatim.
//! Neither generation nor type/layout checks grant trust to that unit.
use super::*;
use crate::reports::digest_bytes;

fn lower(module: &str, source: &str, file: &syn::File, library: &str) -> Result<(String, String)> {
    let mut host = source.to_owned();
    let mut functions = String::new();
    let mut imports = format!("#[link(name = {library:?})]\nunsafe extern \"C\" {{\n");
    let key = digest_bytes(format!("{module}\0{source}").as_bytes());
    for (index, item) in file.items.iter().enumerate() {
        let Item::Fn(f) = item else { bail!("automatic native adapter requires free functions only") };
        if !matches!(f.vis, Visibility::Public(_)) {
            continue;
        }
        // imports() already restricted the public surface. For the C
        // adapter also require primitive results and no escaping borrows.
        let symbol = format!("__bald_bridge_{}_{index}", &key[..24]);
        let name = &f.sig.ident;
        let mut local = vec![];
        let mut outer = vec![];
        let mut actual = vec![];
        let mut wire = vec![];
        for (i, a) in f.sig.inputs.iter().enumerate() {
            let FnArg::Typed(a) = a else { bail!("unexpected receiver") };
            let Pat::Ident(id) = &*a.pat else { bail!("expected named parameter") };
            let var = &id.ident;
            let param = format!("p{i}");
            local.push(format!("{var}: {}", ty(&a.ty, &Names::new())?));
            if let Type::Reference(r) = &*a.ty {
                let Type::Slice(t) = &*r.elem else { bail!("expected scalar slice") };
                let mutable = r.mutability.is_some();
                let mode = if mutable { "mut" } else { "const" };
                let raw = if mutable { "as_mut_ptr" } else { "as_ptr" };
                let from = if mutable { "from_raw_parts_mut" } else { "from_raw_parts" };
                wire.push(format!("{param}: *{mode} {}, {param}_len: usize", data(&t.elem)?));
                actual.push(format!("{var}.{raw}(), {var}.len()"));
                outer.push(format!("unsafe {{ ::core::slice::{from}({param}, {param}_len) }}"));
            } else {
                wire.push(format!("{param}: {}", data(&a.ty)?));
                actual.push(var.to_string());
                outer.push(param);
            }
        }
        let result = match &f.sig.output {
            ReturnType::Default => String::new(),
            ReturnType::Type(_, t) => format!(" -> {}", data(t)?),
        };
        let wire = wire.join(", ");
        imports.push_str(&format!("    fn {symbol}({wire}){result};\n"));
        functions.push_str(&format!(
            "\npub fn {name}({}){result} {{\n    // SAFETY: forward each slice with its own length, for this call only.\n    unsafe {{ crate::{symbol}({}) }}\n}}\n",
            local.join(", "), actual.join(", ")));
        host.push_str(&format!(
            "\n/// # Safety\n/// All pointer/length pairs are valid Rust slice borrows for this call.\n/// Mutable borrows are exclusive. Pointers are aligned and non-null even when empty.\n#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {symbol}({wire}){result} {{\n    // SAFETY: the paired shim received these borrows from its caller.\n    crate::{name}({})\n}}\n",
            outer.join(", ")));
    }
    imports.push_str("}\n");
    Ok((imports + &functions, host))
}

pub(super) fn generate(module: &str, source: &str, file: &syn::File, api: &Value) -> Result<Value> {
    let library = if matches!(module, "host" | "host_checked") { "native" } else { "host" };
    let (shim, host) = match lower(module, source, file, library) {
        Ok(parts) => parts,
        Err(e) => return Ok(json!({"blocked":e.to_string()})),
    };
    let interface = imports(module, &shim)?;
    ensure!(
        interface["declarations"] == api["declarations"] && interface["requires_review"] == api["requires_review"],
        "generated native adapter changed the API"
    );
    let mut native = native::describe(&syn::parse_file(&shim)?, &host, library)?;
    native["bazel"] = json!(native::rules(module, library)?);
    Ok(json!({"host":host,"shim":shim,"shim_sha256":interface["sha256"],"native":native,
        "limits":"Host panics abort at the C boundary. No unwind, retained storage or callbacks. Review host behavior and caller preconditions."}))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, process::Command};

    #[test]
    fn generated_native_adapter_keeps_mutation_lengths_and_storage() -> Result<()> {
        let code = r#"
pub fn convert(src: &[u8], dst: &mut [u16], carry: u16) -> usize {
    let n=src.len().min(dst.len());
    for i in 0..n { dst[i]=u16::from(src[i])+carry; }
    n
}
pub fn address(x: &[u16]) -> usize { x.as_ptr() as usize }
pub fn only_scalar(value: u64)->bool { value>255 }
"#;
        let adapter = generate("bridge", code, &syn::parse_file(code)?, &imports("bridge", code)?)?;
        assert!(adapter["host"].as_str().unwrap().starts_with(code));
        assert_eq!(adapter["native"]["signatures"].as_object().unwrap().len(), 3);
        let folder = tempfile::tempdir()?;
        let root = folder.path();
        for side in ["host", "shim"] {
            let check = adapter["native"][format!("{side}_checks")].as_str().unwrap();
            let mut body = adapter[side].as_str().unwrap().to_string() + check;
            let mut cmd = Command::new("rustc");
            cmd.current_dir(root).args(["--edition=2024", "-Dwarnings"]);
            if side == "host" {
                cmd.arg("--crate-type=cdylib");
            } else {
                body.push_str(
                    r#"
fn main(){
    let mut storage=[7,8,9,10,11];
    let p=storage[1..].as_ptr() as usize;
    assert_eq!(address(&storage[1..]),p);
    assert_eq!(convert(&[1,2,3],&mut storage[1..3],256),2);
    assert_eq!(convert(&[],&mut storage,0),0);
    assert_eq!(convert(&[0],&mut [],0),0);
    assert_eq!(storage,[7,257,258,10,11]);
    assert!(!only_scalar(255) && only_scalar(256));
}
"#,
                );
                cmd.args(["-L", "native=.", "-o", "check"]);
            }
            let file = root.join(format!("{side}.rs"));
            fs::write(&file, body)?;
            ensure!(cmd.arg(file).status()?.success(), "failed to compile {side}");
        }
        assert!(Command::new(root.join("check")).env("LD_LIBRARY_PATH", root).status()?.success());
        Ok(())
    }

    #[test]
    fn distinct_shim_source_and_library_targets() -> Result<()> {
        let code = "pub fn size(x:&[u16])->usize{x.len()}";
        for module in ["host", "host_checked", "native", "native_checked"] {
            let adapter = generate(module, code, &syn::parse_file(code)?, &imports(module, code)?)?;
            let library = adapter["native"]["library"].as_str().unwrap();
            assert_ne!(module, library);
            assert_ne!(module, format!("{library}_checked"));
            assert!(adapter["shim"].as_str().unwrap().contains(&format!("#[link(name = {library:?})]")));
        }
        Ok(())
    }

    #[test]
    fn no_raw_abi_for_escaping_or_ambiguous_inputs() -> Result<()> {
        for code in [
            "pub fn tail(x:&[u8])->&[u8]{x}",
            "pub fn visit(cb:extern \"C\" fn(u32)) { cb(42) }",
            "struct u8(u32); pub fn shadow(x:u8){}",
            "use std::os::raw::c_uint as u8; pub fn shadow(x:u8){}",
        ] {
            let result = generate("bridge", code, &syn::parse_file(code)?, &imports("bridge", code)?)?;
            assert!(result["blocked"].is_string() && result.get("shim").is_none());
        }
        Ok(())
    }
}
