//! Experimental MSVC /GL code generation for COFF inputs.
//! The selected backend emits one native object. Only Bald
//! writes the requested image. Nothing names a tool based on input bytes.
mod libraries;
mod state;
use anyhow::{Context, Result, bail, ensure};
use bald_coff_archive::is_archive;
use bald_coff_types::{
    IMAGE_FILE_MACHINE_AMD64 as X64, IMAGE_FILE_MACHINE_ARM64 as ARM64, IMAGE_FILE_MACHINE_I386 as X86,
};
use bald_input_load::InputContext;
use bald_pe_driver_inputs::InputMode;
use bald_pe_driver_types::LinkRequest;
use bald_pe_msvc_inputs::archive::{Kind, Selection, classify, promote};
use bald_pe_msvc_inputs::manifest::Manifest;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

type Definition<'a> = Option<(&'a [u8], &'a bald_pe_definition_types::ModuleDefinition)>;

type Inputs<'v, 'a> = (
    &'v mut Vec<PathBuf>,
    &'v mut Vec<&'a [u8]>,
    &'v mut Vec<InputMode>,
    &'v mut bald_pe_driver_paths::DefaultLibraryCache,
);

/// LINK discovers /DEFAULTLIB directives inside the compiler IR. The
/// generated object drops them. Replay searched library names through
/// Bald's regular library lookup, excluding our explicit staged inputs.
fn defaults(log: &[u8]) -> Result<Vec<String>> {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut libraries = Vec::new();
    for line in log.split(|&b| b == b'\n') {
        let Some(file) = line.trim_ascii().strip_prefix(b"Searching ").and_then(|s| s.strip_suffix(b":")) else {
            continue;
        };
        let mut parts = file.rsplitn(2, |b| matches!(b, b'/' | b'\\'));
        let (Some(name), Some(_)) = (parts.next(), parts.next()) else { continue };
        if !name.to_ascii_lowercase().ends_with(b".lib") || !seen.insert(name.to_ascii_lowercase()) {
            continue;
        }
        let name = std::str::from_utf8(name).context("non-UTF8 library name in LINK search output")?;
        ensure!(!name.contains(['"', ':', '\0']), "invalid library name from MSVC LINK");
        libraries.push(format!("/defaultlib:{name}"));
    }
    Ok(libraries)
}

#[derive(Default)]
pub struct Prepared {
    pub defaults: Vec<String>,
    /// Set only when direct C2 actually processed /GL inputs.
    pub direct: bool,
    pub required: Vec<Vec<u8>>,
    /// Optional archive roots already materialized by C2 and the
    /// delayed-import helper if requested. An anti-dependency can still
    /// remove the last delayed import before the writer needs the helper.
    pub optional: Vec<Vec<u8>>,
}

#[inline]
pub fn prepare<'a>(
    loader: (&bald_par::Par, &InputContext<'a>),
    request: &LinkRequest<'_, '_>,
    dirs: &[PathBuf],
    definition: Definition<'_>,
    inputs: Inputs<'_, 'a>,
    implicit_ltcg: bool,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Prepared> {
    let pe = request.options;
    let direct = pe.msvc_c2 || implicit_ltcg;
    if pe.msvc_ltcg.is_some() || (direct && pe.lld_link && !pe.lld_mingw) {
        generate(loader, request, dirs, definition, inputs, implicit_ltcg, phase)
    } else {
        Ok(Prepared::default())
    }
}

/// An indexed library needs no worker, even when it contains /GL.
fn lazy_index<'a>(work: &Path, machine: u16, mut objects: impl Iterator<Item = &'a [u8]>) -> Result<Vec<u8>> {
    let Some(first) = objects.next() else { return Ok(Vec::new()) };
    let dir = tempfile::Builder::new().prefix("index-").tempdir_in(work)?;
    let mut requests = Manifest::new(machine, false, true, false);
    requests.automatic(false, true);
    for (i, data) in std::iter::once(first).chain(objects).enumerate() {
        requests.unit(i, 0, data, true)?;
        fs::write(dir.path().join(format!("{i}.obj")), data)?;
    }
    bald_c2_driver::index(dir.path(), &requests.finish())
}

#[cold]
fn generate<'a>(
    (par, context): (&bald_par::Par, &InputContext<'a>),
    request: &LinkRequest<'_, '_>,
    dirs: &[PathBuf],
    definition: Definition<'_>,
    (paths, datas, modes, cache): Inputs<'_, 'a>,
    implicit_ltcg: bool,
    phase: &mut (dyn FnMut(&'static str) + Send),
) -> Result<Prepared> {
    let mut machine = request.options.machine;
    let mut kinds = paths
        .iter()
        .zip(datas.iter())
        .map(|(path, bytes)| {
            classify(bytes, &mut machine).with_context(|| format!("reading {} for MSVC LTCG", path.display()))
        })
        .collect::<Result<Vec<_>>>()?;
    if kinds.iter().all(|k| matches!(k, Kind::Native)) {
        if !implicit_ltcg {
            return Ok(Prepared::default());
        }
        // Initial extraction reached a /GL member through a native
        // object's directive. Resolve that search while C2 is selecting.
        machine =
            machine.or_else(|| datas.iter().find_map(|d| bald_pe_library_machine::coff_data_machine(d))).or(Some(X64));
    }
    let pe = request.options;
    let direct = pe.msvc_c2 || implicit_ltcg;
    let machine = machine.context("missing /GL machine")?;
    let link = pe.msvc_ltcg.as_deref();
    ensure!(
        (direct && link.is_none()) || (pe.include_optional.is_empty() && pe.include_glob.is_empty()),
        "optional includes require the automatic MSVC LTCG backend"
    );
    let work = tempfile::Builder::new().prefix("bald-ltcg-").tempdir()?;
    let mut state = state::Outputs::new(request, machine, paths)?;
    let inlinees = if direct
        && link.is_none()
        && let Some(state) = &mut state
    {
        state.restore(work.path(), pe.debug || pe.msvc_ltcg_out.is_some())?
    } else {
        None
    };
    // BC25 and LINK need the IPDB to identify compilands. Automatic full
    // codegen supplies section owners directly, including for /DEBUG.
    let incremental = pe.msvc_incremental_codegen || (pe.debug && link.is_some());
    let (mut manifest, mut command) = if direct {
        let mut graph = Manifest::new(machine, request.common.shared, request.gc_sections, incremental);
        if link.is_none() {
            // Keep explicit /LTCGOUT objects usable for later debug links.
            let omit_types = !pe.debug && pe.msvc_ltcg_out.is_none();
            graph.automatic(!pe.no_default_libraries, omit_types);
            if pe.debug && !incremental {
                graph.full_debug();
            }
            graph.optional(&pe.include_optional, &pe.include_glob)?;
        }
        if request.common.entry.requested() {
            graph.root(request.common.entry.text().as_bytes())?;
        } else if !pe.entry.omitted() {
            if request.common.shared && link.is_none() {
                graph.startup(None);
            } else if request.common.shared {
                graph.root(if machine == X86 { b"_DllMainCRTStartup@12" } else { b"_DllMainCRTStartup" })?;
            } else if pe.driver_wdm {
                graph.root(b"_NtProcessStartup")?;
            } else if link.is_none() {
                graph.startup(pe.subsystem.map(|s| bald_pe_driver_types::is_gui_subsystem(Some(s))));
            }
        }
        if !pe.delay_load.is_empty() {
            graph.root(if machine == X86 { b"__delayLoadHelper2@8" } else { b"__delayLoadHelper2" })?;
        }
        for symbol in request.undefined {
            graph.directive(b"include", symbol.as_bytes())?;
        }
        for option in &pe.directives {
            if let Some((name, value)) = option.trim_start_matches(['/', '-']).split_once(':') {
                graph.directive(name.as_bytes(), value.as_bytes())?;
            }
        }
        for spec in &pe.exports {
            let export = bald_pe_export_request::parse_export(spec.as_bytes(), "/export")?;
            if let Some(target) = export.local_target() {
                graph.root(target)?;
            }
        }
        if let Some((_, def)) = definition {
            for target in def.exports.iter().filter_map(|e| e.local_target()) {
                graph.root(target)?;
            }
        }
        (Some(graph), None)
    } else {
        let link = link.context("missing MSVC LINK path")?;
        ensure!(link.is_absolute(), "MSVC LTCG requires an absolute backend path");
        let mut cmd = Command::new(link);
        cmd.current_dir(work.path()).env_remove("LINK").env_remove("_LINK_");
        cmd.args([
            "/nologo",
            match machine {
                X64 => "/machine:x64",
                X86 => "/machine:x86",
                ARM64 => "/machine:arm64",
                _ => bail!("unsupported MSVC LTCG machine {machine:#x}"),
            },
            "/incremental:no",
            "/ltcg:incremental",
            "/ltcgout:generated.iobj",
            // Wine can spend longer writing the NUL device than a private file.
            // A regular basename also keeps DLL export intermediates off NUL.
            if request.common.shared { "/out:stage.dll" } else { "/out:stage.exe" },
            "/noimplib",
        ]);
        if let Some((data, _)) = definition {
            fs::write(work.path().join("exports.def"), data)?;
            cmd.arg("/def:exports.def");
        }
        if pe.no_default_libraries {
            cmd.arg("/nodefaultlib");
        } else {
            cmd.env("VSLANG", "1033").env_remove("LIB").arg("/verbose:lib");
            // The child runs in a private directory. Recreate the parent's
            // search order, including LIB as resolved by the PE driver.
            for dir in std::iter::once(Path::new(".")).chain(dirs.iter().map(PathBuf::as_path)) {
                let path = std::path::absolute(context.resolve(dir))?;
                let path = path.to_str().context("non-UTF8 MSVC library directory")?;
                let windows = if cfg!(windows) { path.to_owned() } else { format!("Z:{}", path.replace('/', "\\")) };
                cmd.arg(format!("/libpath:{windows}"));
            }
        }
        // LINK rejects explicit /OPT:NOREF with incremental LTCG. Its /DEBUG
        // default keeps unreferenced functions available for the final link.
        if request.gc_sections {
            cmd.arg("/opt:ref");
        } else {
            cmd.args(["/debug:full", "/pdb:stage.pdb"]);
        }
        if request.common.shared {
            cmd.arg("/dll");
        }
        if pe.entry.omitted() {
            cmd.arg("/noentry");
        } else if request.common.entry.requested() {
            cmd.arg(format!("/entry:{}", request.common.entry.text()));
        }
        if let Some(subsystem) = pe.subsystem {
            cmd.arg(match subsystem.0 {
                2 => "/subsystem:windows",
                3 => "/subsystem:console",
                _ => bail!("unsupported --msvc-ltcg subsystem"),
            });
        }
        for name in &pe.exports {
            cmd.arg(format!("/export:{name}"));
        }
        for name in request.undefined {
            cmd.arg(format!("/include:{}", std::str::from_utf8(name.as_bytes())?));
        }
        cmd.args(&pe.directives);
        (None, Some(cmd))
    };
    let lazy = modes.iter().any(|mode| mode.lazy);
    let names = if lazy {
        ensure!(direct && link.is_none(), "/start-lib requires the automatic MSVC LTCG backend");
        let inputs = datas
            .iter()
            .zip(modes.iter())
            .filter_map(|(&data, mode)| (mode.lazy && bald_coff_archive::is_msvc_gl(data)).then_some(data));
        lazy_index(work.path(), machine, inputs)?
    } else {
        Vec::new()
    };
    let mut index = names.as_slice();
    // LINK needs every input. In-process C2 opens files during selection.
    // A companion requests staging only if one is actually needed.
    let mut files = String::new();
    let mut eager = false;
    for (i, ((data, mode), kind)) in datas.iter().zip(modes.iter()).zip(&kinds).enumerate() {
        let library = is_archive(data);
        if let Some(graph) = &mut manifest {
            if mode.lazy && !library {
                graph.lazy(i, data, &mut index)?;
                continue;
            }
            graph.input(i, data, mode.whole)?;
        }
        eager |= (!library || mode.whole) && !matches!(kind, Kind::Native);
        if direct {
            continue;
        }
        let name = format!("{i}.{}", if library { "lib" } else { "obj" });
        fs::write(work.path().join(&name), data)?;
        if library && mode.whole {
            files.push_str("/wholearchive:");
        }
        files.push_str(&name);
        files.push('\n');
    }
    ensure!(index.is_empty(), "trailing /GL symbol index records");
    let (generated, selected, log, owners) = if let Some(graph) = manifest {
        let mut resolver = libraries::Search {
            par,
            context,
            dirs,
            machine,
            external: None,
            command: &pe.directives,
            directives: Vec::new(),
            index: Default::default(),
            optional: &pe.include_optional,
            globs: pe.include_glob.iter().map(|g| bald_symbol_pattern::Pattern::parse(g)).collect(),
            inputs: (paths, datas, modes, cache),
            kinds: &mut kinds,
        };
        let result = bald_c2_driver::generate(work.path(), &graph.finish(), link, &mut resolver, phase)?;
        let selected = promote(&result.selection, datas, &mut kinds)?;
        (result.object, selected, Vec::new(), result.owners)
    } else {
        fs::write(work.path().join("inputs.rsp"), &files)?;
        let cmd = command.as_mut().context("missing MSVC LINK command")?;
        let output = cmd.arg("@inputs.rsp").output().with_context(|| format!("starting {:?}", cmd.get_program()))?;
        let detail = || {
            let mut text =
                format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            for (staged, original) in files.lines().zip(paths.iter()) {
                let name = staged.trim_start_matches("/wholearchive:");
                if text.contains(name) {
                    text.push_str(&format!("\n{name} = {}", original.display()));
                }
            }
            text
        };
        ensure!(output.status.success(), "MSVC LTCG failed ({}): {}", output.status, detail());
        let object = match fs::read(work.path().join("generated.iobj")) {
            Ok(bytes) => Some(bytes),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && !eager => None,
            Err(e) => return Err(e).with_context(|| format!("MSVC LTCG did not produce generated.iobj: {}", detail())),
        };
        (object, Selection::default(), output.stdout, Vec::new())
    };
    if let Some(bytes) = &generated {
        ensure!(
            bytes.starts_with(&machine.to_le_bytes())
                || (bald_coff_archive::is_bigobj(bytes) && bytes[6..8] == machine.to_le_bytes()),
            "invalid MSVC LTCG output"
        );
    } else {
        ensure!(!eager, "MSVC LTCG did not produce generated.iobj");
    }
    for i in selected.objects {
        ensure!(modes[i].lazy, "C2 selected a non-lazy object");
        modes[i].lazy = false;
    }
    if !lazy && generated.is_none() && selected.members.is_empty() && selected.required.is_empty() {
        return Ok(Prepared::default());
    }
    for (i, members) in selected.members {
        paths.push(paths[i].clone());
        datas.push(context.storage().retain(members).as_slice());
        modes.push(InputMode { whole: true, ..modes[i] });
        kinds.push(Kind::Native);
    }
    let mut slot = 0;
    for (i, kind) in kinds.into_iter().enumerate() {
        match kind {
            Kind::Omit => continue,
            Kind::Mixed(native) => datas[i] = context.storage().retain(native).as_slice(),
            Kind::Native => {}
        }
        paths.swap(slot, i);
        datas.swap(slot, i);
        modes.swap(slot, i);
        slot += 1;
    }
    paths.truncate(slot);
    datas.truncate(slot);
    modes.truncate(slot);
    let mut optional = selected.optional;
    if direct && !pe.delay_load.is_empty() {
        optional.push(if machine == X86 { b"___delayLoadHelper2@8".to_vec() } else { b"__delayLoadHelper2".to_vec() });
    }
    let mut prepared = Prepared { direct, required: selected.required, defaults: selected.import_roots, optional };
    let Some(mut generated) = generated else { return Ok(prepared) };
    let database = if incremental { state::database(work.path())? } else { None };
    if let Some(inlinees) = inlinees
        && work.path().join("previous.iobj").is_file()
    {
        inlinees.restore(&mut generated)?;
    }
    let previous = if let Some(state) = &state {
        state.publish(par, request, work.path(), database.as_deref(), &generated)?
    } else {
        None
    };
    if pe.debug {
        let modules = bald_pe_msvc_ltcg::split(&mut generated, database.as_deref(), previous.as_deref(), &owners)?;
        for (index, module) in modules.into_iter().enumerate() {
            paths.push(request.output().with_extension(format!("ltcg-{index}.obj")));
            datas.push(context.storage().retain(module).as_slice());
            modes.push(InputMode::default());
        }
    }
    // LINK gives the C2 contribution priority over a matching native
    // pick-any COMDAT in either input order. Native-only order stays intact.
    let at = if direct { 0 } else { paths.len() };
    paths.insert(at, request.output().with_extension("iobj"));
    datas.insert(at, context.storage().retain(generated).as_slice());
    modes.insert(at, InputMode::default());
    if !pe.no_default_libraries && !direct {
        prepared.defaults = defaults(&log)?;
    }
    Ok(prepared)
}

/// Only a mixed strong/weak reference or a transitive alternate needs
/// this check. Give default libraries a chance to supply real definitions.
#[cold]
pub fn check_required(
    names: &[Vec<u8>],
    objects: &[bald_coff::CoffObject<'_>],
    imports: &[bald_coff_archive::ShortImport],
) -> Result<()> {
    let mut missing: rustc_hash::FxHashSet<_> = names.iter().map(Vec::as_slice).collect();
    for object in objects {
        for symbol in &object.symbols {
            if symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                && (symbol.section_number != 0 || symbol.value != 0)
                && missing.remove(object.symbol_name(symbol))
                && missing.is_empty()
            {
                return Ok(());
            }
        }
    }
    for import in imports {
        if import.import_type == bald_coff_archive::IMPORT_TYPE_CODE {
            missing.remove(import.name.as_slice());
        }
        missing.remove([b"__imp_", import.name.as_slice()].concat().as_slice());
    }
    if let Some(name) = names.iter().find(|n| missing.contains(n.as_slice())) {
        bail!("MSVC LTCG: unresolved external symbol {}", String::from_utf8_lossy(name));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Kind, X64, classify};
    use bald_coff_archive::{Archive, Member};
    use bald_pe_msvc_inputs::manifest::{CLASS, gl};

    #[test]
    fn discovered_defaults_preserve_search_order_and_ignore_staged_inputs() {
        let log = b"    Searching C:\\VC\\MSVCRT.lib:\r\n    Searching 1.lib:\n    Searching C:\\VC\\msvcrt.LIB:\n    Searching C:\\libs\\other lib.lib:\n";
        assert_eq!(super::defaults(log).unwrap(), ["/defaultlib:MSVCRT.lib", "/defaultlib:other lib.lib"]);
        assert!(super::defaults(br#"Searching C:\bad\injected".lib:"#).is_err());
    }

    fn header() -> Vec<u8> {
        let mut bytes = vec![0, 0, 255, 255, 1, 0];
        bytes.extend_from_slice(&X64.to_le_bytes());
        bytes.extend_from_slice(&[0; 4]);
        bytes.extend_from_slice(&CLASS);
        bytes.extend_from_slice(&[1, 0, 0, 0, 42]);
        bytes
    }

    #[test]
    fn anonymous_header_needs_the_gl_class_machine_and_size() {
        let mut bytes = header();
        let mut machine = None;
        assert!(gl(&bytes, &mut machine).unwrap());
        assert_eq!(machine, Some(X64));
        assert!(gl(&bytes[..28], &mut machine).is_err());
        assert!(gl(&bytes[..32], &mut machine).is_err());
        bytes[6..8].copy_from_slice(&0x14cu16.to_le_bytes());
        assert!(gl(&bytes, &mut machine).is_err());
        bytes[12] ^= 1;
        assert!(!gl(&bytes, &mut machine).unwrap());
    }

    #[test]
    fn c2_manifest_uses_member_payload_offsets_and_archive_selection_mode() {
        let input = bald_pe_implib_archive::write(b"test.obj", &[header()], &[(b"f".to_vec(), 0)]).unwrap();
        for whole in [true, false] {
            let mut graph = super::Manifest::new(X64, false, true, false);
            assert!(graph.root(b"bad\0name").is_err());
            graph.root(b"entry").unwrap();
            graph.input(3, &input, whole).unwrap();
            let bytes = graph.finish();
            assert_eq!(&bytes[..16], b"BC25\x64\x86\0\x01Rentry\0G");
            assert_eq!(bytes[16], u8::from(whole));
            let word = |at| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
            assert_eq!(word(17), 3);
            let start = word(21);
            assert_eq!(&input[start..start + word(25)], header());
            assert_eq!(&bytes[29..], b"Df\0!");
        }
    }

    #[test]
    fn mixed_archive_remaps_native_offsets_and_drops_gl_definitions() {
        let members = [header(), vec![1; 20], header(), vec![2; 20]];
        let index = [(b"gl".to_vec(), 0), (b"a".to_vec(), 1), (b"b".to_vec(), 3)];
        let input = bald_pe_implib_archive::write(b"test.obj", &members, &index).unwrap();
        let Kind::Mixed(native) = classify(&input, &mut None).unwrap() else { panic!("expected a mixed archive") };
        let archive = Archive::parse_serial(&native).unwrap();
        assert_eq!(archive.index.len(), 2);
        for ((name, offset), (expected, slot)) in archive.index.iter().zip(&index[1..]) {
            assert_eq!(name, expected);
            assert!(archive.members.iter().any(|(at, member)| {
                at == offset && matches!(member, Member::Coff(bytes) if *bytes == members[*slot])
            }));
        }
    }
}
