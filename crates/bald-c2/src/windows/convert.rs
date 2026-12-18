//! /LTCG:OFF converts a single module in each compiler session.
//! No symbol handles, internal calling conventions or optimizations
//! are shared with any other translation unit.
use super::{HOST, Handles, Host, IMAGE_ID, Interface, Ptr, TABLE, coff, source, wide};
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::{CONVERSION_BATCH, Inputs, Unit, resolver::Generated};
use std::ffi::{OsString, c_void};
use std::path::Path;
use std::ptr;

pub(super) fn batch(dir: &Path, inputs: &Inputs, dll: &Path, pdb: &[u16]) -> Result<Generated> {
    ensure!((1..=CONVERSION_BATCH).contains(&inputs.units.len()), "invalid /GL conversion count");
    for (index, unit) in inputs.units.iter().enumerate() {
        ensure!(
            unit.ir && unit.input as usize == index && unit.offset == 0 && unit.eager,
            "invalid /GL conversion input"
        );
        // Sharing a handler would allow C2 to consider preceding files
        // during code generation. Drop the entire session at each step.
        let (handler, version) = super::loader::load(dll, inputs.machine)?;
        let handler = Interface(handler);
        let generator = handler.query(&super::GENERATOR_ID)?;
        super::init_pdb(*generator, pdb).context("initializing mspdbcore.dll beside c2.dll")?;
        let output = object(dir, unit, inputs.machine, *handler, version)
            .with_context(|| format!("converting input {index}"))?;
        std::fs::write(dir.join(format!("{index}.native")), output)?;
    }
    Ok(Generated { object: None, selection: Vec::new(), owners: Vec::new() })
}

fn object(dir: &Path, unit: &Unit, machine: u16, handler: Ptr, version: [u16; 4]) -> Result<Vec<u8>> {
    let source = source::Source::open(dir, None, unit)?;
    let bytes = source.staged.as_deref().context("missing /GL input")?;
    ensure!(
        bytes.len() == unit.size as usize
            && bytes.starts_with(&[0, 0, 255, 255, 1, 0])
            && bytes.get(6..8) == Some(&machine.to_le_bytes())
            && bytes.get(12..28) == Some(&super::GL_CLASS.0),
        "invalid /GL input"
    );
    unit.check_producer(bytes, version)?;
    let token = ptr::from_ref(unit.token.as_deref().context("missing /GL token")?).cast::<c_void>();
    let mode = wide("-cvtcil")?;
    let mut path = OsString::from("-pdbpath:");
    path.push(dir);
    path.push("\\");
    let pdb = wide(path)?;
    let args = [mode.as_ptr(), pdb.as_ptr()];
    call!(handler,4,&HOST=>&Host,1=>u32,2=>u32,args.as_ptr()=>*const *const u16);

    // The single-object interface predates the multi-module generator.
    // Open returns one module and Generate accepts an empty external list.
    let mut object = Ptr::NULL;
    call!(handler,5,source.path.as_ptr()=>*const u16,0=>u16,0=>u32,unit.size=>u32,
        token=>*const c_void,0=>u32,&mut object=>&mut Ptr);
    let object = Interface(object.checked()?);
    let mut directives = Ptr::NULL;
    call!(*object,8,&mut directives=>&mut Ptr,token=>*const c_void);
    let options = if directives.is_null() { Vec::new() } else { Interface(directives).bytes(<[u8]>::to_vec)? };
    let empty = Handles { vtable: &TABLE, values: &[] };
    let mut code = Ptr::NULL;
    let argv = [ptr::null::<u16>()];
    call!(handler,3,0=>u32,argv.as_ptr()=>*const *const u16,&empty=>&Handles,&mut code=>&mut Ptr);
    let _code = Interface(code);
    let image = object.query(&IMAGE_ID)?;
    coff::write(*image, machine, coff::Directives::Separate(&options), 0, false, &mut Default::default())
}
