//! /LTCG:OFF converts a single module in its own compiler process.
//! No symbol handles, internal calling conventions or optimizations
//! are shared with any other translation unit.
use super::{HOST, Handles, Host, IMAGE_ID, Interface, Ptr, TABLE, coff, source, wide};
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::{Inputs, resolver::Generated};
use std::ffi::{OsString, c_void};
use std::path::Path;
use std::ptr;

pub(super) fn object(dir: &Path, inputs: &Inputs, handler: Ptr, version: [u16; 4]) -> Result<Generated> {
    let [unit] = &inputs.units[..] else { anyhow::bail!("expected a single /GL module") };
    ensure!(unit.ir && unit.input == 0 && unit.offset == 0 && unit.eager, "invalid /GL conversion input");
    let source = source::Source::open(dir, None, unit)?;
    let bytes = source.staged.as_deref().context("missing /GL input")?;
    ensure!(
        bytes.len() == unit.size as usize
            && bytes.starts_with(&[0, 0, 255, 255, 1, 0])
            && bytes.get(6..8) == Some(&inputs.machine.to_le_bytes())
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
    let object =
        coff::write(*image, inputs.machine, coff::Directives::Separate(&options), 0, false, &mut Default::default())?;
    Ok(Generated { object: Some(object), selection: Vec::new(), owners: Vec::new() })
}
