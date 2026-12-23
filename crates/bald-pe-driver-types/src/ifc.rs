use bald_args_pe::PeArgs;
use bald_coff::CoffObject;
use bald_input_load::{InputContext, mmap_input};
use bald_pdb_type_server::ifc::Inputs;
use std::sync::Arc;

pub fn load(
    par: &bald_par::Par,
    context: &InputContext<'_>,
    args: &PeArgs,
    objects: &[CoffObject<'_>],
) -> anyhow::Result<Option<Arc<Inputs>>> {
    if !args.ifc_debug_records || args.pdb.is_none() {
        return Ok(None);
    }
    let types = objects.iter().filter(|object| object.lto_summary.is_none()).map(CoffObject::codeview_types);
    let ifcs = Inputs::load(&args.ifc_maps, types, |path| mmap_input(par, context, path))?;
    Ok((!ifcs.is_empty()).then(|| Arc::new(ifcs)))
}
