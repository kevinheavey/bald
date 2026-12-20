//! Account for each selected shared-object contribution after export
//! resolution. Dynamic TLS records can consume more than one input field.
use bald_validate_bindings::{Bindings, debug, gc};
use bald_validate_dynsym::{Binding, Dependencies, Library, Request, check_with_debug_imports, script::Script};
use bald_validate_elf::{Elf, ReadError, ReadError::Unsupported, properties};
use bald_validate_evidence::{Coverage, Options};
use bald_validate_got::{Error, fields};
use bald_validate_invocation::Driver;
use bald_validate_placement::Location;
use std::collections::{BTreeMap, BTreeSet};

macro_rules! classify {
    ($module:ident) => {
        |e| match e {
            $module::Error::Unsupported(s) => ReadError::Unsupported(s),
            $module::Error::Contradiction(s) => ReadError::Malformed(s),
        }
    };
}

// No entry root: only exported winners survive without a live edge or an explicit retention rule.
fn select<'a>(
    objects: &mut [Elf<'a>],
    request: Request<'_>,
    gc: bool,
    fold: bool,
) -> Result<(Bindings<'a>, gc::Discarded), ReadError> {
    let groups = bald_validate_groups::select(objects).map_err(|e| Unsupported(e.to_string()))?;
    let mut bindings = Bindings::default();
    if !gc && !fold && groups.discarded.is_empty() {
        return Ok((bindings, groups.discarded));
    }
    for (file, obj) in objects.iter().enumerate() {
        bindings.add(file, obj, &groups.discarded).map_err(classify!(bald_validate_bindings))?;
    }
    bindings.resolve(true, true).map_err(classify!(bald_validate_bindings))?;
    let dead = if gc {
        let script = Script::parse(request.version_script)?;
        let mut roots = Vec::new();
        for (file, row) in bindings.winners() {
            let s = objects[file].symbols[row];
            if !matches!(s.vis, 1 | 2) && script.assign(s.name)?.is_some() {
                roots.push((file, s.section));
            }
        }
        gc::discarded(objects, &bindings, &groups, fields::width, true, roots.into_iter())
            .map_err(classify!(bald_validate_bindings))?
    } else {
        groups.discarded
    };
    for (file, obj) in objects.iter_mut().enumerate() {
        obj.relas.retain(|r| !dead.contains(&(file, r.section)) || obj.sections[r.section].name == b".eh_frame");
        let live: BTreeSet<_> = obj.relas.iter().map(|r| r.symbol).collect();
        for (row, s) in obj.symbols.iter_mut().enumerate() {
            if s.bind == 0 {
                continue;
            }
            if !live.contains(&row) && (dead.contains(&(file, s.section)) || gc && s.section == 0) {
                s.bind = 0; // Keep wire indices stable for .llvm_addrsig and FDE records.
            } else if dead.contains(&(file, s.section)) {
                if !bindings.defines(s.name) {
                    return Err(Unsupported("live reference to discarded library definition".into()));
                }
                // A surviving cross-group use resolves against the prevailing copy.
                s.section = 0;
                s.value = 0;
                s.size = 0;
            }
        }
    }
    Ok((bindings, dead))
}

pub fn verify<'a>(
    options: &Options,
    inputs: &[&[u8]],
    image: &'a [u8],
    request: Request<'_>,
    binding: Binding,
    dependencies: Dependencies<'_>,
) -> Result<(Coverage, Library<'a>), ReadError> {
    let Options {
        driver, stripped, execstack, eh_frame_hdr: header, gc_sections: gc, reserved, icf, keep_unique, ..
    } = *options;
    if options.emit_relocs
        || options.replaced
        || options.pie.is_some()
        || options.text.is_some()
        || options.data.is_some()
        || inputs.is_empty()
    {
        return Err(Unsupported("expected direct shared library inputs".into()));
    }
    if icf.is_some() && (stripped || reserved) || icf.is_none() && !keep_unique.is_empty() {
        return Err(Unsupported("library folding requires explicit ICF and unstripped full output".into()));
    }
    let mut objects = crate::objects(inputs).map_err(classify!(bald_validate_placement))?;
    let out = &bald_validate_elf::parse_dynamic_debug(image, true)?;
    let dwarf = bald_validate_compression::prepare(out, options.invocation, &objects, inputs, stripped);
    let excluded_debug = debug::exclude(&mut objects).map_err(classify!(bald_validate_bindings))?;
    let mut coverage = Coverage { excluded_debug, ..Coverage::default() };
    let (bindings, dead) = select(&mut objects, request, gc, icf.is_some() || excluded_debug.fields != 0)?;
    coverage.checks.collection = gc;
    let (layout, counts) =
        crate::inventory(&objects, options, None, &dead, 0, &Default::default(), &Default::default())
            .map_err(classify!(bald_validate_placement))?;
    if objects.iter().flat_map(|o| &o.sections).any(|s| s.flags & 0x80 != 0 || s.name == b".preinit_array") {
        return Err(Unsupported("ordered library contribution".into()));
    }
    options.build_id.check(out, image)?;
    coverage.checks.build_id = true;
    let has_frame = out.sections.iter().any(|s| s.name == b".eh_frame" && s.size != 0);
    bald_validate_mapping::check_dynamic(out, true, header && has_frame)?;
    let lld = driver == Some(Driver::Lld);
    properties::check_with_driver(&objects, out, lld)?;
    bald_validate_startup::check_stack(&objects, out, driver, execstack)?;
    coverage.checks.protections = true;
    crate::hosted::check_strip(out, stripped, false)?;
    if stripped != out.symbols.is_empty() {
        return Err("library strip mode".into());
    }
    let plain = layout.rodata_size();
    let rows = dwarf.as_ref().ok().map(|d| &d.merged);
    let pool = bald_validate_merge::check_pool(&objects, out, &dead, plain, gc, &Default::default(), rows)
        .map_err(classify!(bald_validate_merge))?;
    let pooled = (pool.output_size > plain).then_some(pool.output_size);
    let mut locations = layout
        .locate(&objects, out, gc, pooled, |name| {
            bald_validate_dynsym::generated(name)
                || bald_validate_tls::generated(name)
                || matches!(name, b".init_array" | b".fini_array")
                || pool.owns_separate(name)
                || icf.is_some() && name == b".text"
        })
        .map_err(classify!(bald_validate_placement))?;

    let mut folded = gc::Discarded::new();
    if let Some(mode) = icf {
        let mut unique = keep_unique.to_vec();
        if mode == bald_validate_invocation::Icf::Safe {
            let script = Script::parse(request.version_script)?;
            for (file, row) in bindings.winners() {
                let s = objects[file].symbols[row];
                if !matches!(s.vis, 1 | 2) && script.assign(s.name)?.is_some() {
                    unique.push(s.name);
                }
            }
        }
        let plan = bald_validate_icf::locate(
            &objects,
            out,
            &bindings,
            &dead,
            mode,
            &unique,
            bald_validate_icf::Layout::Packed,
        )?;
        coverage.checks.folding = true;
        coverage.folded = plan.folded.len();
        folded = plan.folded;
        locations.extend(plan.locations);
    }
    bald_validate_tls::locate(&objects, out, &dead, &mut locations)?;
    coverage.checks.tls = true;
    for (id, output, address) in bald_validate_startup::locate(&objects, out, &dead)? {
        if locations.insert(id, Location { output, address }).is_some() {
            return Err("overlapping startup contribution".into());
        }
    }
    let dwarf = dwarf?;
    let debug_imports =
        if gc && driver == Some(Driver::Gnu) { dwarf.debug_imports(&objects, &bindings)? } else { BTreeSet::new() };
    dwarf
        .check(&objects, &bindings, (&locations, |f, r| pool.resolve(f, r)), (&dead, &folded), out, lld)
        .map_err(classify!(bald_validate_bindings))?;
    let locate = |file, section| locations.get(&(file, section)).map(|p| (p.output, p.address));
    let exports = check_with_debug_imports(&objects, out, locate, request, binding, dependencies, debug_imports)?;
    coverage.checks.dynamic = true;
    coverage.checks.versions = true;
    coverage.checked = check(&objects, out, &locations, &exports, &counts, &pool, request.version_symbols)
        .map_err(classify!(bald_validate_got))?;
    coverage.checks.contributions = true;
    let address = |file, section| locate(file, section).map(|(_, address)| address);
    coverage.frames = bald_validate_frames::check_header(&objects, out, address, false, header)
        .map_err(classify!(bald_validate_frames))?;
    coverage.checks.unwind = true;
    coverage.sections = counts.sections;
    coverage.fields = counts.fields;
    coverage.bytes = counts.bytes;
    coverage.dynamic_fields =
        exports.preemptible().len() + exports.imports().len() + exports.tls().writes() + exports.relative_fields;
    Ok((coverage, exports))
}

fn check(
    objects: &[Elf<'_>],
    out: &Elf<'_>,
    locations: &BTreeMap<(usize, usize), Location>,
    exports: &bald_validate_dynsym::Library<'_>,
    counts: &Coverage,
    pool: &bald_validate_merge::Pool,
    gnu: bool,
) -> Result<bald_validate_got::Inventory, Error> {
    let mut relas = BTreeMap::<_, Vec<_>>::new();
    for (file, object) in objects.iter().enumerate() {
        for &r in &object.relas {
            if object.sections[r.section].name != b".eh_frame" {
                relas.entry((file, r.section)).or_default().push(r);
            }
        }
    }
    let mut fields = 0;
    let mut checked = pool.sections;
    let mut got = bald_validate_got::Table::client_with_locals(true, &exports.local_got).dispatch(out, gnu);
    for (&(file, idx), loc) in locations {
        let s = objects[file].sections[idx];
        if s.size == 0 {
            continue;
        }
        let dest = out.sections[loc.output];
        let offset = (loc.address - dest.addr) as usize;
        if s.kind != 8 {
            let data = dest
                .data
                .get(offset..)
                .and_then(|b| b.get(..s.data.len()))
                .ok_or_else(|| Error::Contradiction("truncated library contribution".into()))?;
            let mut rows = relas.remove(&(file, idx)).unwrap_or_default();
            rows.sort_by_key(|r| r.offset);
            fields += exports.tls().fields(file, &mut rows, |a, b| got.normalized(a, b, "dynamic_tls"));
            fields += fields::check_tls::<Error>(
                (s.data, data),
                loc.address,
                &rows,
                &mut got,
                |r| exports.through_got(file, r.symbol),
                |_| String::new(),
                |r| {
                    pool.field(file, r, loc.address, data)
                        .or_else(|| exports.tls().target(file, r))
                        .or_else(|| exports.field(file, r))
                        .ok_or_else(|| Error::Unsupported("unknown shared target".into()))
                },
            )
            .map_err(|e| {
                let context = |msg| format!("library input {file}, section {idx}: changed contribution: {msg}");
                match e {
                    Error::Unsupported(s) => Error::Unsupported(context(s)),
                    Error::Contradiction(s) => Error::Contradiction(context(s)),
                }
            })?;
        }
        checked += 1;
    }
    if counts.sections != checked || fields != counts.fields || !relas.is_empty() {
        return Err(Error::Contradiction("missing library contribution or field".into()));
    }
    let proof = got.inventory(fields)?;
    got.finish()?;
    Ok(proof)
}
