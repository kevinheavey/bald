{
    if args.elf.linking.ld_lld
        && args.elf.optimization.emulation.is_none()
        && files.iter().all(|f| f.e_machine == 0)
        && dsos.is_empty()
        && lazy_target.is_none()
        && script_arch().is_none()
    {
        anyhow::bail!("target emulation unknown: -m or at least one .o file required");
    }
    // Infer from inputs before emulation or input-free LLD formats; all inputs must match.
    files
        .iter()
        .find_map(|f| Arch::from_ident(f.e_machine, f.elf32, f.big_endian))
        .or_else(|| dsos.iter().find_map(|dso| Arch::from_ident(dso.e_machine, dso.elf32, dso.big_endian)))
        .or_else(|| lazy_target.and_then(|(machine, elf32, big)| Arch::from_ident(machine, elf32, big)))
        .or(args.elf.optimization.emulation)
        .or_else(|| args.elf.linking.ld_lld.then(script_arch).flatten())
        .unwrap_or(Arch::X86_64)
}
