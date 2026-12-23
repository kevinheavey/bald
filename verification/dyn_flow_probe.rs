//! Exercise the public TLS, dynamic and IPLT writers with real GOT layout and byte storage.
#[path = "../crates/bald-test-support-resolution/src/lib.rs"]
mod fixture;
#[path = "../crates/bald-test-support-output-section/src/lib.rs"]
mod output;

use bald_elf_types::{Arch, SHT_RELA};
use bald_got_key::{GotEntry as G, GotTarget};
use bald_got_types::GotTable;
use bald_input_name::NameHashContext;
use bald_input_types::{DynamicSymbolId, FileId, GlobalId, SectionRelocationId, SymbolId, SymbolValue};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_types::{CopyAlias, CopyRelocation, CopyRelocationId, DynStringOffset, DynsymMap, IfuncSections};
use bald_output_dyn_records::{
    context::{RelocationInfo, RelocationLayout},
    tls,
};
use bald_output_dyn_relocs as writers;
use bald_parallel_write::image::ImageMut;
use bald_tlsdesc_types::Layout;

fn exercise(mode: usize, bits: usize) {
    let keys = NameHashContext::default();
    let mut resolution = fixture::empty_resolution(keys.keys(), vec![]);
    let mut symbols = DynsymMap::default();
    let count = 65;
    if mode != 19 {
        symbols.make_dense(count);
    }
    let mut flags = [3; 65];
    for i in 0..count as u32 {
        let id = GlobalId::from_u32(i);
        symbols.insert(id, DynamicSymbolId::from_u32(i + 7));
        resolution.values.set(id, SymbolValue::resolved(32 + u64::from(i)));
    }
    let mut got = GotTable::default();
    got.word = 8;
    got.size = 24;
    let file = FileId::from_u32(0);
    let site = SectionRelocationId::from_usize_unchecked(1, 2);
    let imported = GotTarget::Global(GlobalId::from_u32(0));
    let hidden = GotTarget::Global(GlobalId::from_u32(1));
    let local = GotTarget::Local(file, SymbolId::from_u32(0));
    if mode >= 20 {
        got.add(G::TlsIndex(imported));
    } else if mode >= 17 {
        let entries: Vec<_> = (0..65)
            .map(|i| {
                let t = GotTarget::Global(GlobalId::from_u32(i));
                if mode == 19 { G::TpOff(t) } else { G::Addr(t) }
            })
            .collect();
        got.reserve(&entries, count);
        got.no_relaxable_addresses = true;
        for key in entries {
            got.add(key);
            got.add(key);
        }
        if mode == 18 {
            got.add(G::TpOff(imported));
        }
    } else if mode >= 12 {
        got.add(G::Addr(imported));
        got.add(G::TlsIndex(imported));
    } else if mode <= 2 {
        flags[1] = 2;
        for entry in [
            G::Addr(imported),
            G::TpOff(imported),
            G::TpOff(hidden),
            G::TpOff(local),
            G::DtpOff(imported),
            G::DtpOff(hidden),
            G::TlsIndex(imported),
            G::TlsIndex(hidden),
            G::TlsLdIndex,
            G::TlsDesc(imported),
            G::TlsDesc(local),
        ] {
            got.add(entry);
        }
        if mode == 1 {
            got.add(G::TpOffAt(file, site));
        } else {
            got.add_tpoff_at(G::TpOffAt(file, site), imported, -9);
        }
        if mode == 2 {
            got.add(G::DtpOffAt(file, site));
        } else {
            got.add_dtpoff_at(G::DtpOffAt(file, site), imported, 11);
        }
        got.add(G::TlsIndex(local));
    } else {
        let len = match mode {
            3 => 63,
            4 => 64,
            _ => 65,
        };
        for i in 0..len {
            got.add(G::TpOff(GotTarget::Global(GlobalId::from_u32(i))));
        }
        match mode {
            6 => got.entries[64].1 += 8,
            7 => flags[64] = 0,
            8 => got.entries[64].0 = G::DtpOff(imported),
            9 => got.word = 4,
            _ => {}
        }
    }
    let plt = bits & 16 != 0;
    let sections = [output::section(b".rela.plt", 0, SHT_RELA, 2048, 8, 0)];
    let ld = RelocationLayout {
        compare_reused: false,
        cet: None,
        arch: Arch::X86_64,
        lld: bits & 1 != 0,
        outsecs: &sections,
        placements: &[],
        got: &got,
        got_addr: 4096,
        got_sec: None,
        iplt_resolvers: &[],
        iplt: &Default::default(),
        ifunc_sections: None,
        eh: None,
        abs64_sites: &[],
        auth_data_sites: None,
        global_flags: &flags,
        merge: &[],
        values: &[&[SymbolValue::resolved(10)]],
        tls_base: 64,
        pie: true,
        shared: bits & 2 != 0,
        addends: &Default::default(),
        deletions: &Default::default(),
    };
    let desc = Layout { count: 2, lazy: None };
    let dy = RelocationInfo {
        got_first: false,
        tlsdesc: (bits & 4 != 0).then_some(&desc),
        memtag: None,
        auth_relr: false,
        rela_dyn_sec: None,
        relr_dyn_sec: None,
        rela_plt_sec: Some(OutputSectionId::from_u32(0)),
        relacount: 0,
        plt_symbol_count: 1,
        glob_dat: &[],
        copies: &[],
        copy_aliases: &[],
        preemptible: &Default::default(),
        unaligned_base: None,
        dynsym_map: &symbols,
        loader: bits & 8 != 0,
    };
    let capacity = match mode {
        10 => 24 + 65 * 24 - 1,
        20 => 24 + 2 * 24 - 1,
        _ => 2048,
    };
    let mut bytes = vec![0xa5; capacity];
    let mut out = ImageMut::new(&mut bytes);
    let mut offset = if mode == 11 || mode == 21 { usize::MAX } else { 24 };
    let mut panic_status = false;
    let result = if mode >= 20 {
        // Probe the partial prefix on generic slice failure. Only the two
        // deliberate short-buffer cases run behind an unwind boundary.
        let hook = std::panic::take_hook();
        std::panic::set_hook(Box::new(|_| {}));
        let call = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            tls::write(&mut out, &resolution, ld, dy, &mut offset)
        }));
        std::panic::set_hook(hook);
        panic_status = call.is_err();
        call.unwrap_or(Ok(()))
    } else if (12..17).contains(&mode) {
        let sec = OutputSectionId::from_u32(0);
        let copy = |idx, address, duplicate| CopyRelocation {
            global: GlobalId::from_u32(idx),
            address,
            duplicate,
            readonly: false,
            weak: false,
        };
        let copies = [copy(1, 8192, false), copy(2, 8200, true)];
        let alias = |idx, copy_record| CopyAlias {
            name: DynStringOffset::from_usize_unchecked(1),
            copy: CopyRelocationId::from_usize_unchecked(1),
            index: DynamicSymbolId::from_u32(idx),
            sym_type: 1,
            weak: false,
            copy_record,
            size: 8,
        };
        let aliases = [alias(10, false), alias(11, true)];
        let ld = RelocationLayout {
            pie: false,
            iplt_resolvers: &[123, 456],
            ifunc_sections: Some(IfuncSections {
                iplt: sec,
                igot: sec,
                rela_iplt: (mode == 16).then_some(sec),
                in_rela_dyn: mode == 12 || mode == 15,
                tail: bald_layout_types::IpltTail::None,
                ibt: false,
                pac: false,
            }),
            ..ld
        };
        let dy = RelocationInfo {
            rela_dyn_sec: Some(sec),
            glob_dat: &[GlobalId::from_u32(0)],
            copies: &copies,
            copy_aliases: &aliases,
            ..dy
        };
        match mode {
            12 => bald_par::Par::enter(|par| writers::write_dynamic(par, &mut out, &[], &resolution, ld, dy)),
            13 => bald_par::Par::enter(|par| writers::write_dynamic_inputs(par, &mut out, &[], &resolution, ld, dy)),
            _ => writers::write_iplt(&mut out, ld, dy),
        }
    } else if plt {
        tls::write_plt(&mut out, &resolution, ld, dy)
    } else {
        tls::write(&mut out, &resolution, ld, dy, &mut offset)
    };
    // Include the full buffer. Sentinel bytes on both sides detect stray writes.
    print!(
        "{mode} {bits} {} {offset} {} ",
        if panic_status { 2 } else { result.is_err() as u8 },
        got.only_indexed_addresses() as u8
    );
    for b in bytes {
        print!("{b:02x}");
    }
    println!();
}

fn main() {
    for mode in 0..22 {
        for bits in 0..if mode < 3 { 32 } else { 1 } {
            exercise(mode, bits);
        }
    }
}
