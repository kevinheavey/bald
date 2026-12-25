use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_insert_contract::bounds::replay_assignments;
use bald_layout_script_types::OutSecs;
use rustc_hash::FxHashMap;

/// The keys that the first call of a pass finds serve the others, whatever sizes the pass has set since.
#[test]
fn shared_keys_give_what_new_ones_do() {
    let mut seed = 1u32;
    let mut random = |limit: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit
    };
    let anchors = [".text", ".rodata", ".data", ".bss", ".sbss", ".tdata", ".s0", ".s1"];
    let mut differ = 0;
    for _ in 0..500 {
        let arch = [Arch::X86_64, Arch::S390x, Arch::Riscv64][random(3)];
        let count = 1 + random(12);
        let mut text = String::new();
        for index in 0..count {
            let side = ["AFTER", "BEFORE"][random(2)];
            let anchor = anchors[random(anchors.len())];
            text += &format!("SECTIONS {{ .s{index} : {{ *(.s{index}) }} . = . + 4; }} INSERT {side} {anchor};\n");
        }
        let script = bald_script_parse::parse(&text).unwrap().sections.unwrap();
        let mut outputs = OutSecs::default();
        let (w, x) = (SHF_ALLOC | SHF_WRITE, SHF_ALLOC | SHF_EXECINSTR);
        let mut order = Vec::new();
        for (name, flags, kind) in [
            (".text", x, SHT_PROGBITS),
            (".rodata", SHF_ALLOC, SHT_PROGBITS),
            (".tbss", w | SHF_TLS, SHT_NOBITS),
            (".data", w, SHT_PROGBITS),
            (".sdata", w, SHT_PROGBITS),
            (".sbss", w, SHT_NOBITS),
            (".bss", w, SHT_NOBITS),
            ("orphan", w, SHT_NOBITS),
        ] {
            if random(4) != 0 {
                order.push(outputs.get_sec(name.as_bytes(), flags, kind));
            }
        }
        for index in 0..count {
            let section = outputs.get_script_sec(format!(".s{index}").as_bytes(), w, SHT_PROGBITS, 2 * index);
            order.insert(random(order.len() + 1), section);
        }
        let shared = Default::default();
        let mut values = FxHashMap::default();
        for index in 0..count {
            for &id in &order {
                let output = &mut outputs.secs[id];
                (output.addr, output.size) = (0x1000 * random(9) as u64, random(3) as u64);
                output.align = 1 << random(5);
            }
            let mut fresh = values.clone();
            for (keys, values) in [(&Default::default(), &mut fresh), (&shared, &mut values)] {
                let at = (2 * index + 1, 0x5004);
                replay_assignments(&script, &outputs.secs, &order, arch, at, (0x1000, true), (keys, values));
            }
            assert_eq!(values, fresh);
            differ += usize::from(values.values().any(|&value| value != 0x5004));
        }
    }
    assert!(differ > 500);
}
