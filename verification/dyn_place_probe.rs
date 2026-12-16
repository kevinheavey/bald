// Call production place_label on every combination of the control bits.
use bald_address_domains::{FileOffset, Lma};
use bald_args_elf::Magic;
use bald_arithmetic::Pow2Alignment;
use bald_layout_builtin_step::{Step, place_label};
use bald_layout_merge_types::OutputSection;
use bald_output_section_bits::{BackendMetadata, HostedInputs, ScriptInputPolicy};

fn main() {
    for bits in 0u64..4096 {
        let bit = |n| bits & (1u64 << n) != 0u64;
        for case in 0..4 {
            let mut addr = if bit(0) { 8192 } else { 8203 };
            let mut off = if bit(1) { 4072 } else { 4129 };
            let mut first = bit(2).then_some(6144);
            let mut stop = if bit(3) {
                addr
            } else if bit(4) {
                6200
            } else {
                0
            };
            let mut prev = bit(4);
            let mut wrote = bit(5);
            let mut tls = bit(6).then_some(8991);
            let flags = u64::from(bit(7)) + 2 + 1024 * u64::from(bit(8));
            let nobits = bit(9);
            let relro = bit(10);
            let removed = bit(11);
            let nmagic = case == 1 || case == 2;
            let align = match case {
                0 => 1,
                1 => 128,
                2 => 4096,
                _ if bit(0) => 3,
                _ => 8,
            };
            let size = match case {
                0 if !bit(5) => 0,
                3 => u64::MAX - 8192,
                _ => 73,
            };
            let mut section = OutputSection {
                name: Box::default(),
                flags,
                size,
                align,
                sh_type: if nobits { 8 } else { 1 },
                script_command: None,
                entsize: 0,
                addr: 0,
                lma: Lma::new(0),
                offset: FileOffset::new(0),
                rank: 0,
                inputs: HostedInputs::ORDINARY,
                script_name_primary: false,
                backend_metadata: BackendMetadata::NONE,
                script_input_policy: ScriptInputPolicy::NONE,
                mbind_node: 0,
            };
            print!("{bits} {case} ");
            if place_label(
                Step {
                    section: &mut section,
                    magic: if nmagic { Magic::NMagic } else { Magic::Normal },
                    page: Pow2Alignment::new(4096).unwrap(),
                    relro,
                    segment_address: 4096,
                    segment_offset: 0,
                    address: &mut addr,
                    offset: &mut off,
                    relro_start: &mut first,
                    relro_end: &mut stop,
                    previous_relro: &mut prev,
                    wrote_writable: &mut wrote,
                    tbss_cursor: &mut tls,
                },
                removed,
            )
            .is_none()
            {
                println!("0");
            } else {
                println!(
                    "1 {} {} {} {addr} {off} {} {stop} {} {} {}",
                    section.addr,
                    section.offset.get(),
                    section.lma.get(),
                    first.unwrap_or(0),
                    u8::from(prev),
                    u8::from(wrote),
                    tls.unwrap_or(0)
                );
            }
        }
    }
}
