//! All 32 option vectors and all 256 relocation opcodes, in table order.
use bald_reloc_scan_x86_64_classes::RCLASS;
use std::io::{self, Write};

fn main() -> io::Result<()> {
    let mut out = io::stdout().lock();
    for pie in &RCLASS {
        for shared in pie {
            for symbols in shared {
                for overflow in symbols {
                    for classes in overflow {
                        out.write_all(classes)?;
                    }
                }
            }
        }
    }
    Ok(())
}
