//! GNU separate-debug links stamp their ID *before* splitting. The two
//! files supply the original payloads and section identities. Only the
//! placement of nonallocated records and the final header table changes.
use crate::{bad, find, skeleton, unsupported};
use bald_validate::Error;
use bald_validate_build_id::BuildId;
use bald_validate_elf::Elf;
use std::fmt::Write;

/// Recover the canonical bytes to hash. This is a projection for
/// diagnostics and testing, without a claim about a successful link.
/// Use `verify_split_with` to validate the input/output relationship.
pub fn build_id_input(program: &[u8], companion: &[u8]) -> Result<Vec<u8>, Error> {
    let image = bald_validate_elf::parse(program).map_err(|why| bad(&why.to_string()))?;
    let debug = bald_validate_elf::parse(companion).map_err(|why| bad(&why.to_string()))?;
    skeleton(&image, &debug)?;
    project(program, &image, companion, &debug)
}

fn project(program: &[u8], image: &Elf<'_>, companion: &[u8], debug: &Elf<'_>) -> Result<Vec<u8>, Error> {
    // Keep every byte through the final allocated section. The stripped
    // file retains the original load headers and all loadable payloads.
    let mut end = 64;
    for s in image.sections.iter().filter(|s| s.flags & 2 != 0) {
        if s.kind == 8 {
            return Err(unsupported("NOBITS in build ID projection"));
        }
        end = end.max(s.offset.checked_add(s.size).ok_or_else(|| bad("allocated section overflow"))?);
    }
    let mut bytes = program.get(..end as usize).ok_or_else(|| bad("missing loaded bytes"))?.to_vec();
    let at = u64::from_le_bytes(companion[40..48].try_into().unwrap()) as usize;
    let mut table = companion[at..][..64 * debug.sections.len()].to_vec();
    for (i, s) in debug.sections.iter().enumerate().skip(1) {
        let header = &mut table[i * 64..][..64];
        let offset = if s.flags & 2 != 0 {
            let main = image.sections[i];
            header[4..8].copy_from_slice(&main.kind.to_le_bytes());
            main.offset
        } else {
            if s.align > 16 {
                return Err(unsupported("overaligned debug data"));
            }
            let offset = bytes.len().next_multiple_of(s.align.max(1) as usize);
            bytes.resize(offset, 0);
            bytes.extend_from_slice(s.data);
            offset as u64
        };
        header[24..32].copy_from_slice(&offset.to_le_bytes());
    }
    let shoff = bytes.len().next_multiple_of(8);
    bytes.resize(shoff, 0);
    bytes[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    bytes[60..64].copy_from_slice(&companion[60..64]);
    bytes.extend_from_slice(&table);
    Ok(bytes)
}

// Verify the requested digest, then require this precise descriptor when
// checking the stripped runtime image. A fresh digest of either half alone
// would cover different bytes.
pub(super) fn verified_id(
    request: BuildId,
    program: &[u8],
    image: &Elf<'_>,
    companion: &[u8],
    debug: &Elf<'_>,
) -> Result<BuildId, Error> {
    if request == BuildId::default() {
        return Ok(request);
    }
    let bytes = project(program, image, companion, debug)?;
    request.check(image, &bytes).map_err(|why| bad(&why.to_string()))?;
    let mut literal = String::from("0x");
    for byte in &find(image, b".note.gnu.build-id")?.data[16..] {
        write!(literal, "{byte:02x}").unwrap();
    }
    literal.parse().map_err(|why: String| bad(&why))
}
