//! Reading one member of a reproducer archive.

/// The contents of the member named `name` in a ustar archive, following
/// pax `path` records and GNU long names.
pub fn member(archive: &[u8], name: &str) -> Result<Vec<u8>, String> {
    let mut at = 0;
    let mut long_name: Option<Vec<u8>> = None;
    while at + 512 <= archive.len() {
        let header = &archive[at..at + 512];
        if header.iter().all(|&b| b == 0) {
            break;
        }
        let size = octal(&header[124..136]).ok_or("tar header has an invalid size")?;
        let data_start = at + 512;
        let data_end =
            data_start.checked_add(size).filter(|&end| end <= archive.len()).ok_or("truncated tar member")?;
        let data = &archive[data_start..data_end];
        at = data_start + size.div_ceil(512) * 512;
        match header[156] {
            b'x' => {
                long_name = pax_path(data).or(long_name);
                continue;
            }
            b'L' => {
                long_name = Some(data.split(|&b| b == 0).next().unwrap_or_default().to_vec());
                continue;
            }
            b'g' => continue,
            _ => {}
        }
        let path = long_name.take().unwrap_or_else(|| {
            let field = |bytes: &[u8]| bytes.split(|&b| b == 0).next().unwrap_or_default().to_vec();
            let base = field(&header[..100]);
            let prefix = if &header[257..262] == b"ustar" { field(&header[345..500]) } else { Vec::new() };
            if prefix.is_empty() { base } else { [prefix, b"/".to_vec(), base].concat() }
        });
        if path == name.as_bytes() {
            return Ok(data.to_vec());
        }
    }
    Err(format!("filename {name:?} not found"))
}

fn octal(field: &[u8]) -> Option<usize> {
    let text = std::str::from_utf8(field).ok()?.trim_matches(|c: char| c == '\0' || c == ' ');
    if text.is_empty() {
        return Some(0);
    }
    usize::from_str_radix(text, 8).ok()
}

fn pax_path(records: &[u8]) -> Option<Vec<u8>> {
    let mut rest = records;
    let mut found = None;
    while !rest.is_empty() {
        let space = rest.iter().position(|&b| b == b' ')?;
        let length: usize = std::str::from_utf8(&rest[..space]).ok()?.parse().ok()?;
        let record = rest.get(space + 1..length)?;
        if let Some(path) = record.strip_prefix(b"path=") {
            found = Some(path.strip_suffix(b"\n").unwrap_or(path).to_vec());
        }
        rest = &rest[length..];
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header(name: &[u8], size: usize, kind: u8) -> Vec<u8> {
        let mut header = vec![0; 512];
        header[..name.len()].copy_from_slice(name);
        let size = format!("{size:011o}\0");
        header[124..136].copy_from_slice(size.as_bytes());
        header[156] = kind;
        header[257..262].copy_from_slice(b"ustar");
        header
    }

    fn padded(data: &[u8]) -> Vec<u8> {
        let mut data = data.to_vec();
        data.resize(data.len().div_ceil(512) * 512, 0);
        data
    }

    #[test]
    fn member_finds_plain_and_pax_named_files() {
        let pax = b"25 path=link/version.txt\n";
        let archive = [
            header(b"link/response.txt", 3, b'0'),
            padded(b"abc"),
            header(b"PaxHeader", pax.len(), b'x'),
            padded(pax),
            header(b"ignored", 10, b'0'),
            padded(b"bald 1.0.0"),
            vec![0; 1024],
        ]
        .concat();
        assert_eq!(member(&archive, "link/response.txt").unwrap(), b"abc");
        assert_eq!(member(&archive, "link/version.txt").unwrap(), b"bald 1.0.0");
        assert!(member(&archive, "missing").is_err());
    }
}
