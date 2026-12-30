//! Normalize only LINK library-search records. Other diagnostics can
//! contain arbitrary object names and need not be valid UTF-8.
use std::io::{Error, Result};

fn decode(log: Vec<u8>) -> Result<Vec<u8>> {
    let big = log.starts_with(&[0xfe, 0xff]);
    let bom = big || log.starts_with(&[0xff, 0xfe]);
    // Some tools redirect wide text without a BOM. Require a run of
    // ASCII UTF-16LE characters, rather than treating any NUL as proof.
    if !bom
        && !log.get(..12).is_some_and(|b| {
            b.as_chunks::<2>().0.iter().all(|c| c[1] == 0 && (c[0].is_ascii_graphic() || c[0].is_ascii_whitespace()))
        })
    {
        return Ok(log);
    }
    let (words, rest) = log[if bom { 2 } else { 0 }..].as_chunks::<2>();
    if !rest.is_empty() {
        return Err(Error::other("truncated UTF-16 LINK diagnostics"));
    }
    let words = words.iter().map(|&w| if big { u16::from_be_bytes(w) } else { u16::from_le_bytes(w) });
    let text = char::decode_utf16(words).collect::<std::result::Result<String, _>>().map_err(Error::other)?;
    Ok(text.into_bytes())
}

fn translated(line: &[u8]) -> Option<&[u8]> {
    let text = std::str::from_utf8(line).ok()?.trim_start_matches('\u{feff}').trim();
    let record = text.strip_suffix([':', '：'])?.trim_end();
    let file = [" を検索中", " 검색 중", " aranıyor"]
        .iter()
        .find_map(|suffix| record.strip_suffix(suffix))
        .or_else(|| {
            [
                "Durchsuchen von ",
                "Hledá se ",
                "Recherche en cours ",
                "Ricerca di ",
                "Trwa wyszukiwanie elementu ",
                "Pesquisando ",
                "Поиск ",
                "正在搜尋 ",
                "Suche in ",
                "Recherche de ",
                "Recherche dans ",
                "Buscando ",
                "Buscando en ",
                "Ricerca in ",
                "正在搜索 ",
                "検索中 ",
            ]
            .iter()
            .filter_map(|prefix| record.strip_prefix(prefix))
            .min_by_key(|s| s.len())
        })?
        .trim();
    file.as_bytes().last_chunk::<4>()?.eq_ignore_ascii_case(b".lib").then_some(file.as_bytes())
}

pub fn normalize(log: Vec<u8>) -> Result<Vec<u8>> {
    let mut log = decode(log)?;
    if log.starts_with(b"\xef\xbb\xbf") {
        log.drain(..3);
    }
    let mut out = Vec::new();
    let mut start = 0;
    let mut at = 0;
    for line in log.split_inclusive(|&b| b == b'\n') {
        if !line.trim_ascii_start().starts_with(b"Searching ")
            && let Some(file) = translated(line)
        {
            out.extend_from_slice(&log[start..at]);
            out.extend_from_slice(b"Searching ");
            out.extend_from_slice(file);
            out.extend_from_slice(b":\n");
            start = at + line.len();
        }
        at += line.len();
    }
    if start == 0 {
        return Ok(log);
    }
    out.extend_from_slice(&log[start..]);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn linkui_library_search_records() {
        for line in [
            "Durchsuchen von %:",
            "Hledá se %:",
            "Recherche en cours %\u{a0}:",
            "Ricerca di %:",
            "Trwa wyszukiwanie elementu %:",
            "Pesquisando %:",
            "Поиск %:",
            "正在搜尋 %: ",
            "% を検索中:",
            "% 검색 중:",
            "% aranıyor:",
            "Buscando %:",
            "正在搜索 %:",
        ] {
            assert_eq!(normalize(line.replace('%', "é.lib").into_bytes()).unwrap(), "Searching é.lib:\n".as_bytes());
        }
        let wide = "Searching target.lib:".encode_utf16().flat_map(u16::to_le_bytes).collect();
        assert_eq!(normalize(wide).unwrap(), b"Searching target.lib:");
    }
    #[test]
    fn unicode_library_names_and_unrelated_lines() {
        let text = " Recherche de R:\\objects\\λ.lib :\r\nwarning: ignore.lib:\n";
        let expected = "Searching R:\\objects\\λ.lib:\nwarning: ignore.lib:\n".as_bytes();
        assert_eq!(normalize(text.as_bytes().to_vec()).unwrap(), expected);
        let words = "\u{feff}".encode_utf16().chain(text.encode_utf16());
        assert_eq!(normalize(words.clone().flat_map(u16::to_le_bytes).collect()).unwrap(), expected);
        assert_eq!(normalize(words.flat_map(u16::to_be_bytes).collect()).unwrap(), expected);
        assert!(normalize(vec![255, 254, 0]).is_err());
    }
}
