/// A relocated field's value as `kind` writes it.
pub fn decode(field: &[u8], kind: u8) -> Option<i64> {
    let width = bald_wasm_object::object::Reloc::width_for(kind);
    let value = match width {
        4 => i64::from(u32::from_le_bytes(field.try_into().ok()?)),
        5 => {
            let (mut value, mut shift) = (0u64, 0);
            for &byte in field.get(..5)? {
                value |= u64::from(byte & 0x7f) << shift;
                shift += 7;
            }
            value as i64
        }
        _ => return None,
    };
    let signed = matches!(kind, 1 | 4 | 11 | 12);
    Some(if width == 5 && signed && value & (1 << 34) != 0 { value - (1 << 35) } else { value })
}
