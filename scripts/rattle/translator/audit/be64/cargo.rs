use bald_input_be64::InPlace as BigEndianJob;

// Keep the public entry points and the real storage owner in this control.
fn be64_object(par: &Par, data: &[u8], summary: bool) -> Result<Vec<u8>> {
    let storage = LinkStorage::new();
    if summary {
        bald_input_be64::summary(par, &storage, "member.o", data).map(|image| image.to_vec())
    } else {
        bald_input_be64::transcode(par, &storage, "member.o", data).map(|image| image.to_vec())
    }
}
