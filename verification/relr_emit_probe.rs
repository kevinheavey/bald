use bald_parallel_write::image::ImageMut;

fn main() {
    let mut out = [189u8; 33];
    let words = [0x0102030405060708u64, 17];
    if let Some(table) = RelrSlots::checked(FileOffset::new(1), 32, 8, words.len(), out.len()) {
        table.write(&mut ImageMut::new(&mut out), |i| words[i]);
        println!("{out:?}");
    } else {
        println!("-");
    }
}
