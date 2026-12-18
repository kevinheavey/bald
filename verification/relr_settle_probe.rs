fn main() {
    let mut args = std::env::args().skip(1);
    let bytes = args.next().unwrap().parse().unwrap();
    let other = args.next().unwrap() == "1";
    let mut hint = 0;
    let table = ReservedTable { bytes, words: vec![12u64] };
    match settle(&mut hint, Some(table), EntrySize::of(Arch::X86_64), other) {
        RelrPass::Retry => println!("{hint} retry"),
        RelrPass::Ready(Some(t)) => println!("{hint} {:?}", t.as_view().words()),
        RelrPass::Ready(None) => panic!("missing table"),
    }
}
