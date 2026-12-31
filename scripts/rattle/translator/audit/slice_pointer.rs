fn main() {
    let mut args = std::env::args().skip(1);
    if let Some(request) = args.next() {
        let request = request.parse::<usize>().unwrap();
        let count = args.next().unwrap().parse::<usize>().unwrap();
        println!("{}", wide::repeated_growth(count, request));
    } else {
        wide::execute();
        let (grown, shrunk) = wide::verify_arena();
        println!("{grown} {shrunk}");
    }
}
