use std::signal::{Signal, Signals};

fn main() {
    for number in 1..=64u32 {
        if let Some(sig) = Signal::from_number(number) {
            assert_eq!(sig.number(), number);
            println!("signal {}", number);
        }
    }
    let first = Signals::new(&[Signal::User1]).unwrap();
    assert!(first.close().is_ok());
    assert!(std::thread::spawn(|| ()).join().is_ok());
    match Signals::new(&[Signal::User2]) {
        Ok(_) => panic!("subscribed after starting a thread"),
        Err(e) => assert_eq!(e.kind(), std::io::ErrorKind::Unsupported),
    }
    println!("subscription checked");
}
