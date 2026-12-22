use dep::Speak;
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let boxed: Box<dyn Speak> = Box::new(dep::Dog);
    dep::DEPTH.set(7);
    println!("{} {} {}", boxed.speak(), dep::DEPTH.get(), std::thread::spawn(|| dep::DEPTH.get()).join().unwrap());
    println!("{:?}", std::panic::catch_unwind(|| dep::explode()).unwrap_err().downcast_ref::<&str>());
}
