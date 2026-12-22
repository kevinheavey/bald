fn main() {
    dep::shout!("called");
    println!("{} {}", dep::call(4), dep::calls());
    println!("{:?} {:?}", dep::largest(&[1.5, 9.25, 3.0]), dep::largest::<u8>(&[]));
}
