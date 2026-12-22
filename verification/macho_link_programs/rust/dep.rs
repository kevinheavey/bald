pub trait Speak { fn speak(&self) -> String; }
pub struct Dog;
impl Speak for Dog { fn speak(&self) -> String { "woof".into() } }
thread_local! { pub static DEPTH: std::cell::Cell<i32> = const { std::cell::Cell::new(2) }; }
pub fn explode() -> ! { panic!("from dependency") }
