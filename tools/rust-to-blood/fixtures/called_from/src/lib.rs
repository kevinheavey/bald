//! The place that a function was called from.
use std::panic::Location;
struct Table {
    built: std::cell::Cell<u32>,
    items: Vec<u32>,
}
#[track_caller]
fn place() -> String {
    format!("{}", Location::caller())
}
#[track_caller]
fn passed_on(extra: u32) -> String {
    if extra > 0 { format!("{} {extra}", place()) } else { place() }
}
fn not_passed_on() -> String {
    passed_on(3)
}
fn own() -> String {
    Location::caller().to_string()
}
impl Table {
    #[track_caller]
    fn sum(&self) -> (u32, String) {
        self.built.set(self.built.get() + 1);
        let text = format!("at {}", Location::caller());
        (self.items.iter().sum(), text)
    }
    #[track_caller]
    fn change(&mut self) -> String {
        let (sum, text) = self.sum();
        self.items.push(sum);
        text
    }
    #[track_caller]
    fn each(&self, f: impl Fn(u32) -> u32) -> String {
        let all: u32 = self.items.iter().map(|&x| f(x)).sum();
        format!("{all} {}", Location::caller())
    }
}
fn is_at(text: &str, line: u32) -> bool {
    text.contains(&format!("src/lib.rs:{line}:"))
}
#[test]
fn the_place_of_a_call() {
    let (a, b, first) = (place(), place(), line!());
    let mut table = Table { built: Default::default(), items: vec![1, 2] };
    let c = table.sum().1;
    let d = table.change();
    let e = table.each(|x| x + 1);
    let (f, g) = (passed_on(0), passed_on(1));
    assert!(is_at(&a, first) && is_at(&b, first) && a != b);
    assert!(is_at(&c, first + 2) && c.starts_with("at "));
    assert!(is_at(&d, first + 3) && is_at(&e, first + 4));
    assert!(e.starts_with("9 "));
    assert!(is_at(&f, first + 5) && is_at(&g, first + 5) && g.ends_with(" 1"));
    assert_eq!(not_passed_on(), not_passed_on());
    assert!(!is_at(&not_passed_on(), first) && not_passed_on().ends_with(" 3"));
    assert_eq!(own(), own());
    assert_eq!(table.built.get(), 2);
}
#[track_caller]
fn in_a_closure() -> [String; 2] {
    let inside = || place();
    [inside(), place()]
}
#[test]
fn a_closure_is_called_from_its_own_place() {
    let [inside, outside] = in_a_closure();
    let here = line!() - 1;
    assert!(!is_at(&inside, here) && is_at(&outside, here));
}
