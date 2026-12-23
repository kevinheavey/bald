//! What binding generators and registries do: custom sections, constructors,
//! a section that the program walks, and imports whose names are not identifiers.
use std::cell::RefCell;

#[link(wasm_import_module = "host")]
unsafe extern "C" {
    fn log(text: *const u8, length: usize);
    #[link_name = "add-two"]
    fn add_two(x: i64) -> i64;
}
#[link(wasm_import_module = "./snippets/other.js")]
unsafe extern "C" {
    #[link_name = "log"]
    fn other_log(x: f32) -> f32;
}

#[used]
#[unsafe(link_section = "__schema")]
static SCHEMA: [u8; 6] = *b"schema";

static mut STARTED: u32 = 0;
extern "C" fn start() {
    unsafe { STARTED += 41 }
}
#[used]
#[unsafe(link_section = ".init_array")]
static START: extern "C" fn() = start;

#[used]
#[unsafe(link_section = "registry")]
static TWO: u32 = 2;
#[used]
#[unsafe(link_section = "registry")]
static SEVEN: u32 = 7;
unsafe extern "C" {
    #[link_name = "__start_registry"]
    static FIRST: u32;
    #[link_name = "__stop_registry"]
    static LAST: u32;
}

thread_local!(static LINES: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) });

#[unsafe(no_mangle)]
pub extern "C" fn run(n: u32) -> u32 {
    let entries = unsafe {
        let first = &raw const FIRST;
        std::slice::from_raw_parts(first, (&raw const LAST).offset_from(first) as usize)
    };
    let mut results: Vec<_> = entries.iter().map(|x| x * n).collect();
    results.sort();
    LINES.with_borrow_mut(|l| l.push(format!("{results:?} {}", unsafe { add_two(5) })));
    LINES.with_borrow(|l| l.iter().for_each(|x| unsafe { log(x.as_ptr(), x.len()) }));
    unsafe { STARTED + other_log(1.5) as u32 }
}
