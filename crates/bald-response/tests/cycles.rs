use bald_response::Arguments;
use bald_test_support_alloc::Requests;

#[global_allocator]
static ALLOCATOR: Requests<true> = Requests::<true>::new();

const FILLER: usize = 64 << 10;

/// Response files in a directory of their own.
struct Files(std::path::PathBuf);

impl Files {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("bald-response-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn reference(&self, name: &str) -> String {
        format!("@{}", self.0.join(name).display())
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.0.join(name), text).unwrap();
    }
}

impl Drop for Files {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn a_file_that_includes_itself_is_read_once() {
    let files = Files::new("self");
    let own = files.reference("own");
    files.write("own", &format!("{} {own}", "x".repeat(FILLER)));
    let (result, counts) = ALLOCATOR.count(|| Arguments::from_lld_link_options(&[&own]));
    assert!(result.err().unwrap().to_string().contains("includes itself"));
    // Reading it until the nesting limit asks for over 128 MB.
    assert!(counts.bytes < 16 * FILLER, "{} bytes", counts.bytes);
}

#[test]
fn files_that_include_each_other_are_read_once() {
    let files = Files::new("mutual");
    let (first, second) = (files.reference("first"), files.reference("second"));
    files.write("first", &format!("{} {second} two", "x".repeat(FILLER)));
    files.write("second", &format!("three {first}"));
    let (result, counts) = ALLOCATOR.count(|| Arguments::from_lld_link_options(&[&first]));
    assert!(result.err().unwrap().to_string().contains("includes itself"));
    assert!(counts.bytes < 16 * FILLER, "{} bytes", counts.bytes);
}

#[test]
fn a_file_named_twice_in_a_row_is_no_cycle() {
    let files = Files::new("twice");
    let (outer, inner) = (files.reference("outer"), files.reference("inner"));
    files.write("outer", &format!("one {inner} two {inner}"));
    files.write("inner", "three");
    let arguments = Arguments::from_lld_link_options(&[&outer, &outer]).unwrap();
    let once = ["one", "three", "two", "three"];
    assert_eq!(arguments.iter().collect::<Vec<_>>(), [once, once].concat());
}

#[test]
fn files_that_each_name_the_next_twice_reach_a_limit() {
    let files = Files::new("doubling");
    let name = |level: usize| format!("level{level}");
    let doubling = |levels: usize| {
        for level in 0..levels {
            let next = files.reference(&name(level + 1));
            files.write(&name(level), &format!("{next} {next}"));
        }
        files.write(&name(levels), "word");
        Arguments::from_lld_link_options(&[&files.reference(&name(0))])
    };
    assert_eq!(doubling(12).unwrap().iter().len(), 1 << 12);
    // Reading every one would take 2^40 reads.
    assert!(doubling(40).err().unwrap().to_string().contains("over 100000 times"));
}
