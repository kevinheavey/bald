use bald_macho_autolink::{Asked, requests};

fn words(words: &[&str]) -> Vec<String> {
    words.iter().map(|&word| word.to_owned()).collect()
}

#[test]
fn reads_up_to_the_first_unknown_word() {
    let read = words(&["-lz", "-framework", "Cocoa", "-l"]);
    assert_eq!(requests(&read), (vec![Asked::Library("z"), Asked::Framework("Cocoa"), Asked::Library("")], false));
    let unknown = words(&["-lz", "-weak_framework", "Cocoa", "-lm"]);
    assert_eq!(requests(&unknown), (vec![Asked::Library("z")], true));
    assert_eq!(requests(&words(&["-framework"])), (vec![], true));
    assert_eq!(requests(&[]), (vec![], false));
}
