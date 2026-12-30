//! What the words of an LC_LINKER_OPTION ask for.

/// A library that an object asks for.
#[derive(Debug, PartialEq, Eq)]
pub enum Asked<'words> {
    /// `-lNAME`
    Library(&'words str),
    /// `-framework NAME`
    Framework(&'words str),
}

/// The requests before the first word that is no such option, and whether there is such a word.
pub fn requests(words: &[String]) -> (Vec<Asked<'_>>, bool) {
    let mut found = Vec::new();
    let mut at = 0;
    while at < words.len() {
        if words[at] == "-framework" {
            at += 1;
            if at == words.len() {
                return (found, true);
            }
            found.push(Asked::Framework(&words[at]));
        } else if let Some(name) = words[at].strip_prefix("-l") {
            found.push(Asked::Library(name));
        } else {
            return (found, true);
        }
        at += 1;
    }
    (found, false)
}
