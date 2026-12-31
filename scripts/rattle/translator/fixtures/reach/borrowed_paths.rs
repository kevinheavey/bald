use serde_core::de::value::{BorrowedBytesDeserializer, BorrowedStrDeserializer, Error};
use serde_core::de::{Deserialize, Error as _, Unexpected};
use std::path::Path;
fn main() {
    for text in ["", "/", "//dir/./file", "../a//b/", "a\0b", "π/δ"] {
        let a: &Path = Deserialize::deserialize(BorrowedStrDeserializer::<Error>::new(text)).unwrap();
        let b: &Path = Deserialize::deserialize(BorrowedBytesDeserializer::<Error>::new(text.as_bytes())).unwrap();
        assert_eq!(a.as_os_str(), Path::new(text).as_os_str());
        assert_eq!(b.as_os_str(), Path::new(text).as_os_str());
        assert_eq!(a.to_str().unwrap().as_ptr(), text.as_ptr());
        assert_eq!(b.to_str().unwrap().as_ptr(), text.as_ptr());
    }
    let bad = BorrowedBytesDeserializer::<Error>::new(&[b'a', 0xff]);
    let fail: Result<&Path, Error> = Deserialize::deserialize(bad);
    println!("{}", fail.unwrap_err());
    println!("{}", Error::invalid_type(Unexpected::Unsigned(19), &"a path"));
    println!("{}", Error::invalid_length(3, &"four bytes"));
}
