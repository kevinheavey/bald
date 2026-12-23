use std::io::{Read, Seek as _, Write as _};

#[test]
fn only_an_adopted_body_returns_its_remaining_range() {
    use crate::{Patch, Plan, Prepared};
    let plan = |body: Option<u8>| Plan {
        patch: Patch {
            source: tempfile::tempfile().unwrap(),
            snapshot: Default::default(),
            writes: Vec::new(),
            uuid: [0; 16],
            code_limit: 16384,
            zeros: Vec::new(),
            renamed: Default::default(),
            literals: false,
        },
        prepared: body.map(|artifact| Prepared { artifact, remaining: (4096, 8192) }),
    };
    let (_, absent) = plan(None).adopt::<()>(|_| panic!("no body to adopt")).unwrap();
    assert!(absent.is_none());
    let refused = plan(Some(3)).adopt(Err);
    assert!(matches!(refused, Err(3)));
    let (_, adopted) = plan(Some(9))
        .adopt(|body| {
            let mut file = tempfile::tempfile()?;
            file.write_all(&[body])?;
            Ok::<_, std::io::Error>(file)
        })
        .unwrap();
    let mut adopted = adopted.unwrap();
    assert_eq!(adopted.remaining, (4096, 8192));
    adopted.file.rewind().unwrap();
    let mut byte = [0];
    adopted.file.read_exact(&mut byte).unwrap();
    assert_eq!(byte, [9]);
}
