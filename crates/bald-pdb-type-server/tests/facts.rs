use bald_pdb_type_server::type_server::{Facts, Server};
use std::path::Path;

#[test]
fn recorded_identity_and_prefix_digest_vary_independently() {
    let mut server = Server {
        guid: [1; 16],
        age: 1,
        types: vec![],
        ids: vec![],
        facts: Facts { counts: [1, 2, 3], digest: [2; 16] },
    };
    let path = Path::new("server.pdb");
    let original = server.recorded_facts(path);
    assert_eq!((original.guid, original.digest, original.counts), ([1; 16], [2; 16], [1, 2, 3]));
    server.guid = [3; 16];
    assert_eq!(server.recorded_facts(path).digest, original.digest);
    server.facts.digest = [4; 16];
    assert_eq!(server.recorded_facts(path).guid, [3; 16]);
}
