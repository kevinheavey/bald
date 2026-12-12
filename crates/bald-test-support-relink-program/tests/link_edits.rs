use bald_test_support_relink_program::edits::{Edit, LinkEdits};
use bald_test_support_relink_program::rng::Rng;

#[test]
fn random_link_edits_respect_independent_capabilities() {
    for mask in 0..16 {
        let link = LinkEdits {
            flags: usize::from(mask & 1 != 0),
            order: mask & 2 != 0,
            scripts: if mask & 4 != 0 { 3 } else { 1 },
            versions: if mask & 8 != 0 { 2 } else { 0 },
        };
        let mut rng = Rng::new(1);
        let edits: Vec<_> = (0..1000).map(|_| Edit::random(&mut rng, link)).collect();
        assert_eq!(edits.iter().any(|edit| matches!(edit, Edit::LinkFlag(_))), link.flags > 0);
        assert_eq!(edits.contains(&Edit::Order), link.order);
        assert_eq!(edits.contains(&Edit::Script), link.scripts > 1);
        assert_eq!(edits.contains(&Edit::VersionScript), link.versions > 1);
        assert!(edits.iter().any(|edit| matches!(edit, Edit::Touch(_))));
    }
}
