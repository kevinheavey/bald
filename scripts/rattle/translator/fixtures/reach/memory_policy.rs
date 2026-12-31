use bald_memory_advice as policy;

fn early_return() -> Result<(), u32> {
    let _restore = policy::output_folios_if(|| true);
    Err(73)
}

fn main() {
    // A link without this restriction must leave both helpers idle.
    drop(policy::output_folios_if(|| panic!("ineligible link consulted the filesystem")));
    policy::metadata_pages(false);
    policy::keep_thp_off();
    policy::metadata_pages(false);
    policy::clear_inherited_thp_disable();
    drop(policy::output_folios_if(|| false));

    // A nested guard sees the lifted policy. Dropping it must not
    // reinstate the flag while the enclosing caller is still writing.
    {
        let _outer = policy::output_folios_if(|| true);
        drop(policy::output_folios_if(|| true));
        drop(policy::output_folios_if(|| true));
    }
    assert_eq!(early_return(), Err(73));
    policy::metadata_pages(true);
    policy::metadata_pages(false);
    policy::allow_thp_for_link();
    policy::allow_thp_for_link();
    policy::metadata_pages(false);
    policy::clear_inherited_thp_disable();
    println!("guards ok");
}
