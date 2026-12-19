use bald_eh_frame_pc_begin::{DW_EH_PE_UDATA4, decode_pc_begin_in};

#[test]
fn truncated_pc_begin_is_an_error() {
    let error = decode_pc_begin_in(&[0; 3], DW_EH_PE_UDATA4, 0, 8, false).unwrap_err();
    assert!(error.to_string().contains("truncated pc_begin"));
}
