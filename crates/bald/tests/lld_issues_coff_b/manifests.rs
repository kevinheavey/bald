//! `/manifest:embed` with `/manifestinput:` documents.

use crate::{available, console, entry_and_helper, lld_link, ok, s, with};
use bald_test_support_pe::pe::P;

/// The embedded manifest's XML text: from `<?xml` to the closing `</assembly>`.
fn embedded_manifest(image: &std::path::Path) -> String {
    let bytes = std::fs::read(image).unwrap();
    let start = bytes.windows(5).position(|w| w == b"<?xml").expect("an embedded manifest");
    let end = start + bytes[start..].windows(11).position(|w| w == b"</assembly>").expect("</assembly>") + 11;
    String::from_utf8_lossy(&bytes[start..end]).into_owned()
}

const LONG_PATH_MANIFEST: &str = r#"<?xml version="1.0" encoding="UTF-8" standalone="yes"?>
<assembly xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0">
  <trustInfo xmlns="urn:schemas-microsoft-com:asm.v3">
    <security>
      <requestedPrivileges>
        <requestedExecutionLevel level="asInvoker" uiAccess="false"/>
      </requestedPrivileges>
    </security>
  </trustInfo>
  <application xmlns="urn:schemas-microsoft-com:asm.v3">
    <windowsSettings xmlns:ws2="http://schemas.microsoft.com/SMI/2016/WindowsSettings">
        <ws2:longPathAware>true</ws2:longPathAware>
    </windowsSettings>
  </application>
</assembly>
"#;

/// LLD #57715: merging a `/manifestinput:` manifest rewrites `requestedExecutionLevel`'s
/// attributes as `ms_asmv1:level`/`ms_asmv1:uiAccess`, which Windows rejects ("attribute level
/// is missing"); the attributes must stay unprefixed.
#[test]
fn lld_57715_merged_manifest_keeps_attributes_unprefixed() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let (entry, helper) = entry_and_helper(&t);
    let manifest = t.path("test.manifest");
    std::fs::write(&manifest, LONG_PATH_MANIFEST).unwrap();
    let input = format!("/manifestinput:{}", s(&manifest));
    let flags = console("m.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&entry), s(&helper), "/manifest:embed", &input])));
    let xml = embedded_manifest(&t.path("m.exe"));
    assert!(!xml.contains("ms_asmv1:level") && !xml.contains("ms_asmv1:uiAccess"), "{xml}");
    assert!(xml.contains("level=\"asInvoker\"") || xml.contains("level='asInvoker'"), "{xml}");
}

/// LLD #58444: the same `/manifestinput:` given twice duplicates the `<windowsSettings>`
/// element in the merged manifest, which Windows rejects; link.exe merges it once.
#[test]
#[ignore = "Bald has this bug (LLD #58444): a repeated /manifestinput duplicates <windowsSettings>"]
fn lld_58444_repeated_manifestinput_merges_once() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let (entry, helper) = entry_and_helper(&t);
    let manifest = t.path("app.manifest");
    std::fs::write(&manifest, LONG_PATH_MANIFEST).unwrap();
    let input = format!("/manifestinput:{}", s(&manifest));
    let flags = console("m2.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&entry), s(&helper), "/manifest:embed", &input, &input])));
    let xml = embedded_manifest(&t.path("m2.exe"));
    assert_eq!(xml.matches("<windowsSettings").count(), 1, "{xml}");
}

/// LLD #123323: a `/manifestinput:` whose `<assembly>` has no default namespace but an
/// `asmv2:` prefix crashes lld-link; it must merge it or fail with a diagnostic, not crash.
#[test]
fn lld_123323_manifest_without_default_namespace_does_not_crash() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let (entry, helper) = entry_and_helper(&t);
    let manifest = t.path("v2.manifest");
    std::fs::write(
        &manifest,
        r#"<?xml version="1.0" encoding="UTF-8" standalone="yes"?>
<assembly manifestVersion="1.0" xmlns:asmv2="urn:schemas-microsoft-com:asm.v2">
	<asmv2:trustInfo>
		<security>
			<requestedPrivileges>
				<requestedExecutionLevel level="asInvoker" uiAccess="false"/>
			</requestedPrivileges>
		</security>
	</asmv2:trustInfo>
</assembly>
"#,
    )
    .unwrap();
    let input = format!("/manifestinput:{}", s(&manifest));
    let flags = console("v.exe");
    let output = lld_link(&t, &with(&flags, &[s(&entry), s(&helper), "/manifest:embed", &input]));
    let error = String::from_utf8_lossy(&output.stderr);
    // A signal leaves no exit code; a Rust panic exits with 101.
    assert!(output.status.code().is_some_and(|code| code != 101), "crashed: {error}");
}
