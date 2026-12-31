"""Require real policy transitions, precise calls and the two control paths."""
import unittest

import memory_policy as audit
import policy_trace as trace


def lines(events):
    return "\n".join(f"prctl({op}, {arg}, 0, 0, 0)   = {result}" for op, arg, result in events)


class Policy(unittest.TestCase):
    def test_page_suffix_checks_test_and_release_sites(self):
        original = b"self.address.wrapping_byte_add(offset)\npages.address.wrapping_byte_add(HUGE)\n"
        translated = (b"(self.address as *mut u8).wrapping_add(offset).cast()\n"
                      b"(pages.address as *mut u8).wrapping_add(HUGE).cast()\n")
        sites = []
        for name, arg in [("self", "offset"), ("pages", "HUGE")]:
            before = f"{name}.address.wrapping_byte_add({arg})"
            sites.append(dict(file="huge.rs", byte=original.index(before.encode()), operation="add", qualifier="mut",
                              library=arg == "offset", test=True, before=before,
                              after=f"({name}.address as *mut u8).wrapping_add({arg}).cast()"))
        edit = dict(rule="wrapping byte pointer steps", classification="experimental", sites=sites,
                    comparisons=[dict(records=3, sha256="2" * 64), dict(records=4, sha256="1" * 64)])
        audit.byte_steps(original, translated, edit)
        for wrong in [translated.replace(b"u8", b"u16"), translated.replace(b"HUGE", b"0"),
                      translated.replace(b"pages.", b"self."), translated.replace(b"*mut", b"*const")]:
            with self.assertRaises(ValueError):
                audit.byte_steps(original, wrong, edit)
        for wrong in [dict(edit, sites=sites[:1]), dict(edit, comparisons=[])]:
            with self.assertRaises(ValueError):
                audit.byte_steps(original, translated, wrong)

    def test_nested_and_error_guards(self):
        lift = (trace.SET, 0, "0")
        restore = (trace.SET, 1, "0")
        enabled = (trace.GET, 0, "0")
        disabled = (trace.GET, 0, "1")
        events = [restore, disabled, lift, enabled, enabled, restore, disabled, lift, restore,
                  lift, restore, lift, enabled]
        self.assertEqual(13, trace.verify(lines(events)))
        self.assertEqual(19, len(list(trace.cases())))
        for bad in [lines(events[:-1]), lines(events + [enabled]),
                    lines(events[:5] + events[6:]), lines(events).replace("0, 0, 0)", "1, 0, 0)"),
                    lines(events).replace("PR_GET_THP_DISABLE", "PR_SET_THP_DISABLE")]:
            with self.assertRaises(ValueError):
                trace.verify(bad)

    def test_failures_change_which_guard_restores(self):
        denial = trace.expected(0, 3, trace.DENIED)
        self.assertEqual(denial[2:4], [(trace.SET, 0, trace.DENIED), (trace.GET, 0, "1")])
        self.assertEqual(len(denial), 16)
        self.assertEqual(trace.verify(lines(denial), 0, 3, trace.DENIED), 16)
        partial = trace.expected(0, 2, trace.PARTIAL)
        self.assertEqual(partial[1:3], [(trace.GET, 0, trace.PARTIAL), (trace.GET, 0, "1")])
        for bad in [lines(denial).replace(" (INJECTED)", ""), lines(trace.expected()), lines(partial)]:
            with self.assertRaises(ValueError):
                trace.verify(bad, 0, 3, trace.DENIED)

    def test_typed_thp_requests_and_caller(self):
        name = "prctl_rattle_va_6"
        declaration = ('unsafe extern "C" { #[link_name = "prctl"] pub fn prctl_rattle_va_6('
                       'v0: i32, v1: u64, v2: i32, v3: i32, v4: i32) -> i32; }')
        spec = dict(fixed=1, link_name="prctl", promoted=list(audit.SET), rust_item=f"pub use self::prctl as {name};")
        row = dict(item=declaration, variadic=spec, symbol=dict(weak=True, ifunc=False, version="GLIBC_2.2.5"))
        abi = dict(declarations={name: row})
        self.assertEqual(audit.declaration(abi, name, audit.SET)[0], declaration)
        with self.assertRaises(ValueError):
            audit.declaration(abi, name, audit.GET)
        row["item"] = declaration.replace("v1: u64", "v1: i32")
        with self.assertRaises(ValueError):
            audit.declaration(abi, name, audit.SET)
        call = "libc::prctl(option, status as c_ulong, 0, 0, 0)"
        source = "fn set() {\n    " + call + ";\n}"
        output = source.replace("prctl", name)
        sites = [{"after": name, "import": name, "symbol": "prctl", "promoted": list(audit.SET)}]

        def check(code, evidence):
            audit.caller(code, source, "fn set(", "fn set(", call, name, evidence, audit.SET)

        check(output, sites)
        for code, evidence in [(output + output, sites), (source, sites), (output, []),
                               (output.replace("status", "!status"), sites)]:
            with self.assertRaises(ValueError):
                check(code, evidence)


if __name__ == "__main__":
    unittest.main()
