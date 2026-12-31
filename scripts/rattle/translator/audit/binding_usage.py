"""Validate an optional split between ordinary and test-only platform references."""


def partition(proof, declarations):
    def names(field):
        values = proof.get(field)
        if (not isinstance(values, list) or not all(isinstance(v, str) and v in declarations for v in values)
                or sorted(set(values)) != values):
            raise ValueError(f"invalid platform declaration list {field}")
        return set(values)

    uses = names("uses")
    split = "library_scalar_uses" in proof or "additional_test_uses" in proof
    if "unloaded_with_metadata_withheld" in proof:
        if (proof["unloaded_with_metadata_withheld"] != ["library", "test"] or uses or split
                or any(k in proof for k in ("scalars_only", "provider_modules", "exports", "private_calls"))):
            raise ValueError("invalid inactive dependency record")
        return True, set()
    if not uses:
        raise ValueError("no platform declarations or inactive dependency check")
    if not split:
        return False, set()
    library = names("library_scalar_uses")
    tests = names("additional_test_uses")
    if (not library or not tests or library & tests or library | tests != uses or "scalars_only" in proof
            or any(declarations[n].get("symbol") is not None for n in library)
            or not any(declarations[n].get("symbol") is not None for n in tests)):
        raise ValueError("inconsistent platform declarations for library and tests")
    return False, tests
