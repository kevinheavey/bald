pub fn checked(program: &str, argv: &[&str]) -> Result<(), String> {
    super::parsed::parsed(program, argv).map(drop)
}
